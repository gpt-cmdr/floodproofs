//! One application of each iterative backend's preconditioner to assembled systems. The first
//! iterate from zero is `alpha P b`, so a loose tolerance shows the direction of `P b`.

use crate::json;
use fulinalg::amg::{AmgOptions, AmgSpdSolver};
use fulinalg::jacobi::{JacobiOptions, JacobiPcgSolver};
use fulinalg::{CsrMatrix, CsrPattern, LinearSolver};
use std::path::Path;

/// The frozen matrix of an `nx` by `ny` grid: storage slope plus face weights, upper triangle.
fn grid(nx: usize, ny: usize) -> CsrMatrix {
    let n = nx * ny;
    let weight = |a: usize, b: usize| 40.0 + ((a * 7 + b * 13) % 29) as f64 * 11.0;
    let mut diagonal: Vec<f64> = (0..n).map(|c| 900.0 + ((c * 17) % 23) as f64 * 40.0).collect();
    let mut upper = vec![Vec::new(); n];
    for a in 0..n {
        let right = (a % nx + 1 < nx).then_some(a + 1);
        let above = (a + nx < n).then_some(a + nx);
        for b in [right, above].into_iter().flatten() {
            let w = weight(a, b);
            diagonal[a] += w;
            diagonal[b] += w;
            upper[a].push((b, -w));
        }
    }
    let (mut row_ptr, mut col_idx, mut values) = (vec![0], Vec::new(), Vec::new());
    for a in 0..n {
        col_idx.push(a);
        values.push(diagonal[a]);
        for &(b, w) in &upper[a] {
            col_idx.push(b);
            values.push(w);
        }
        row_ptr.push(col_idx.len());
    }
    CsrMatrix { pattern: CsrPattern { n, row_ptr, col_idx }, values }
}

/// Two right-hand sides and their sum; whole numbers, so the sum is exact.
fn vectors(n: usize) -> [Vec<f64>; 3] {
    let u: Vec<f64> = (0..n).map(|i| ((i * 37) % 101) as f64 - 50.0).collect();
    let v: Vec<f64> =
        (0..n).map(|i| if i % 5 == 0 { 70.0 } else { ((i * 11) % 17) as f64 - 8.0 }).collect();
    let sum = u.iter().zip(&v).map(|(a, b)| a + b).collect();
    [u, v, sum]
}

fn jacobi_once(a: &CsrMatrix, b: &[f64]) -> Result<Vec<f64>, String> {
    // A budget this wide accepts the first iterate. A solve that asks for the direct solver
    // would not show the preconditioner, so it stops the probe.
    let options = JacobiOptions { tol: 1e6, abs_tol: 1e6, max_iters: 1, ..Default::default() };
    let mut solver =
        JacobiPcgSolver::new(options, Box::new(|| panic!("fell back to a direct solve")));
    let mut x = vec![0.0; b.len()];
    solver.analyze(&a.pattern).map_err(|e| e.to_string())?;
    solver.factor_solve(a, b, &mut x).map_err(|e| e.to_string())?;
    if solver.last_iterations() != 1 {
        return Err(format!("Jacobi took {} iterations", solver.last_iterations()));
    }
    Ok(x)
}

fn amg(a: &CsrMatrix, b: &[f64], tol: f64, max_iters: usize) -> Result<(Vec<f64>, usize, usize), String> {
    let options = AmgOptions { tol, max_iters, ..Default::default() };
    let mut solver = AmgSpdSolver::with_options(options);
    let mut x = vec![0.0; b.len()];
    solver.analyze(&a.pattern).map_err(|e| e.to_string())?;
    solver.factor(a).map_err(|e| e.to_string())?;
    solver.solve(b, &mut x).map_err(|e| e.to_string())?;
    Ok((x, solver.last_iterations(), solver.num_levels()))
}

pub fn run(out: &Path) -> Result<(), String> {
    let a = grid(12, 5);
    let [u, v, sum] = vectors(a.pattern.n);
    let firsts = [&u, &v, &sum, &u].map(|b| jacobi_once(&a, b).map(|x| json::nums(&x)));
    let [fu, fv, fs, again] = firsts;
    let jacobi = format!(
        "\"jacobi\":{{\"n\":{},\"row_ptr\":{},\"values\":{},\"u\":{},\"v\":{},\
         \"first_u\":{},\"first_v\":{},\"first_sum\":{},\"first_u_again\":{}}}",
        a.pattern.n,
        json::ints(&a.pattern.row_ptr),
        json::nums(&a.values),
        json::nums(&u),
        json::nums(&v),
        fu?,
        fv?,
        fs?,
        again?
    );
    // 256 unknowns and fewer are solved densely: the first grid has one coarse level, solved
    // directly, and the second enough levels for the K-cycle between them.
    let kcycle = [(40, 20), (200, 150)]
        .map(|(nx, ny)| hierarchy(&grid(nx, ny)))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let text = format!("{{{jacobi},\n\"amg\":{}}}\n", json::list(kcycle));
    std::fs::write(out.join("preconditioners.json"), text).map_err(|e| e.to_string())
}

/// The first iterates of the multigrid backend for one matrix.
fn hierarchy(a: &CsrMatrix) -> Result<String, String> {
    let [u, v, sum] = vectors(a.pattern.n);
    let once = |b: &[f64]| amg(a, b, 0.999_999, 1);
    let (fu, fv, fs, again) = (once(&u)?, once(&v)?, once(&sum)?, once(&u)?);
    let whole = amg(a, &u, 1e-10, 100)?;
    Ok(format!(
        "{{\"n\":{},\"levels\":{},\"iterations\":{},\"full_iterations\":{},\
         \"first_u\":{},\"first_v\":{},\"first_sum\":{},\"first_u_again\":{}}}",
        a.pattern.n,
        fu.2,
        json::ints(&[fu.1, fv.1, fs.1, again.1]),
        whole.1,
        json::nums(&fu.0),
        json::nums(&fv.0),
        json::nums(&fs.0),
        json::nums(&again.0)
    ))
}
