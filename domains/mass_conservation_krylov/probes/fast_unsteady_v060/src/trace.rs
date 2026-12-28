//! Steps of `DiffusionWave::step` with every linear system the engine assembled for them.

use crate::{json, tables};
use fu2d::dw::{DiffusionWave, FaceTerm, Step, StepControls, amg_solver, faer_solver};
use fu2d::geometry::{FlowArea, Geometry};
use fu2d::htab::face_hydraulics;
use fulinalg::jacobi::{JacobiOptions, JacobiPcgSolver};
use fulinalg::{CsrMatrix, CsrPattern, LinearSolver, SolverError};
use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;

#[derive(Clone)]
struct System {
    values: Vec<f64>,
    rhs: Vec<f64>,
    delta: Vec<f64>,
}

type Log = Rc<RefCell<Vec<System>>>;

/// Hands every call on to the engine's own backend and keeps a copy of the system. The engine
/// makes its small wet-region systems by backend name, so under this name it solves the whole
/// mesh each time and no system escapes the record.
struct Recorder {
    inner: Box<dyn LinearSolver>,
    log: Log,
}

impl Recorder {
    fn boxed(log: &Log, krylov: Option<f64>) -> Box<dyn LinearSolver> {
        // The engine's conjugate gradients, with its direct solver behind them as shipped.
        let inner = match krylov {
            None => faer_solver(),
            Some(tol) => {
                let options = JacobiOptions { tol, abs_tol: 1e-13, ..Default::default() };
                Box::new(JacobiPcgSolver::new(options, Box::new(faer_solver)))
            }
        };
        Box::new(Self { inner, log: log.clone() })
    }

    fn keep(&self, matrix: &CsrMatrix, rhs: &[f64], delta: &[f64]) {
        self.log.borrow_mut().push(System {
            values: matrix.values.clone(),
            rhs: rhs.to_vec(),
            delta: delta.to_vec(),
        });
    }
}

impl LinearSolver for Recorder {
    fn name(&self) -> &'static str {
        "l2-probe-recorder"
    }
    fn analyze(&mut self, pattern: &CsrPattern) -> Result<(), SolverError> {
        self.inner.analyze(pattern)
    }
    fn factor(&mut self, _: &CsrMatrix) -> Result<(), SolverError> {
        Err(SolverError::Backend("the probe records whole solves only".into()))
    }
    fn solve(&mut self, _: &[f64], _: &mut [f64]) -> Result<(), SolverError> {
        Err(SolverError::Backend("the probe records whole solves only".into()))
    }
    fn factor_solve(&mut self, m: &CsrMatrix, b: &[f64], x: &mut [f64]) -> Result<(), SolverError> {
        let done = self.inner.factor_solve(m, b, x);
        self.keep(m, b, x);
        done
    }
    fn factor_solve_analyzed(
        &mut self,
        m: &CsrMatrix,
        b: &[f64],
        x: &mut [f64],
    ) -> Result<(), SolverError> {
        let done = self.inner.factor_solve_analyzed(m, b, x);
        self.keep(m, b, x);
        done
    }
    fn hint_next_solve(&mut self, diag_only: bool, tol_scale: f64) {
        self.inner.hint_next_solve(diag_only, tol_scale);
    }
    fn hint_warm_scale(&mut self, scale: f64) {
        self.inner.hint_warm_scale(scale);
    }
}

type Source = fn(usize) -> f64;

/// What drives one step.
#[derive(Clone, Copy)]
struct Drive {
    seconds: f64,
    /// Flow into the area over each upstream face, cfs; negative withdraws.
    inflow: f64,
    /// Stage of the ghost cells downstream; [`CLOSED`] shuts that end.
    tail: f64,
    /// Source of each cell, cfs.
    source: Source,
}

/// A [`Drive::tail`] that closes the downstream end.
const CLOSED: f64 = f64::NEG_INFINITY;

struct Case {
    name: &'static str,
    shape: tables::Shape,
    theta: f64,
    /// Starting depth of every cell.
    depth: f64,
    /// The engine's own switch: dry cells count in its volume test.
    strict: bool,
    /// Tolerance of the engine's conjugate gradients; `None` takes its direct solver.
    krylov: Option<f64>,
    steps: Vec<Drive>,
    /// Write every system, not only the states.
    systems: bool,
    size: (usize, usize),
}

const VOLUME_TOLERANCE: f64 = 1e-3;
const STAGE_TOLERANCE: f64 = 1e-3;

fn controls(theta: f64, seconds: f64) -> StepControls {
    StepControls {
        seconds,
        theta,
        stage_tolerance: STAGE_TOLERANCE,
        volume_tolerance: VOLUME_TOLERANCE,
        max_iterations: 60,
        native_iteration_cap: false,
        native_partial_structure_seeds: false,
    }
}

/// Manning conductance of a face at the step's start, by the engine's own section tables.
fn conductance(area: &FlowArea, face: usize, za: f64, zb: f64) -> f64 {
    let f = &area.mesh.faces[face];
    let level = za.max(zb);
    if level <= f64::from(f.minimum_elevation) {
        return 0.0;
    }
    let h = face_hydraulics(area.tables.face_area.curve(face), f64::from(f.length), level);
    if h.perimeter <= 0.0 {
        return 0.0;
    }
    let slope = ((za - zb).abs() / 100.0).max(1e-5);
    1.486 / h.manning_n * h.area * (h.area / h.perimeter).powf(2.0 / 3.0) / (100.0 * slope.sqrt())
}

fn face_terms(area: &FlowArea, stage: &[f64], drive: &Drive, long: usize) -> Vec<FaceTerm> {
    let mesh = &area.mesh;
    let term = |face: usize| {
        let [a, b] = mesh.faces[face].cells;
        let Some((cell, sign)) = mesh.boundary_cell(face) else {
            let conductance = conductance(area, face, stage[a], stage[b]);
            return FaceTerm::Interior { conductance };
        };
        // The ends of the fixture's channel are the faces whose normal lies along it.
        if mesh.faces[face].unit_normal[0] == 0.0 {
            FaceTerm::Closed
        } else if cell % long == 0 {
            FaceTerm::Flux { discharge: -f64::from(sign) * drive.inflow }
        } else if drive.tail == CLOSED {
            FaceTerm::Closed
        } else {
            FaceTerm::Stage {
                conductance: conductance(area, face, stage[cell], drive.tail),
                elevation: drive.tail,
            }
        }
    };
    (0..mesh.faces.len()).map(term).collect()
}

fn cases() -> Vec<Case> {
    let none: Source = |_| 0.0;
    let mixed: Source = |c| if c % 3 == 0 { 1.5 } else { -0.4 };
    let leg = |count: usize, seconds: f64, inflow: f64, tail: f64, source: Source| {
        vec![Drive { seconds, inflow, tail, source }; count]
    };
    let signed = [
        leg(8, 30.0, 60.0, 99.5, mixed),
        leg(8, 30.0, -25.0, 102.5, mixed),
        leg(8, 30.0, 0.0, 98.0, mixed),
    ]
    .concat();
    let wet_dry = [leg(10, 30.0, 40.0, 97.4, none), leg(14, 60.0, 0.0, 97.4, none)].concat();
    let withdraw = [leg(4, 30.0, 10.0, 97.0, none), leg(8, 30.0, -20.0, 97.0, none)].concat();
    let ladder = [1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 8.0, 0.5, 120.0, 30.0]
        .map(|seconds| Drive { seconds, inflow: 80.0, tail: 98.5, source: mixed })
        .to_vec();
    let long_run = [leg(150, 30.0, 45.0, 97.0, none), leg(150, 30.0, 0.0, 95.0, mixed)].concat();
    // Every cell dry and nothing fed: the engine skips the solve, a withdrawal included.
    let dry = [leg(3, 30.0, 0.0, 90.0, none), leg(3, 30.0, -20.0, 90.0, none)].concat();
    // Rain on one dry cell without storage at its bed, its neighbours dry.
    let light: Source = |c| if c == 13 { 0.5 } else { 0.0 };
    let heavy: Source = |c| if c == 13 { 5.0 } else { 0.0 };
    let base = |name, shape, theta, depth, steps| Case {
        name,
        shape,
        theta,
        depth,
        strict: false,
        krylov: None,
        steps,
        systems: true,
        size: (10, 2),
    };
    use tables::Shape::{Clustered, FlatAll, FlatHalf, HighGround, KnotBelowBed, Prism, Scaled, Subgrid};
    let krylov = |name, tol| Case {
        krylov: Some(tol),
        ..base(name, Prism, 1.0, 1.0, signed[..12].to_vec())
    };
    vec![
        krylov("krylov_tol_1e-2", 1e-2),
        krylov("krylov_tol_1e-5", 1e-5),
        krylov("krylov_tol_1e-12", 1e-12),
        base("table_scaled", Scaled, 1.0, 0.0, wet_dry.clone()),
        base("table_clustered", Clustered, 1.0, 0.0, wet_dry.clone()),
        base("table_clustered_deep", Clustered, 1.0, 1.0, signed.clone()),
        base("signed_boundaries", Prism, 1.0, 1.0, signed.clone()),
        base("wet_dry_front", Subgrid, 1.0, 0.0, wet_dry.clone()),
        base("wet_dry_theta_06", Subgrid, 0.6, 0.0, wet_dry.clone()),
        base("withdraw_past_dry", Subgrid, 1.0, 0.0, withdraw.clone()),
        base("knot_below_bed", KnotBelowBed, 1.0, 0.0, withdraw),
        Case { strict: true, ..base("wet_dry_strict", Subgrid, 1.0, 0.0, wet_dry.clone()) },
        base("high_ground", HighGround, 1.0, 0.0, wet_dry),
        base("dry_step_skipped", Subgrid, 1.0, 0.0, dry),
        base("zero_slope_anchored", FlatHalf, 1.0, 0.3, leg(6, 5.0, 2.0, 98.0, none)),
        base("zero_slope_isolated", FlatHalf, 1.0, 0.0, leg(6, 30.0, 0.0, 90.0, heavy)),
        base("zero_slope_light_rain", FlatHalf, 1.0, 0.0, leg(6, 30.0, 0.0, 90.0, light)),
        base("zero_slope_everywhere", FlatAll, 1.0, 0.3, leg(1, 5.0, 0.0, CLOSED, none)),
        base("step_ladder", Subgrid, 1.0, 0.5, ladder),
        Case {
            systems: false,
            size: (30, 8),
            ..base("long_run", Subgrid, 1.0, 0.0, long_run)
        },
    ]
}

fn term_text(t: &FaceTerm) -> String {
    match *t {
        FaceTerm::Closed => "[\"closed\"]".into(),
        FaceTerm::Interior { conductance } => format!("[\"interior\",{}]", json::num(conductance)),
        FaceTerm::Stage { conductance, elevation } => {
            format!("[\"stage\",{},{}]", json::num(conductance), json::num(elevation))
        }
        FaceTerm::Flux { discharge } => format!("[\"flux\",{}]", json::num(discharge)),
    }
}

fn systems_text(systems: &[System]) -> String {
    json::list(systems.iter().map(|s| {
        format!(
            "{{\"values\":{},\"rhs\":{},\"delta\":{}}}",
            json::nums(&s.values),
            json::nums(&s.rhs),
            json::nums(&s.delta)
        )
    }))
}

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|v| v.to_bits()).collect()
}

fn largest_difference(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| (a - b).abs()).fold(0.0, f64::max)
}

fn run_case(out: &Path, case: &Case) -> Result<String, String> {
    let plan = tables::plan_file(out, case.shape, case.size)?;
    let area = Geometry::open(&plan)?.areas.remove(0);
    let mesh = &area.mesh;
    let n = mesh.physical_cell_count;
    let build = |solver| -> Result<DiffusionWave<'_>, String> {
        let mut engine = DiffusionWave::new(&area, solver)?;
        engine.set_strict_volume(case.strict);
        Ok(engine)
    };
    let log = Log::default();
    let mut engine = build(Recorder::boxed(&log, case.krylov))?;
    let mut plain = build(faer_solver())?;
    let mut amg = build(amg_solver())?;
    let beds: Vec<f64> =
        mesh.cells[..n].iter().map(|c| f64::from(c.minimum_elevation)).collect();
    let mut stage: Vec<f64> = beds.iter().map(|z| z + case.depth).collect();
    let (mut restart_equal, mut plain_equal) = (0, 0);
    let (mut plain_difference, mut amg_difference) = (0.0_f64, 0.0_f64);
    let mut steps = Vec::new();
    let mut refused = String::from("null");
    for drive in &case.steps {
        let terms = face_terms(&area, &stage, drive, case.size.0);
        let sources: Vec<f64> = (0..n).map(drive.source).collect();
        let control = controls(case.theta, drive.seconds);
        log.borrow_mut().clear();
        let step: Step = match engine.step(&stage, &terms, &sources, control) {
            Ok(step) => step,
            // The run ends here, with the systems up to the one that failed.
            Err(message) => {
                let tried = json::list(log.borrow().iter().map(|s| {
                    format!("{{\"values\":{},\"rhs\":{}}}", json::nums(&s.values), json::nums(&s.rhs))
                }));
                refused = format!(
                    "{{\"message\":{message:?},\"dt\":{},\"old\":{},\"terms\":{},\"systems\":{tried}}}",
                    json::num(drive.seconds),
                    json::nums(&stage),
                    json::list(terms.iter().map(term_text))
                );
                break;
            }
        };
        // A new engine started from the stored stage: what a restart sees.
        let again = build(Recorder::boxed(&Log::default(), case.krylov))?
            .step(&stage, &terms, &sources, control)?;
        restart_equal += usize::from(
            bits(&again.stage) == bits(&step.stage) && bits(&again.discharge) == bits(&step.discharge),
        );
        // The same step through unrecorded backends, the wet-region systems included.
        let other = plain.step(&stage, &terms, &sources, control)?;
        plain_equal += usize::from(bits(&other.stage) == bits(&step.stage));
        plain_difference = plain_difference.max(largest_difference(&other.stage, &step.stage));
        let other = amg.step(&stage, &terms, &sources, control)?;
        amg_difference = amg_difference.max(largest_difference(&other.stage, &step.stage));
        // The stage the last solve left, before the engine raises it to the bed.
        let mut solved = stage.clone();
        for system in log.borrow().iter() {
            solved.iter_mut().zip(&system.delta).for_each(|(z, d)| *z += d);
        }
        let systems = if case.systems { systems_text(&log.borrow()) } else { "null".into() };
        steps.push(format!(
            "{{\"dt\":{},\"old\":{},\"terms\":{},\"sources\":{},\"solved\":{},\"new\":{},\"discharge\":{},\
             \"iterations\":{},\"reported_max_residual\":{},\"systems\":{systems}}}",
            json::num(drive.seconds),
            json::nums(&stage),
            json::list(terms.iter().map(term_text)),
            json::nums(&sources),
            json::nums(&solved),
            json::nums(&step.stage),
            json::nums(&step.discharge),
            step.iterations,
            json::num(step.maximum_volume_residual)
        ));
        stage = step.stage;
    }
    let pattern = engine.pattern();
    // The tables the perturbed ones stand for.
    let exact = match case.shape {
        tables::Shape::Scaled | tables::Shape::Clustered => {
            let plan = tables::plan_file(out, tables::Shape::Varied, case.size)?;
            Some(Geometry::open(&plan)?.areas.remove(0))
        }
        _ => None,
    };
    let cells = json::list((0..n).map(|c| {
        format!(
            "{{\"surface\":{},\"bed\":{},\"curve\":{},\"exact_curve\":{}}}",
            json::num(f64::from(mesh.cells[c].surface_area)),
            json::num(beds[c]),
            json::pairs(area.tables.cell_volume.curve(c)),
            exact.as_ref().map_or("null".into(), |e| json::pairs(e.tables.cell_volume.curve(c)))
        )
    }));
    let text = format!(
        "{{\"case\":\"{}\",\"theta\":{},\"strict\":{},\"krylov\":{},\"volume_tolerance\":{},\"stage_tolerance\":{},\
         \"row_ptr\":{},\"col_idx\":{},\"cells\":{cells},\"faces\":{},\"refused\":{refused},\"steps\":[\n{}\n]}}\n",
        case.name,
        json::num(case.theta),
        case.strict,
        case.krylov.map_or("null".into(), json::num),
        json::num(VOLUME_TOLERANCE),
        json::num(STAGE_TOLERANCE),
        json::ints(&pattern.row_ptr),
        json::ints(&pattern.col_idx),
        json::list(mesh.faces.iter().map(|f| json::ints(&f.cells))),
        steps.join(",\n")
    );
    std::fs::write(out.join(format!("trace_{}.json", case.name)), text).map_err(|e| e.to_string())?;
    Ok(format!(
        "\"{}\":{{\"steps\":{},\"restart_bit_equal\":{restart_equal},\
         \"plain_faer_bit_equal\":{plain_equal},\"plain_faer_max_stage_difference\":{},\
         \"amg_max_stage_difference\":{}}}",
        case.name,
        steps.len(),
        json::num(plain_difference),
        json::num(amg_difference)
    ))
}

pub fn run(out: &Path) -> Result<(), String> {
    let parity = cases().iter().map(|case| run_case(out, case)).collect::<Result<Vec<_>, _>>()?;
    let text = format!("{{{}}}\n", parity.join(",\n"));
    std::fs::write(out.join("backend_parity.json"), text).map_err(|e| e.to_string())
}
