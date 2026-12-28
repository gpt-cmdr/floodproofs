//! Boundary probes for the abstraction ledger of `mass_conservation_krylov`, run on the
//! diffusion-wave engine of fast-unsteady v0.6.0 through its public interface.
//!
//! The program only drives the engine and writes down what went in and what came out. It judges
//! nothing: `analyze.py` recomputes every balance from these records in rational arithmetic.
//!
//! Usage: `mass-conservation-l2-probe <OUT_DIR>`, built with `FU_SRC` set (`build.rs`).

mod json;
mod systems;
mod tables;
mod trace;

include!(concat!(env!("OUT_DIR"), "/fixture.rs"));

use std::path::PathBuf;

fn main() -> Result<(), String> {
    let out = PathBuf::from(std::env::args().nth(1).ok_or("usage: <OUT_DIR>")?);
    std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    tables::plans(&out)?;
    trace::run(&out)?;
    systems::run(&out)?;
    tables::inverse(&out)
}
