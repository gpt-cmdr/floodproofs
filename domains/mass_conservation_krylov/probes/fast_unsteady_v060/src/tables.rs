//! Plan files made from the engine's public channel fixture, and the volume-table probes.

use crate::{channel, json};
use fast_unsteady_h5::{File, Values, build::F32};
use fu2d::geometry::Geometry;
use fu2d::htab::cell_storage;
use fumode2::kernels::cell_inverse;
use std::path::{Path, PathBuf};

const FULL: f32 = 10_000.0;
const VOLUMES: &str = "Geometry/2D Flow Areas/Mesh/Cells Volume Elevation Values";
const SURFACE: &str = "Geometry/2D Flow Areas/Mesh/Cells Surface Area";
const COUNTS: &str = "Geometry/2D Flow Areas/Mesh/Cells Volume Elevation Info";

/// The volume table given to every cell of the fixture.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Shape {
    /// The fixture's own: a prism with the bed as its first knot.
    Prism,
    /// A narrow bottom under a wide top, five knots, first knot at the bed.
    Subgrid,
    /// [`Shape::Subgrid`] with its first knot 0.25 ft below the cell's minimum elevation.
    KnotBelowBed,
    /// [`Shape::Subgrid`] with a narrow bottom of another width in each cell.
    Varied,
    /// [`Shape::Varied`] with every volume of a cell times one factor ([`multiplier`]).
    Scaled,
    /// [`Shape::Varied`] with each cell's table replaced by the mean of its group of four or
    /// five cells: a clustering made by this probe. The engine has none.
    Clustered,
    /// [`Shape::Subgrid`] with no volume in the lowest half foot of every second cell, so the
    /// storage slope there is zero.
    FlatHalf,
    /// The same in every cell.
    FlatAll,
    /// [`Shape::Subgrid`] with one cell and its faces [`HILL`] ft up, above every water surface.
    HighGround,
}

const CLUSTERS: usize = 4;

/// The raised cell of [`Shape::HighGround`] and how far it is raised.
const HIGH_CELL: usize = 15;
const HILL: f32 = 20.0;

/// Width of a cell's narrow bottom relative to [`Shape::Subgrid`].
fn width(cell: usize) -> f32 {
    0.6 + 0.04 * ((cell * 7) % 20) as f32
}

/// The factor of a cell's table under [`Shape::Scaled`], less one.
pub fn multiplier(cell: usize) -> f32 {
    [0.01, -0.01, 0.004, -0.007, 0.0][cell % 5]
}

/// The volume table of a cell with this bed.
fn curve(shape: Shape, cell: usize, bed: f32) -> Vec<[f32; 2]> {
    let zero = if shape == Shape::KnotBelowBed { bed - 0.25 } else { bed };
    let bottom = |width: f32, factor: f32| {
        [(0.0, 0.0), (0.5, 750.0 * width), (1.5, 5_000.0 * width), (3.0, 16_250.0), (40.0, 386_250.0)]
            .map(|(depth, volume)| [zero + depth, volume * factor])
            .to_vec()
    };
    let flat = shape == Shape::FlatAll || (shape == Shape::FlatHalf && cell % 2 == 1);
    match shape {
        Shape::Prism => vec![[bed, 0.0], [bed + 40.0, 40.0 * FULL]],
        Shape::Varied => bottom(width(cell), 1.0),
        Shape::Scaled => bottom(width(cell), 1.0 + multiplier(cell)),
        Shape::Clustered => {
            // Widths run evenly from 0.6 to 1.36: each cluster takes a quarter of that range.
            let span = 0.8 / CLUSTERS as f32;
            let cluster = ((width(cell) - 0.6 + 1e-4) / span).floor();
            bottom(0.6 + span * cluster + 0.5 * span - 0.02, 1.0)
        }
        Shape::Subgrid
        | Shape::KnotBelowBed
        | Shape::FlatHalf
        | Shape::FlatAll
        | Shape::HighGround => vec![
            [zero, 0.0],
            [zero + 0.5, if flat { 0.0 } else { 750.0 }],
            [zero + 1.5, 5_000.0],
            [zero + 3.0, 16_250.0],
            [zero + 40.0, 386_250.0],
        ],
    }
}

fn replace(file: &mut File, name: &str, rows: usize, data: Vec<u8>) {
    let dataset = file.datasets.iter_mut().find(|d| d.name == name).expect(name);
    dataset.shape = Some(vec![rows as u64, 2]);
    dataset.data = data;
}

/// Edits a float32 dataset in place.
fn edit(file: &mut File, name: &str, change: impl Fn(usize, f32) -> f32) {
    let name = format!("Geometry/2D Flow Areas/Mesh/{name}");
    let dataset = file.datasets.iter_mut().find(|d| d.name == name).expect(&name);
    for (k, bytes) in dataset.data.chunks_exact_mut(4).enumerate() {
        let old = f32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        bytes.copy_from_slice(&change(k, old).to_le_bytes());
    }
}

/// Raises one cell, with the crests and section tables of its faces.
fn raise(file: &mut File, cell: usize) {
    let sides = "Geometry/2D Flow Areas/Mesh/Faces Cell Indexes";
    let sides = file.datasets.iter().find(|d| d.name == sides).unwrap().data.clone();
    let touches = |face: usize| {
        sides[8 * face..8 * face + 8].chunks_exact(4).any(|b| b == (cell as i32).to_le_bytes())
    };
    // Every face of the fixture has a section table of three rows with the level first.
    edit(file, "Cells Minimum Elevation", |k, z| if k == cell { z + HILL } else { z });
    edit(file, "Faces Minimum Elevation", |k, z| if touches(k) { z + HILL } else { z });
    edit(file, "Faces Area Elevation Values", |k, z| {
        if k % 4 == 0 && touches(k / 12) { z + HILL } else { z }
    });
}

fn plan(shape: Shape, (long, wide): (usize, usize), flow: &[f32]) -> File {
    let mut file = channel::plan_on(long, wide, flow);
    if shape == Shape::Prism {
        return file;
    }
    let info = file.datasets.iter().find(|d| d.name == COUNTS).unwrap();
    let cells = info.shape.as_ref().unwrap()[0] as usize;
    let (mut info, mut values) = (Vec::<i32>::new(), Vec::<f32>::new());
    for cell in 0..cells {
        let start = values.len() / 2;
        if cell < long * wide {
            // The bed of the fixture's cell column.
            let hill = if shape == Shape::HighGround && cell == HIGH_CELL { HILL } else { 0.0 };
            let bed = 100.0 - 0.3 * (cell % long) as f32 + hill;
            values.extend(curve(shape, cell, bed).into_iter().flatten());
        }
        info.extend([start as i32, (values.len() / 2 - start) as i32]);
    }
    let bytes = values.iter().flat_map(|v| v.to_le_bytes()).collect();
    replace(&mut file, VOLUMES, values.len() / 2, bytes);
    let bytes = info.iter().flat_map(|v| v.to_le_bytes()).collect();
    replace(&mut file, COUNTS, cells, bytes);
    if shape == Shape::HighGround {
        raise(&mut file, HIGH_CELL);
    }
    file
}

fn write(out: &Path, name: &str, file: &File) -> Result<PathBuf, String> {
    let dir = out.join("plans").join(name);
    // The engine's writer refuses to replace a file.
    let target = dir.join("Channel.p01.tmp.hdf");
    if target.exists() {
        std::fs::remove_file(&target).map_err(|e| e.to_string())?;
    }
    Ok(channel::write_plan(&dir, file))
}

pub fn plan_file(out: &Path, shape: Shape, size: (usize, usize)) -> Result<PathBuf, String> {
    let name = format!("library_{shape:?}_{}x{}", size.0, size.1);
    write(out, &name, &plan(shape, size, &channel::wave(400.0)))
}

/// The plans that the released program solves (`run_release.py`).
pub fn plans(out: &Path) -> Result<(), String> {
    let small = (channel::LONG, channel::WIDE);
    let wave = channel::wave(400.0);
    let withdrawal: Vec<f32> =
        (0..channel::ROWS).map(|k| if k < 12 { 300.0 } else { -20.0 }).collect();
    write(out, "prism_wave", &plan(Shape::Prism, small, &wave))?;
    write(out, "subgrid_wave", &plan(Shape::Subgrid, small, &wave))?;
    write(out, "subgrid_withdrawal", &plan(Shape::Subgrid, small, &withdrawal))?;
    write(out, "subgrid_wide", &plan(Shape::Subgrid, (60, 12), &channel::wave(2_000.0)))?;
    write(out, "knot_below_bed", &plan(Shape::KnotBelowBed, small, &wave))?;
    let mut file = plan(Shape::Subgrid, small, &wave);
    let mut theta = channel::i32_attr("2D Theta", &[0]);
    theta.dtype = F32;
    theta.values = Values::Bytes(0.6_f32.to_le_bytes().to_vec());
    channel::set(&mut file, channel::PARAMETERS, theta);
    write(out, "subgrid_theta_06", &file)?;
    let mut file = plan(Shape::Subgrid, small, &wave);
    channel::courant(&mut file);
    write(out, "subgrid_courant", &file)?;
    Ok(())
}

/// Equal-volume inversions and the storage beside a floored stage, value by value.
pub fn inverse(out: &Path) -> Result<(), String> {
    let tables = [
        ("subgrid", curve(Shape::Subgrid, 0, 100.0)),
        ("prism", curve(Shape::Prism, 0, 100.0)),
        // Storage that stands still between 101 and 103 ft.
        ("plateau", vec![[100.0, 0.0], [101.0, 4_000.0], [103.0, 4_000.0], [110.0, 60_000.0]]),
        // A top segment three times as wide as the cell's surface area.
        ("steep", vec![[100.0, 0.0], [101.0, 4_000.0], [102.0, 34_000.0]]),
    ];
    let mut rows = Vec::new();
    for (name, table) in &tables {
        let mut stages = vec![95.0, 99.999, 105.0, 110.0, 150.0];
        for row in table {
            let z = f64::from(row[0]);
            stages.extend([z.next_down(), z, z.next_up(), z - 1e-3, z + 1e-3]);
        }
        for delta in [0.0_f32, 0.01, -0.01, 0.05, -0.5] {
            let zs: Vec<f32> = table.iter().map(|r| r[0]).collect();
            let vs: Vec<f32> = table.iter().map(|r| r[1] * (1.0 + delta)).collect();
            // Above the last knot the surface area carries the same factor as the table.
            let surface = f64::from(FULL) * (1.0 + f64::from(delta));
            for &stage in &stages {
                let (volume, slope) = cell_storage(table, f64::from(FULL), stage);
                let (level, _) = cell_inverse(&zs, &vs, surface, volume);
                rows.push(format!(
                    "{{\"table\":\"{name}\",\"delta\":{},\"stage\":{},\"volume\":{},\"slope\":{},\
                     \"inverse_stage\":{}}}",
                    json::num(f64::from(delta)),
                    json::num(stage),
                    json::num(volume),
                    json::num(slope),
                    json::num(level)
                ));
            }
        }
    }
    // The bed the engine floors a stage at beside the first knot of its table, as it reads both.
    let mut clamps = Vec::new();
    for shape in [Shape::Prism, Shape::Subgrid, Shape::KnotBelowBed] {
        let area = Geometry::open(&plan_file(out, shape, (10, 2))?)?.areas.remove(0);
        for cell in 0..area.mesh.physical_cell_count {
            let table = area.tables.cell_volume.curve(cell);
            let bed = f64::from(area.mesh.cells[cell].minimum_elevation);
            for below in [0.0, 1e-9, 0.1, 0.25, 5.0] {
                let stage = bed - below;
                let volume = |z: f64| cell_storage(table, f64::from(FULL), z).0;
                clamps.push(format!(
                    "{{\"shape\":\"{shape:?}\",\"cell\":{cell},\"bed\":{},\"first_knot\":{},\
                     \"stage\":{},\"volume\":{},\"volume_after_floor\":{}}}",
                    json::num(bed),
                    json::num(f64::from(table[0][0])),
                    json::num(stage),
                    json::num(volume(stage)),
                    json::num(volume(stage.max(bed)))
                ));
            }
        }
    }
    // Cells without a surface area, which would leave the residual test without a scale.
    let mut file = plan(Shape::Prism, (10, 2), &channel::wave(400.0));
    let area = file.datasets.iter_mut().find(|d| d.name == SURFACE).unwrap();
    area.data[..4].copy_from_slice(&0.0_f32.to_le_bytes());
    let refusal = match Geometry::open(&write(out, "library_zero_surface", &file)?) {
        Ok(_) => return Err("the engine read a cell with zero surface area".into()),
        Err(message) => message,
    };
    let curves =
        json::list(tables.iter().map(|(name, t)| format!("[\"{name}\",{}]", json::pairs(t))));
    let text = format!(
        "{{\"surface\":{},\"curves\":{curves},\"rows\":[\n{}\n],\"clamps\":[\n{}\n],\
         \"zero_surface_refusal\":{refusal:?}}}\n",
        json::num(f64::from(FULL)),
        rows.join(",\n"),
        clamps.join(",\n")
    );
    std::fs::write(out.join("storage_tables.json"), text).map_err(|e| e.to_string())
}
