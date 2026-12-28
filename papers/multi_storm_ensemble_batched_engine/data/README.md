# Benchmark data

These files hold the numbers behind Tables 2–7 and Figures 3–6 of [`manuscript.md`](../manuscript.md). They were extracted by script from the records of two benchmark sessions on one cloud VM type (Lambda `gpu_1x_a10`, \$1.29 per hour). The raw session logs are not public yet.

| File | Contents |
| :--- | :--- |
| `single_storm.csv` | One row per benchmark case: wall time, speedup, grade, GPU memory, best batch, and cost |
| `mode2.csv` | Explicit engine: engine time, update rates, mass closure, and stage differences |
| `guadalupe.csv` | Every Guadalupe run, with host and GPU memory |
| `midg02_campaign.csv` | MIDG02 storm set: measured hours and **projected** totals |
| `kalamazoo32.csv` | Kalamazoo storm set: all 32 storms measured |

**Reading the columns:**
- `*_s` is seconds of wall time for the whole command. `engine_s` in `mode2.csv` is the time loop only.
- `*_speedup` and `mode2_vs_native` divide the native wall time by the engine's. Native also wrote a DSS file, which the engine does not. Native and CPU runs use 8 cores.
- `*_grade` is `L2` for a pass of the strict 0.01 ft grade (manuscript Section 6.3) and `miss` otherwise. An empty cell means refused or not run.
- `*_usd_per_100` is the VM price times wall time for 100 storm windows. Native and CPU values charge the whole VM for an 8-core job, so they are upper bounds.
- `batch_*` columns come from batches that repeat one storm.
- `mean_wet_pct` is the mean share of saved cell states deeper than 0.001 ft.
- `*_global` columns are the same engine with one global time step instead of five local levels.
- `projected_*` columns scale measured seconds per simulated hour to the full suite.

Redraw the figures with `python ../figures/make_figures.py`.
