# `domains/ensemble_batched_precond` — Multi-Storm Ensemble Geometric-Mean Preconditioning & Shared Boolean Aggregation (`EN.1`–`EN.6`)

**Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` replay (`L1` exact arithmetic; `L2` compiled-engine probes `PENDING-L2`; Tier A SLSA CI runs on PR/main).

## Trusted Statement Surface

The theorem statements rely on project-local definitions that Lean does not check against any solver. These files are **trusted**, and [`spec/SHA256SUMS.txt`](spec/SHA256SUMS.txt) records their frozen hashes:

- `FloodLeanEnsembleBatchedPrecond/Spec/Common.lean`: matrix, quadratic-form, aggregation, and rational definitions.
- `FloodLeanEnsembleBatchedPrecond/Spec/EnsembleBatchedPrecond.lean`: the hypothesis bundles and the 4-cell, 4-storm example.

The freeze fixes which definitions were used. It does not show that they model a hydraulic solver correctly. The same manifest freezes the theorem statements in `Challenge/`.

**Reading notes for the frozen comments.** The frozen files are left byte-identical, so comments in them are clarified here instead:
- *One-sided storms (`EN.2b`).* The frozen comment mentions an extension. The declaration bounds only `A_lo` and `A_hi`. Transitivity gives the same bound for `A_lo ⪯ A ⪯ Ā` or `Ā ⪯ A ⪯ A_hi` by hand. This corollary is unformalized.
- *"Constant near-nullspace" (`EN.4`, in `Challenge/` and `Spec/`):* the coarse Laplacian maps constants to zero. The full operator gives a constant vector `c` the energy `c² ∑ d`, exactly as on the fine grid, and the theorem does not bound that energy near zero.
- *"SPD" (`casulliMat` in `Spec/Common.lean`):* the constructor alone does not guarantee it. `casulliMat_isStrictPosDef` needs positive storage and symmetric, nonnegative conductances.

## Scope & Architecture

Structured around four Lean engineering principles (**Modularize** shared quadratic-form, hydraulic M-matrix, geometric-mean, and Boolean Galerkin primitives in `Common.lean`; **Memoize** Dirichlet energy, Loewner monotonicity, and Rayleigh-quotient extraction lemmas; **Program** a computable exact-`Rat` ensemble verifier proved sound once; **Derive** a concrete 4-cell, 4-storm coupled return-period watershed verified via `norm_num`):

1. **`EN.1` — Geometric-Mean Uniform Spectral Equivalence (`ensemble_geometric_mean_spectral_equiv`):**
   For `B` symmetric diffusion-wave operators `A^(s) = D^(s) + T^(s)` sharing a common mesh inside an entrywise positive-storage box `[dLo, dHi] × [wLo, wHi]` of dynamic range `R ≥ 1`, the entrywise geometric-mean preconditioner `Ā` (`d̄_i = √(dLo_i dHi_i)`, `w̄_{ij} = √(wLo_{ij} wHi_{ij})`) is an SPD SDD M-matrix satisfying `(1 / √R) Ā ⪯ A^(s) ⪯ √R Ā` and generalized Rayleigh condition number `≤ R` for every storm `s ∈ Fin B`.
2. **`EN.2` — Monotone Return-Period Quadratic Minimax Optimality (`geometric_mean_unique_minimax`, `monotone_return_period_sqrt_kappa`):**
   - For scalars: over any positive interval `[aLo, aHi]`, `m* = √(aLo aHi)` uniquely minimizes the two-sided condition ratio `max(m / aLo, aHi / m)` at `√(aHi / aLo)`, strictly beating every `m ≠ m*`. This uniqueness is scalar; it does not make the matrix preconditioner unique.
   - For Loewner-ordered endpoint hydraulic operators `(dLo, wLo) ≤ (dHi, wHi)` with contrast ratio `R ≥ 1`, `(1 / √R) Ā ⪯ A_lo ⪯ Ā ⪯ A_hi ⪯ √R Ā`, giving Rayleigh condition number `≤ √R` on the two endpoints only.
3. **`EN.3` — Machine-Checked Counterexample: Arithmetic-Mean Linear Degradation (`arithmetic_mean_linear_degradation`, `arithmetic_mean_suboptimal_witness_R100`):**
   For the diagonal `2×2` example Lean evaluates ratios of Rayleigh quotients at the two coordinate vectors. They attain the condition numbers by inspection. For every `R > 1`, `A_arith = (A₁ + A₂) / 2` suffers exact Rayleigh condition ratio `(1 + R) / 2` on `A₁` while `A_geom` achieves `√R < (1 + R) / 2` on both storms (`50.5` vs `10` at `R = 100`).
4. **`EN.4` — Shared Boolean-`P` M-Matrix & Mass Conservation (`shared_boolean_P_m_matrix_and_mass_conservation`):**
   Any surjective Boolean aggregation `agg : ι → κ` (no empty aggregates, no envelope requirement) simultaneously preserves symmetry, SDD M-matrix structure, SPD, exact coarse Laplacian discrete volume conservation `1ᵀ (Pᵀ T^(s) P) = 0ᵀ`, exact total storage conservation `∑ d_c = ∑ d`, and the exact energy `c² ∑ d` of constant vectors for EVERY storm `s ∈ Fin B`.
5. **`EN.5` — Machine-Checked Counterexamples: Dry-Edge Zero-Envelope Blowup (`dry_edge_zero_envelope_precond_blowup`, `dry_edge_non_envelope_coarse_blowup`):**
   - Omitting a storm-active edge `W > 0` from the reference matrix `Ā` makes the preconditioned Rayleigh quotient on `(1, -1)` equal `1 + 2 W` (`2,000,001` at `W = 10⁶`).
   - Choosing a single-storm non-envelope coarse aggregation that splits a storm-2 strong edge `W > 0` across aggregates forces the two-grid diagonal-norm approximation ratio to `≥ W / 4` for every coarse vector `y`, whereas max-envelope aggregation achieves exact error `0`.
6. **`EN.6` — `G`-Cluster Logarithmic Partitioning Bound & Computable `Rat` Checker (`log_cluster_partition_bound`, `verifyEnsembleCert_sound`, `returnPeriod4_checker_verified`, `returnPeriod4_geom_beats_arith_bound`):**
   - Partitioning `[1, R]` into `G ≥ 1` equal log-ratio clusters reduces the two-sided geometric-mean factor from `√R` to `R^(1/(2G))` (strictly smaller for `R > 1, G ≥ 2`) and covers every `a ∈ [1, R]`.
   - `verifyEnsembleCert_sound` proves soundness of the kernel-computable `Rat` checker `verifyEnsembleCert`; `returnPeriod4_checker_verified` (`norm_num`) and `returnPeriod4_geom_beats_arith_bound` apply it to a 4-cell, 4-storm coupled return-period watershed (`R = 100`), bounding the geometric-mean endpoint ratios by `10` and evaluating the arithmetic-mean ratio at `e₀` and `e₃` on `A_lo` as `50.5`.

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| IEEE-754 `f32`/`f64` rounding, `DGEMM`/`TRSM` blocking order, or GPU `atomicAdd` non-determinism | No | `L1` uses exact real (`ℝ`) and exact rational (`Rat`) arithmetic; production batched solvers require FP64 residual checks (`PENDING-L2` / future `L4`) |
| Intermediate non-uniform storm condition numbers inside a `B ≥ 3` box | `≤ R` under `EN.1`. Only the endpoints get `≤ √R` in `EN.2b`. | The one-sided extension above is algebraic. Regions saturating out of order can give an intermediate ratio as high as `R`. |
| Dynamic wet/dry edge activation when `wLo = 0 < wHi` inside a single cluster | No (`EN.1` requires `wHi ≤ R * wLo`; `EN.5a` is a counterexample showing what omitting a wet edge can do) | Production `E-MM-PCG` must build `Ā` on the cluster wet-union active set with a positive floor on intermittently active edges (`PENDING-L2`) |
| Multi-step PCG iteration counts, Krylov loss of orthogonality, or multi-level AMG W-cycle convergence rates | No (`EN.1`, `EN.2b`, `EN.4`, `EN.5b` bound static spectral ratios, Galerkin structure, and two-grid approximation error only) | Empirical PCG/AMG iteration sweeps on real multi-return-period watersheds (`PENDING-L2`) |
| Hardware throughput (`storms/hr`), VRAM footprints, BLAS-3 `TRSM` / Tensor-Core speedup, or 1D–2D pipeline overlap | No | Lean proves no performance number. A prototype of this design failed all four pre-registered kill-test criteria. The companion paper reports that failure and, separately, measured runs of engine `v0.7.0`, which does not use this design |
| Physical validation, P.E. seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
