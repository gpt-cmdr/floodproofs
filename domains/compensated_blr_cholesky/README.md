# `domains/compensated_blr_cholesky` — Storage-Scaled Compensated BLR Cholesky (`SS-CBLR`) & M-Matrix Tile-Drop (`BL.1`–`BL.6`)

**Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` replay (`L1` exact arithmetic; `L2` compiled-engine probes `PENDING-L2`; Tier A SLSA CI runs on PR via `verify-domain.yml`).

## Scope & Architecture

Structured around Bram Cohen's four Lean 4 engineering principles (**Modularize** shared quadratic forms, SDD M-matrices, elimination states, block partitions, Schur complements, and rational fold primitives in `Spec/Common.lean` & `Proof/Common.lean`; **Memoize** reusable weighted AM–GM, Cauchy–Schwarz, Rayleigh-spread, and completing-the-square Schur lemmas; **Program** an executable exact `Rat` `SS-CBLR` block-Frobenius and budget certificate verifier `verifyCompensatedBlrRat` verified sound against `BL.3`–`BL.4`; **Derive** a 4-cell, 2-block sliver-vs-floodplain test instance `sliverFloodplain*` verified by kernel reduction with zero `native_decide`):

1. **`BL.1` — Meijerink–van der Vorst Breakdown-Free Arbitrary Tile-Drop in M-Matrix Cholesky (`meijerink_tile_drop_m_matrix`):**
   - For any symmetric strictly diagonally dominant M-matrix `A` and ANY off-diagonal drop mask `P : Fin n → Fin n → Bool` (symmetrized via `P i j && P j i`), every exact pivot `exactCholPivot A k` and every tile-drop incomplete Cholesky pivot `incompleteCholPivot A P k` remains strictly positive, and `exactCholPivot A k ≤ incompleteCholPivot A P k` holds monotonically at every elimination step `k : Fin n`.
2. **`BL.2` — Storage-Scaled `κ(T)`-Independent Spectral Bound for Tile-Drop `IC(τ)` (`storage_scaled_ic_spectral_bound`):**
   - For `A = diag(d) + T` with `d_i > 0`, symmetric PSD Laplacian `T`, and symmetric zero-diagonal perturbation `E` satisfying the symmetrically storage-scaled row budget `∑_{j ≠ i} |E_{ij}| / √(d_i d_j) ≤ δ < 1`, both `A` and `A + E` are SPD, `(1 - δ) xᵀ A x ≤ xᵀ (A + E) x ≤ (1 + δ) xᵀ A x` for all `x`, and the generalized Rayleigh quotient spread is bounded by `(1 + δ) / (1 - δ)` completely independent of `κ(T)`.
3. **`BL.3` — Unconditional PSD Perturbation Under Storage-Scaled BLR Block-Diagonal Compensation (`compensated_blr_psd_shift`):**
   - Partitioning indices via `blk : Fin n → Fin p` with block storage floors `dmin_I > 0` and off-block-diagonal symmetric low-rank truncation error `E` bounded by `|x_Iᵀ E_{IJ} x_J| ≤ ε_{IJ} ‖x_I‖₂ ‖x_J‖₂`, the storage-scaled compensating block-diagonal shift `Δ_I = (∑_{J ≠ I} √(dmin_I / dmin_J) ε_{IJ}) I_{|I|}` satisfies `|xᵀ E x| ≤ xᵀ Δ x`, hence unconditionally `E + Δ ⪰ 0` and `E + Δ ⪯ 2 Δ` for ALL non-negative error envelopes `ε`.
4. **`BL.4` — `κ(T)`-Independent Spectral Condition Bound `1 + 2 δmax` for `SS-CBLR` (`compensated_blr_kappa_free_condition`):**
   - Whenever `0 < dmin (blk i) ≤ d i` and `∑_{J ≠ I} ε_{IJ} / √(dmin_I dmin_J) ≤ δmax` for ANY `δmax ≥ 0` (including `δmax ≥ 1`!), the compensated operator `Ã = A + E + Δ` satisfies `A ⪯ Ã ⪯ (1 + 2 δmax) A` and generalized Rayleigh condition spread `≤ 1 + 2 δmax` independent of `κ(T)` (in particular `≤ 11/10 = 1.10` at `δmax = 1/20` and `≤ 3/2 = 1.50` at `δmax = 1/4`).
5. **`BL.5` — Loewner Schur-Complement Monotonicity (`schur_monotonicity_under_psd_shift`):**
   - For any `2 × 2` symmetric block matrices satisfying `A11 ≻ 0` and `blockMat A11 A12 A22 ⪯ blockMat A11' A12' A22'` (allowing off-diagonal perturbations `A12' ≠ A12` as in `SS-CBLR`), `A11'` is SPD, the trailing Schur complements preserve Loewner order `S(A) ⪯ S(A')`, and SPD of `blockMat A11 A12 A22` implies SPD of both `S(A)` and `S(A')` — guaranteeing inductive pivot survival across the elimination tree.
6. **`BL.6` — Concrete `2 × 2` & Parametric Counterexamples Refuting `A_ii`-Scaled Truncation (`counterexample_diagonal_scaled_drop_fails`, `counterexample_diagonal_scaled_drop_all_tau`):**
   - Concrete witness (`d1 = d2 = 1`, `w = 10^8`, `τ = 1 / 10000`): `A = !![1 + w, -w; -w, 1 + w]` is SPD and `E` passes the `A_ii`-relative tolerance `∑_{j ≠ i} |E_{ij}| ≤ τ A_{ii}`, yet `xᵀ (A - E) x = -19998.0002 < 0` at `x = ![1, 1]` (immediate Cholesky breakdown). The parametric companion theorem proves NO positive diagonal-relative threshold `τ > 0` protects SPD (`w = 1 / τ` breaks positive definiteness).
7. **`BL.4-Program` & `BL.4-Derive` — Computable `Rat` Certificate Verifier & Sliver-Floodplain Witness (`verifyCompensatedBlrRat_sound`, `sliver_floodplain_blr_rat_verified`):**
   - `verifyCompensatedBlrRat` checks exact rational square-root lower bounds `sqrtLo_I² ≤ dmin_I`, exact block Frobenius norm bounds `‖E_{IJ}‖_F² ≤ ε_{IJ}²`, and storage-scaled row budgets `∑_{J ≠ I} ε_{IJ} / (sqrtLo_I * sqrtLo_J) ≤ δmax` using structural recursion (`finSum`, `finAll`), and transfers to the `BL.4` spectral sandwich. On the derived 4-cell, 2-block sliver-vs-floodplain instance (`100×` storage contrast, `w_sliver = 10^8`), it accepts at `δmax = 1/20` (certifying `A ⪯ Ã ⪯ (11/10) A`) and rejects at `δmax = 1/25`.

## Epistemic Honesty Note — Empirical Regime Boundary (`< 1M` vs `2.5M–10M+` Cells)

While `BL.1`–`BL.6` rigorously prove that storage-scaled compensated BLR (`SS-CBLR`) is unconditionally breakdown-free (`E + Δ ⪰ 0`, inductive Schur Loewner monotonicity) with a `κ(T)`-independent condition number bound `κ_prec ≤ 1 + 2 δmax` and expose why naive `A_ii`-scaled dropping breaks SPD, **an exact spectral guarantee does not automatically imply wall-clock speedup at every mesh scale**:

- In a real **980k-cell** empirical kill-test on **4–8 CPU cores**, exact supernodal Cholesky already executes near the CPU flop wall (`~70 GF/s` on 4 cores). In that `≤ 1M`-cell regime, the cost of `6–12` outer FP64 PCG backsolves required to recover exact `10⁻¹²` residuals outweighs the flop reduction achieved by compressing only the top-3 nested-dissection separator levels.
- Consequently, `SS-CBLR` should be understood honestly as a **`2.5M–10M+` cell asymptotic direct-preconditioner regime theorem** (where `O(N^{1.5})` top-separator factorization flops and memory overwhelm `O(N log N)` backsolve traffic), **not** as a wall-clock speedup below `1M` cells on 4–8 CPU cores.

## Replay

From the repository root with the pinned `leanprover/lean4:v4.36.0` toolchain and Mathlib cache:

```sh
GATE_PARANOID=1 bash gate/gate.sh --domain domains/compensated_blr_cholesky
```

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| Wall-clock speedup at `≤ 1M` cells on 4–8 CPU cores | No (empirically refuted at 980k; see Epistemic Honesty Note) | Exact supernodal Cholesky dominates at `≤ 1M` cells; `SS-CBLR` targets the `2.5M–10M+` cell asymptotic regime |
| IEEE-754 `f32`/`f64` rounding, RRQR Householder backward error, or `sqrt` rounding in `Δ_I` | No | `L1` uses exact `ℝ` and exact `ℚ` arithmetic; FP64 rounding margins require `L2`/`L4` probes (`PENDING-L2`) |
| Parabolic Bessel screening decay (`K_0`) or concrete off-diagonal numerical ranks `k(ε, Δt)` on real unstructured meshes | No | `BL.3`–`BL.4` take `ε_{IJ}` as abstract inputs; actual rank histograms are empirical (`PENDING-L2`) |
| PCG iteration counts, triangular backsolve bandwidth, or Rayon/GPU tile-DAG scheduling overhead | No (`BL.4` bounds generalized Rayleigh spread `≤ 1 + 2 δmax`, not runtime) | Requires compiled-engine PCG/factorization benchmarks (`PENDING-L2`) |
| Compiled Rust/C/CUDA implementation fidelity | No | Outside `L1` model proofs (`PENDING-L2`) |
| Physical validation, P.E. seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
