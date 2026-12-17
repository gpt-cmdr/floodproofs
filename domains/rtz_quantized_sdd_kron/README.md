# `domains/rtz_quantized_sdd_kron` — Proof-Carrying `Q0.16`/`Q0.8` Fixed-Point SDD Quantization & Exact Kron Sliver Condensation

**Status:** `HYPOTHESIS` / local Slurm Lean `v4.36.0` replay (`L1` exact arithmetic; `L2` compiled-engine probes `PENDING-L2`; Tier A SLSA CI not yet run).

## Layout

| Path | Role |
| :--- | :--- |
| `FloodLeanRtzQuantizedSddKron/Spec/Common.lean` | Shared vocabulary: `dot`, `normSq`, `matVec`, `matMul`, `quadForm`, `IsSymmetric`, `IsStrictPosDef`, `offDiag`, `offRowSum`, `rowMargin`, `SddMMatrixOn`, `SddMMatrix` |
| `FloodLeanRtzQuantizedSddKron/Spec/{RtzQuantization,KronCondensation}.lean` | Frozen definitions + Abstraction & Placeholder Ledgers |
| `Challenge/*.lean`, `Challenge.lean` | Frozen statements (`sorry`) checked by `lake comparator` |
| `FloodLeanRtzQuantizedSddKron/Proof/Common.lean` | ONE shared lemma library (`cross_sum_bounds`, `quadForm_diag_sub`, block `matVec` algebra, SDD bookkeeping) reused by every proof |
| `FloodLeanRtzQuantizedSddKron/Proof/*.lean` | Proofs |
| `FloodLeanRtzQuantizedSddKron/Witness/*.lean` | Non-vacuity witnesses + computable `rtzNum` checker proved sound once |

## Theorems (`L1`, zero `sorry`, zero custom axioms)

| ID | Theorem | Statement (exact arithmetic) |
| :--- | :--- | :--- |
| RQ.1a | `rtz_quant_bounds` | `0 ≤ ⌊2^b w⌋/2^b ≤ w` for every weight, ANY precision `b` |
| RQ.1b | `rtz_preserves_rowNormSdd` | RTZ keeps `w` symmetric, nonnegative and `∑_{j≠i} ŵ_ij < 1` |
| RQ.1c | `rtz_gershgorin_disks` | every RTZ Gershgorin disk `[1 - r̂_i, 1 + r̂_i] ⊂ (0, 2)`, `0 ≤ r̂_i ≤ r_i` |
| RQ.1d | `rtz_rayleigh_in_open_0_2` | `0 < xᵀ M̂ x < 2‖x‖²` for `M̂ = I - Ŵ`, every `x ≠ 0` |
| RQ.2 | `rtn_breaks_sdd_counterexample` | `w = 1279/1280`: RTZ `Q0.8` stays SDD; RTN `Q0.8` rounds to `1`, breaks SDD, gives `xᵀ M̂ x ≤ 0` and `xᵀ M̂ x ≥ 2‖x‖²` |
| RQ.3a | `kron_step_preserves_sdd_m_matrix` | one-pivot Kron/Schur step keeps a symmetric SDD M-matrix with non-decreasing row margins |
| RQ.3b | `kron_sliver_condensation_preserves_sdd_m_matrix` | same for ANY duplicate-free sliver pivot list (induction) |
| RQ.4a | `sliver_back_substitution_residual_zero` | `x_S = A_SS⁻¹(b_S - A_SF x_F)` gives `r_S = 0` for any `x_F` |
| RQ.4b | `kron_back_substitution_exact` | condensed solve + back-substitution gives zero residual on ALL rows |
| RQ.5a | `fourier_energy_bounds` | `∑ D x² ≤ xᵀ(D + L_C)x ≤ (1 + 2Fo)∑ D x²` |
| RQ.5b | `fourier_jacobi_rayleigh_bounds` | Rayleigh quotient of `D^{-1/2}(D + L_C)D^{-1/2}` in `[1, 1 + 2Fo]` |
| RQ.6a–c | `perm_congruence_preserves_{symmetric,spd,sdd_m_matrix}` | `P A Pᵀ` preserves symmetry, SPD, SDD M-matrix (margins permuted) |
| RQ.6d | `dry_tile_exact_zero` | decoupled dry rows (`A_DD` diagonal, `A_DW = 0`, `b_D = 0`) have `δ_D = 0` |

Witnesses (`spec/headline.txt`): `rowNormSdd_witness` (RTZ at `Q0.8`/`Q0.16`/`Q0.24`), `fourierValid_witness` (`Fo = 1 ≤ 20`), `sddMMatrixOn_witness` (derived 3-cell `D + L_C`, middle sliver eliminated), `sliverInverse_witness`, `isSymmetric_witness`, `isStrictPosDef_witness`, `sddMMatrix_witness` (with `Equiv.swap 0 2` reordering), `dryDecoupled_witness`. Checker: `rtzNum_sound` plus `rtz_q08_witness` / `rtz_q16_witness` / `rtz_q24_witness` discharged by `decide`.

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| That any engine kernel actually truncates (RTZ) on every code path, including saturation at `2^b - 1`, negative inputs, and integer overflow | No | `rtz` is an exact real model of truncation of a nonnegative weight (`PENDING-L2`) |
| Rounding inside smoother / Chebyshev sweeps that USE the quantized matrix | No | RQ.1 bounds the spectrum of the exactly stored `M̂`; sweep arithmetic is `PENDING-L2` |
| Equality of sequential one-pivot elimination with the dense block formula `A_FF - A_FS A_SS⁻¹ A_SF` for multi-node slivers | No | RQ.3b proves the structural invariants for sequential elimination; RQ.4 treats the block formula with an abstract exact right inverse `Sinv` |
| SPD of the condensed matrix restricted to a strict active subset (only symmetry, sign pattern and strict dominance on `F` are proved) | No | SPD of an SDD M-matrix on `F` follows classically; not formalized here |
| Floating-point accuracy of the sliver factorization (`A_SS Sinv = I` exactly is assumed) | No | `PENDING-L2` sliver residual probe |
| The `Fo_max ≤ 20` hierarchy-bypass threshold, PCG iteration counts, or how `Fo_max` is estimated | No | RQ.5 gives the exact Rayleigh window `[1, 1 + 2Fo]` only; iteration counts are empirical |
| Wetting/drying transitions or how dry tiles are classified | No | RQ.6d assumes the decoupled dry structure as an input |
| Physical validation, P.E. seal, or regulatory approval | No | Outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B) |
