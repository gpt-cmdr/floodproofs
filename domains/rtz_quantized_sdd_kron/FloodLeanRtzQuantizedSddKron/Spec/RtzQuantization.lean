module

public import FloodLeanRtzQuantizedSddKron.Spec.Common

/-!
# Spec `RtzQuantization` (Proof-Carrying `Q0.b` Fixed-Point SDD Quantization & Fourier Conditioning)

Formal exact-arithmetic specification of:
1. Round-toward-zero (RTZ) unsigned fixed-point quantization `ŵ = ⌊2^b w⌋ / 2^b` of the
   off-diagonal weights of a row-normalized symmetric SDD M-matrix `M = I - W`
   (`M i i = 1`, `M i j = -w i j`, `w ≥ 0`, `∑_{j ≠ i} w i j < 1`) for ANY precision `b`
   (covering `Q0.8`, `Q0.16`, `Q0.24`): weights shrink, strict diagonal dominance and every
   Gershgorin disk inside `(0, 2)` survive, and the Rayleigh quotient of `M̂` lies in `(0, 2)`.
2. A machine-checked refutation: round-to-nearest (RTN) `⌊2^b w + 1/2⌋ / 2^b` can round a
   strictly dominant row up to `∑_{j ≠ i} ŵ i j = 1`, producing eigenvalues `0` and `2`.
3. Parabolic Fourier-number conditioning: for `A = D + L_C` with `D > 0` and a symmetric
   nonnegative-conductance graph Laplacian `L_C`, the Jacobi-scaled `D^{-1/2} A D^{-1/2}` has
   Rayleigh quotient in `[1, 1 + 2 Fo]` whenever every `Fo_i = (L_C)_{i i} / D_i ≤ Fo`.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `RtzQuantization`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Weights `w : n → n → ℝ` are exact reals; the engine stores normalized weights in unsigned `Q0.b` integers | abstract-input | proposed fixed-point SDD coarse storage | `PENDING-L2: integer kernel reproduces ⌊2^b w⌋ bit-exactly` |
| `rtz b x = ⌊2^b x⌋ / 2^b` models truncating conversion of a NONNEGATIVE real; negative inputs and saturation at `2^b - 1` are not modelled | abstract-input | proposed fixed-point SDD coarse storage | `PENDING-L2: saturation and sign handling probe` |
| Arithmetic on the quantized matrix (Chebyshev/Jacobi sweeps, accumulation) is exact here; accumulator overflow and rounding of the sweep itself are omitted | skipped-branch | proposed fixed-point smoother | `PENDING-L2: accumulator width and sweep rounding probe` |
| `Fo` is an upper bound on the per-cell Fourier numbers; how the engine estimates `Fo_max` (and the `≤ 20` hierarchy-bypass threshold) is not modelled | abstract-input | proposed 0-hierarchy PCG bypass heuristic | `PENDING-L2: Fo_max vs PCG iteration-count sweep` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron.RtzQuantization

/-- Row-normalized symmetric SDD weights: `M = I - W` with `w ≥ 0`, `w` symmetric and every
off-diagonal row sum strictly below `1` (the diagonal entries `w i i` are ignored). -/
structure RowNormSdd {n : Type*} [Fintype n] [DecidableEq n] (w : n → n → ℝ) : Prop where
  hSymm : IsSymmetric w
  hNonneg : ∀ i j, 0 ≤ w i j
  hRowLt : ∀ i, offRowSum w i < 1

/-- Row-normalized matrix `M i i = 1`, `M i j = -w i j` for `i ≠ j`. -/
def normMat {n : Type*} [DecidableEq n] (w : n → n → ℝ) (i j : n) : ℝ :=
  if i = j then 1 else -w i j

/-- Round-toward-zero unsigned `Q0.b` fixed-point value `⌊2^b x⌋ / 2^b`. -/
def rtz (b : ℕ) (x : ℝ) : ℝ :=
  ((⌊(2 : ℝ) ^ b * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ b

/-- Round-to-nearest (ties up) unsigned `Q0.b` fixed-point value `⌊2^b x + 1/2⌋ / 2^b`. -/
def rtn (b : ℕ) (x : ℝ) : ℝ :=
  ((⌊(2 : ℝ) ^ b * x + 1 / 2⌋ : ℤ) : ℝ) / (2 : ℝ) ^ b

/-- Entrywise RTZ quantization of the weights. -/
def quantRtz {n : Type*} (b : ℕ) (w : n → n → ℝ) (i j : n) : ℝ :=
  rtz b (w i j)

/-- Entrywise RTN quantization of the weights. -/
def quantRtn {n : Type*} (b : ℕ) (w : n → n → ℝ) (i j : n) : ℝ :=
  rtn b (w i j)

/-- Graph Laplacian of conductances `c`: `L i i = ∑_{j ≠ i} c i j`, `L i j = -c i j`. -/
def laplacian {n : Type*} [Fintype n] [DecidableEq n] (c : n → n → ℝ) (i j : n) : ℝ :=
  if i = j then offRowSum c i else -c i j

/-- Parabolic (implicit diffusion) operator `A = D + L_C` with storage diagonal `D`. -/
def parabolicMat {n : Type*} [Fintype n] [DecidableEq n] (D : n → ℝ) (c : n → n → ℝ)
    (i j : n) : ℝ :=
  (if i = j then D i else 0) + laplacian c i j

/-- Symmetric Jacobi scaling `(D^{-1/2} A D^{-1/2})_{i j} = A i j / (√(D i) √(D j))`. -/
def jacobiScaled {n : Type*} (A : n → n → ℝ) (D : n → ℝ) (i j : n) : ℝ :=
  A i j / (Real.sqrt (D i) * Real.sqrt (D j))

/-- Parabolic Fourier-number hypothesis bundle: positive storage `D`, symmetric nonnegative
conductances `c`, and every cell Fourier number `Fo_i = (L_C)_{i i} / D_i` at most `Fo`. -/
structure FourierValid {n : Type*} [Fintype n] [DecidableEq n]
    (D : n → ℝ) (c : n → n → ℝ) (Fo : ℝ) : Prop where
  hDPos : ∀ i, 0 < D i
  hSymm : IsSymmetric c
  hNonneg : ∀ i j, 0 ≤ c i j
  hFo : ∀ i, laplacian c i i / D i ≤ Fo

end FloodLeanRtzQuantizedSddKron.RtzQuantization
