module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.Common

/-!
# Spec `LStableParareal` (`TM.5`–`TM.6`)

Formal exact-arithmetic specification of:
1. **`TM.5` — Machine-Checked Refutation of Same-`θ` Parareal on `θ ≤ 2/3`:**
   For the `θ`-method stability function `R_θ(z) = (1 - (1 - θ) z) / (1 + θ z)`,
   the same-`θ` Parareal error amplification factor `ρ(θ, θ, m, z)` converges in the
   stiff limit `z → +∞` (for even `m ≥ 2` and `1/2 < θ < 1`) to
     `ρ_same(∞) = (a + a^m) / (1 - a)`, `a = (1 - θ) / θ`,
   which strictly exceeds `1` for every `θ ∈ (1/2, 2/3]` (and even for `θ = 7/10, m = 2`,
   where `ρ_same(∞) = 15/14 > 1`), proving stiff-mode divergence of same-`θ` Parareal!
2. **`TM.6` — L-Stable Coarse (`θ_G = 1`) Parareal Uniform Contraction + Dyadic Slab Alignment:**
   Pairing fine `θ_F ∈ [3/5, 1]` with an L-stable Backward-Euler coarse propagator
   (`θ_G = 1`, `R_1(z) = (1 + z)⁻¹`) yields uniform contraction over all `z > 0`:
   - `|e^{-u} - (1 + u)⁻¹| ≤ 3/10` and `|e^{-u} - (1 + u)⁻¹| / (1 - (1 + u)⁻¹) ≤ 1/3`
   - For `θ_F = 1`, `m ≥ 2`: `|R_1(z)^m - R_1(m z)| ≤ 3/10` and `ρ(1, 1, m, z) ≤ 1/3`
   - For all `θ_F ∈ [3/5, 1]`, even `m ≥ 2`: `|R_{θF}(z)^m - R_1(m z)| ≤ 1/2` and
     `ρ(θ_F, 1, m, z) ≤ 8/15 < 1`
   PLUS exact **dyadic Courant slab alignment**: if every adaptive step size `2^{e_k} Δt_min`
   divides `2^K Δt_min` (`e_k ≤ K`) and doubling only occurs on multiples of `2 * Δt`, then
   every coarse slab boundary `m * 2^K * Δt_min` is hit exactly without overshoot!

Definitions only. Trusted statement surface; provers never edit this file.

Literature context (public): J.-L. Lions, Y. Maday, & G. Turinici (2001), *C. R. Acad. Sci. Paris*
332(7), 661–668, DOI `10.1016/S0764-4442(00)01793-6`; M. J. Gander & S. Vandewalle (2007),
*SIAM J. Sci. Comput.* 29(2), 556–578, DOI `10.1137/05064607X` (Parareal convergence analysis).

## Abstraction & Placeholder Ledger — `LStableParareal`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Linear scalar Dahlquist test mode `y' = -λ y` with real positive stiffness `z = λ Δt > 0` (omits complex eigenvalues from advective/hyperbolic shallow-water terms and nonlinear stage-dependent operators) | abstract-input | Linearized diffusion-wave Parareal stability model (analytical L1 model) | `PENDING-L2: 2D nonlinear diffusive-wave & shallow-water Parareal iteration sweep` |
| Even sub-step ratio `m ≥ 2` in `SameThetaStiffValid` and `LStableFineValid` (odd `m` exhibits partial sign cancellation at `z → ∞` for same-`θ` and negative `R_{θF}(z)^m` for L-stable coarse; odd-`m` behavior requires separate analysis) | skipped-branch | Parareal slab sub-step ratio selector (analytical L1 model) | `PENDING-L2: odd-vs-even sub-step ratio Parareal spectrum test` |
| Exact dyadic integer multiples `n_k * Δt_min` in `DyadicSlabSchedule` (omits IEEE-754 binary/decimal rounding when `Δt_min` is not an exact power of two) | abstract-input | Adaptive Courant dyadic timestep scheduler (analytical L1 model) | `PENDING-L2: fp64 dyadic time-accumulation rounding vs exact integer tick counter` |
-/

@[expose] public section

noncomputable section

open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.LStableParareal

/-- Hypothesis bundle for stiff-mode divergence of same-`θ` Parareal:
`1/2 < θ ≤ 2/3` and even sub-step ratio `m ≥ 2`. -/
structure SameThetaStiffValid (θ : ℝ) (m : ℕ) : Prop where
  hThetaGtHalf : 1 / 2 < θ
  hThetaLeTwoThirds : θ ≤ 2 / 3
  hMGeTwo : 2 ≤ m
  hMEven : Even m

/-- Hypothesis bundle for L-stable Backward-Euler Parareal (`θ_F = θ_G = 1`):
sub-step ratio `m ≥ 2` and positive modal stiffness `z > 0`. -/
structure BackwardEulerPararealValid (m : ℕ) (z : ℝ) : Prop where
  hMGeTwo : 2 ≤ m
  hZPos : 0 < z

/-- Hypothesis bundle for L-stable coarse (`θ_G = 1`) Parareal with semi-implicit fine
propagator `θ_F ∈ [3/5, 1]`, even sub-step ratio `m ≥ 2`, and modal stiffness `z > 0`. -/
structure LStableFineValid (θF : ℝ) (m : ℕ) (z : ℝ) : Prop where
  hThetaLo : 3 / 5 ≤ θF
  hThetaHi : θF ≤ 1
  hMGeTwo : 2 ≤ m
  hMEven : Even m
  hZPos : 0 < z

/-- Validity bundle for a dyadic Courant timestep schedule with maximum level `K`:
starts at tick `0`, every step exponent satisfies `e_k ≤ K` (step size `2^{e_k}` divides `2^K`),
each step advances `n_{k+1} = n_k + 2^{e_k}`, and step doubling (`e_{k+1} = e_k + 1`) is
permitted only when `n_{k+1}` is an exact multiple of `2 * 2^{e_k} = 2^{e_k + 1}`. -/
structure DyadicSlabSchedule (K : ℕ) (nSeq eSeq : ℕ → ℕ) : Prop where
  hStart : nSeq 0 = 0
  hExpBound : ∀ k, eSeq k ≤ K
  hStep : ∀ k, nSeq (k + 1) = nSeq k + 2 ^ eSeq k
  hAdapt : ∀ k, eSeq (k + 1) ≤ eSeq k ∨
    (eSeq (k + 1) = eSeq k + 1 ∧ 2 ^ (eSeq k + 1) ∣ nSeq (k + 1))

end FloodLeanAlgebraicTnnmgMultirate.LStableParareal
