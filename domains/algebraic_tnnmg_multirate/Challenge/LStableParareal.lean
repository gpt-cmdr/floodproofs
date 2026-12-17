module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.LStableParareal

/-! Frozen challenge statements for `LStableParareal` (`TM.5`–`TM.6`).
Trusted statement surface; provers never edit this file. -/

@[expose] public section

open Filter
open scoped Topology
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.LStableParareal

/-- TM.5a Exact stiff-limit convergence of the same-`θ` Parareal amplification factor:
for `1/2 < θ < 1` and even `m ≥ 2`, `pararealRho θ θ m z → (a + a^m) / (1 - a)` as `z → +∞`
where `a = (1 - θ) / θ`. -/
theorem theta_parareal_stiff_limit (θ : ℝ) (m : ℕ)
    (hGtHalf : 1 / 2 < θ) (hLtOne : θ < 1) (hMGeTwo : 2 ≤ m) (hMEven : Even m) :
    Tendsto (fun z : ℝ => pararealRho θ θ m z) atTop (𝓝 (stiffLimitAmp θ m)) := sorry

/-- TM.5 Machine-checked refutation of same-`θ` Parareal on `θ ∈ (1/2, 2/3]`:
for every `θ ∈ (1/2, 2/3]` and even `m ≥ 2`, the stiff-limit amplification factor strictly
exceeds `1` (`1 < (a + a^m) / (1 - a)`), and consequently `pararealRho θ θ m z > 1`
for all sufficiently stiff modes `z ≥ z₀`. -/
theorem theta_parareal_stiff_divergence (θ : ℝ) (m : ℕ)
    (h : SameThetaStiffValid θ m) :
    1 < stiffLimitAmp θ m ∧
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ z : ℝ, z₀ ≤ z → 1 < pararealRho θ θ m z := sorry

/-- TM.5b Concrete rational divergence witness at `θ = 3/5, m = 2` (discharged via computable
`Rat` checker): stiff-limit factor `10/3 > 1` and finite-mode divergence at `z = 100`. -/
theorem theta_parareal_witness_three_fifths :
    stiffLimitAmp (3 / 5 : ℝ) 2 = 10 / 3 ∧
    1 < stiffLimitAmp (3 / 5 : ℝ) 2 ∧
    1 < pararealRho (3 / 5 : ℝ) (3 / 5 : ℝ) 2 100 := sorry

/-- TM.5c Concrete rational divergence witness at `θ = 7/10, m = 2` (showing divergence persists
even beyond `θ = 2/3` up to `1/√2`): stiff-limit factor `15/14 > 1` and finite-mode divergence
at `z = 100`. -/
theorem theta_parareal_witness_seven_tenths :
    stiffLimitAmp (7 / 10 : ℝ) 2 = 15 / 14 ∧
    1 < stiffLimitAmp (7 / 10 : ℝ) 2 ∧
    1 < pararealRho (7 / 10 : ℝ) (7 / 10 : ℝ) 2 100 := sorry

/-- TM.6a Continuous-time L-stable Backward-Euler Parareal uniform bounds for all `u > 0`:
`|e^{-u} - (1 + u)⁻¹| ≤ 3/10` and Gander–Vandewalle factor
`|e^{-u} - (1 + u)⁻¹| / (1 - (1 + u)⁻¹) ≤ 1/3 < 1`. -/
theorem exp_backward_euler_discrepancy_bound (u : ℝ) (hu : 0 < u) :
    |Real.exp (-u) - (1 + u)⁻¹| ≤ 3 / 10 ∧
    |Real.exp (-u) - (1 + u)⁻¹| / (1 - (1 + u)⁻¹) ≤ 1 / 3 := sorry

/-- TM.6b Discrete Backward-Euler (`θ_F = θ_G = 1`) Parareal uniform contraction:
for all `m ≥ 2` and all `z > 0`, `|R_1(z)^m - R_1(m z)| ≤ 3/10` and `ρ(1, 1, m, z) ≤ 1/3`. -/
theorem backward_euler_parareal_contraction (m : ℕ) (z : ℝ)
    (h : BackwardEulerPararealValid m z) :
    |thetaAmp 1 z ^ m - thetaAmp 1 ((m : ℝ) * z)| ≤ 3 / 10 ∧
    pararealRho 1 1 m z ≤ 1 / 3 := sorry

/-- TM.6 L-stable coarse (`θ_G = 1`) Parareal uniform contraction over `θ_F ∈ [3/5, 1]`:
for all `θ_F ∈ [3/5, 1]`, all even `m ≥ 2`, and all `z > 0`, pairing fine `θ_F` with
L-stable Backward-Euler coarse `θ_G = 1` gives strict uniform contraction:
`|R_{θF}(z)^m - R_1(m z)| ≤ 1/2 < 1` AND `ρ(θ_F, 1, m, z) ≤ 8/15 < 1`. -/
theorem lstable_coarse_parareal_uniform_contraction (θF : ℝ) (m : ℕ) (z : ℝ)
    (h : LStableFineValid θF m z) :
    |thetaAmp θF z ^ m - thetaAmp 1 ((m : ℝ) * z)| ≤ 1 / 2 ∧
    pararealRho θF 1 m z ≤ 8 / 15 := sorry

/-- TM.6c Dyadic Courant slab alignment: under `DyadicSlabSchedule K nSeq eSeq`,
every step stays aligned (`2^{e_k} ∣ n_k`), and every coarse slab boundary `m * 2^K * Δt_min`
is hit at an exact step `k` with zero overshoot. -/
theorem dyadic_courant_slab_alignment (K : ℕ) (nSeq eSeq : ℕ → ℕ)
    (h : DyadicSlabSchedule K nSeq eSeq) :
    (∀ k : ℕ, 2 ^ eSeq k ∣ nSeq k) ∧
    (∀ m : ℕ, ∃ k : ℕ, nSeq k = m * 2 ^ K) ∧
    (∀ (m : ℕ) (dtMin : ℝ), ∃ k : ℕ, (nSeq k : ℝ) * dtMin = (m : ℝ) * (2 : ℝ) ^ K * dtMin) := sorry

/-- TM.6d Counterexample showing unaligned step doubling overshoots the slab boundary:
doubling at tick `1` (not a multiple of `2`) for `K = 1` jumps `0 → 1 → 3 → ...`, never
hitting the coarse slab boundary `m * 2^1 = 2`. -/
theorem unaligned_doubling_overshoots_slab :
    ∃ (nSeq eSeq : ℕ → ℕ),
      nSeq 0 = 0 ∧
      (∀ k, eSeq k ≤ 1) ∧
      (∀ k, nSeq (k + 1) = nSeq k + 2 ^ eSeq k) ∧
      (∀ k, nSeq k ≠ 1 * 2 ^ 1) := sorry

end FloodLeanAlgebraicTnnmgMultirate.LStableParareal
