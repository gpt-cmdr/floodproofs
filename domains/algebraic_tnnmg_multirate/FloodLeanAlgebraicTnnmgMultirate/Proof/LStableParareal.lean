module

public import FloodLeanAlgebraicTnnmgMultirate.Spec.LStableParareal
public import FloodLeanAlgebraicTnnmgMultirate.Proof.Common

/-!
# Proof `LStableParareal` (`TM.5`–`TM.6`)

Proof plan — `LStableParareal` (`TM.5`–`TM.6`)
Strategy: Reuse `bernoulli_one_add`, `exp_neg_lower_third`, `theta35_ge_exp_neg_six_fifths`,
`exp_neg_six_fifths_bound`, `thetaAmp_le_backwardEuler`, and computable `Rat` checker soundness
lemmas from `Proof/Common.lean`. For `TM.5`, prove `Tendsto (thetaAmp θ) atTop (𝓝 (-a))` via
`tendsto_inv_atTop_zero`, lift to `pararealRho θ θ m z → (a + a^m) / (1 - a)` for even `m ≥ 2`,
prove `1 < (a + a^m) / (1 - a)` on `θ ∈ (1/2, 2/3]`, extract finite-`z` divergence via
`Filter.Tendsto.eventually`, and discharge the `θ = 3/5` and `θ = 7/10` (`m = 2`) witnesses via
`decide`. For `TM.6`, close the continuous-time `|e^{-u} - (1+u)⁻¹| ≤ 3/10` bound via
`e^{-u} ≥ (1 - u/3)^3` and the `Q(1+t) = 3 - t + 20t^2 + 10t^2(4-t^2)` sum-of-squares identity,
close the Gander–Vandewalle `≤ 1/3` bound via `exp_neg_lower_third` (pure `Real.add_one_le_exp`
plus 40-interval computable dyadic grid `decide`), lift to discrete Backward-Euler (`≤ 3/10`, `≤ 1/3`)
and to all `θ_F ∈ [3/5, 1]` with even `m ≥ 2` (`≤ 1/2`, `≤ 8/15`), and prove dyadic Courant slab
alignment by divisibility induction + strong induction on remaining ticks.
Lemmas: `theta_parareal_stiff_limit` (proved) · `theta_parareal_stiff_divergence` (proved) ·
  `theta_parareal_witness_three_fifths` (proved) · `theta_parareal_witness_seven_tenths` (proved) ·
  `exp_backward_euler_discrepancy_bound` (proved) · `backward_euler_parareal_contraction` (proved) ·
  `lstable_coarse_parareal_uniform_contraction` (proved) · `dyadic_courant_slab_alignment` (proved) ·
  `unaligned_doubling_overshoots_slab` (proved)
Paired L2 magnitude/boundary probes: PENDING-L2 (see Spec Abstraction & Placeholder Ledger).
first_unjustified_step: Linear real-spectrum Dahlquist modes (`z > 0`) and exact dyadic integer
ticks are assumed; nonlinear stage-dependent operators, advective complex eigenvalues, odd `m`, and
floating-point timestamp accumulation remain PENDING-L2.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology
open FloodLeanAlgebraicTnnmgMultirate.Common

namespace FloodLeanAlgebraicTnnmgMultirate.LStableParareal

/-! ### Part 1: Same-`θ` Stiff-Limit Divergence (`TM.5`) -/

private lemma tendsto_thetaAmp_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun z : ℝ => thetaAmp θ z) atTop (𝓝 (-((1 - θ) / θ))) := by
  have h1 : Tendsto (fun z : ℝ => (z⁻¹ - (1 - θ)) / (z⁻¹ + θ)) atTop
      (𝓝 ((0 - (1 - θ)) / (0 + θ))) :=
    (tendsto_inv_atTop_zero.sub_const (1 - θ)).div
      (tendsto_inv_atTop_zero.add_const θ) (by linarith)
  have hlim : (0 - (1 - θ)) / (0 + θ) = -((1 - θ) / θ) := by ring
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  unfold thetaAmp
  have hden1 : 1 + θ * z ≠ 0 := by nlinarith
  have hden2 : z⁻¹ + θ ≠ 0 := by
    have : 0 < z⁻¹ := inv_pos.mpr hz
    linarith
  have hz0 : z ≠ 0 := ne_of_gt hz
  field_simp [hz0, hden1, hden2]

/-- TM.5a Exact stiff-limit convergence of the same-`θ` Parareal amplification factor:
for `1/2 < θ < 1` and even `m ≥ 2`, `pararealRho θ θ m z → (a + a^m) / (1 - a)` as `z → +∞`
where `a = (1 - θ) / θ`. -/
theorem theta_parareal_stiff_limit (θ : ℝ) (m : ℕ)
    (hGtHalf : 1 / 2 < θ) (hLtOne : θ < 1) (hMGeTwo : 2 ≤ m) (hMEven : Even m) :
    Tendsto (fun z : ℝ => pararealRho θ θ m z) atTop (𝓝 (stiffLimitAmp θ m)) := by
  have hθpos : 0 < θ := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let a : ℝ := (1 - θ) / θ
  have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hθpos)
  have ha_lt_one : a < 1 := by
    dsimp only [a]
    rw [div_lt_one hθpos]
    linarith
  have hF1 : Tendsto (fun z : ℝ => thetaAmp θ z) atTop (𝓝 (-a)) :=
    tendsto_thetaAmp_atTop hθpos
  have hFm : Tendsto (fun z : ℝ => thetaAmp θ z ^ m) atTop (𝓝 ((-a) ^ m)) :=
    hF1.pow m
  have hG : Tendsto (fun z : ℝ => thetaAmp θ ((m : ℝ) * z)) atTop (𝓝 (-a)) :=
    hF1.comp (Filter.Tendsto.const_mul_atTop hmpos tendsto_id)
  have hnum : Tendsto (fun z : ℝ => |thetaAmp θ z ^ m - thetaAmp θ ((m : ℝ) * z)|)
      atTop (𝓝 |(-a) ^ m - (-a)|) :=
    (hFm.sub hG).abs
  have hden : Tendsto (fun z : ℝ => 1 - |thetaAmp θ ((m : ℝ) * z)|)
      atTop (𝓝 (1 - |-a|)) :=
    tendsto_const_nhds.sub hG.abs
  have hden_ne : 1 - |-a| ≠ 0 := by
    rw [abs_neg, abs_of_nonneg ha_nonneg]
    linarith
  have hquot := hnum.div hden hden_ne
  have heq_lim : |(-a) ^ m - (-a)| / (1 - |-a|) = stiffLimitAmp θ m := by
    rw [hMEven.neg_pow a, abs_neg, abs_of_nonneg ha_nonneg]
    have hpos : 0 ≤ a ^ m - -a := by
      have : 0 ≤ a ^ m := pow_nonneg ha_nonneg m
      linarith
    rw [abs_of_nonneg hpos]
    unfold stiffLimitAmp
    dsimp only [a]
    ring
  rw [heq_lim] at hquot
  exact hquot

/-- TM.5 Machine-checked refutation of same-`θ` Parareal on `θ ∈ (1/2, 2/3]`:
for every `θ ∈ (1/2, 2/3]` and even `m ≥ 2`, the stiff-limit amplification factor strictly
exceeds `1` (`1 < (a + a^m) / (1 - a)`), and consequently `pararealRho θ θ m z > 1`
for all sufficiently stiff modes `z ≥ z₀`. -/
theorem theta_parareal_stiff_divergence (θ : ℝ) (m : ℕ)
    (h : SameThetaStiffValid θ m) :
    1 < stiffLimitAmp θ m ∧
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ z : ℝ, z₀ ≤ z → 1 < pararealRho θ θ m z := by
  have hθpos : 0 < θ := by linarith [h.hThetaGtHalf]
  have hθlt1 : θ < 1 := by linarith [h.hThetaLeTwoThirds]
  let a : ℝ := (1 - θ) / θ
  have ha_ge_half : (1 / 2 : ℝ) ≤ a := by
    dsimp only [a]
    rw [le_div_iff₀ hθpos]
    linarith [h.hThetaLeTwoThirds]
  have ha_lt_one : a < 1 := by
    dsimp only [a]
    rw [div_lt_one hθpos]
    linarith [h.hThetaGtHalf]
  have ha_pos : 0 < a := by linarith
  have ham_pos : 0 < a ^ m := pow_pos ha_pos m
  have hdiv : 1 < stiffLimitAmp θ m := by
    unfold stiffLimitAmp
    change 1 < (a + a ^ m) / (1 - a)
    rw [one_lt_div (by linarith)]
    linarith
  refine ⟨hdiv, ?_⟩
  have hlim := theta_parareal_stiff_limit θ m h.hThetaGtHalf hθlt1 h.hMGeTwo h.hMEven
  have hev : ∀ᶠ z : ℝ in atTop, 1 < pararealRho θ θ m z :=
    hlim.eventually (Ioi_mem_nhds hdiv)
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨max N 1, lt_of_lt_of_le (by norm_num) (le_max_right N 1),
    fun z hz => hN z (le_trans (le_max_left N 1) hz)⟩

/-- TM.5b Concrete rational divergence witness at `θ = 3/5, m = 2` (discharged via computable
`Rat` checker): stiff-limit factor `10/3 > 1` and finite-mode divergence at `z = 100`. -/
theorem theta_parareal_witness_three_fifths :
    stiffLimitAmp (3 / 5 : ℝ) 2 = 10 / 3 ∧
    1 < stiffLimitAmp (3 / 5 : ℝ) 2 ∧
    1 < pararealRho (3 / 5 : ℝ) (3 / 5 : ℝ) 2 100 := by
  have hstiff := (checkStiffDivergenceRat_sound (θ := 3 / 5) (m := 2)
    (by unfold checkStiffDivergenceRat stiffLimitAmpRat; simp only [Bool.and_eq_true, decide_eq_true_eq]; norm_num)).2.2
  have hfin := (checkFinitePararealDivergenceRat_sound (θ := 3 / 5) (m := 2) (z := 100)
    (by unfold checkFinitePararealDivergenceRat pararealRhoRat thetaAmpRat; simp only [Bool.and_eq_true, decide_eq_true_eq]; norm_num)).2.2.2
  push_cast at hstiff hfin
  refine ⟨?_, hstiff, hfin⟩
  unfold stiffLimitAmp
  norm_num

/-- TM.5c Concrete rational divergence witness at `θ = 7/10, m = 2` (showing divergence persists
even beyond `θ = 2/3` up to `1/√2`): stiff-limit factor `15/14 > 1` and finite-mode divergence
at `z = 100`. -/
theorem theta_parareal_witness_seven_tenths :
    stiffLimitAmp (7 / 10 : ℝ) 2 = 15 / 14 ∧
    1 < stiffLimitAmp (7 / 10 : ℝ) 2 ∧
    1 < pararealRho (7 / 10 : ℝ) (7 / 10 : ℝ) 2 100 := by
  have hstiff := (checkStiffDivergenceRat_sound (θ := 7 / 10) (m := 2)
    (by unfold checkStiffDivergenceRat stiffLimitAmpRat; simp only [Bool.and_eq_true, decide_eq_true_eq]; norm_num)).2.2
  have hfin := (checkFinitePararealDivergenceRat_sound (θ := 7 / 10) (m := 2) (z := 100)
    (by unfold checkFinitePararealDivergenceRat pararealRhoRat thetaAmpRat; simp only [Bool.and_eq_true, decide_eq_true_eq]; norm_num)).2.2.2
  push_cast at hstiff hfin
  refine ⟨?_, hstiff, hfin⟩
  unfold stiffLimitAmp
  norm_num

/-! ### Part 2: L-Stable Coarse (`θ_G = 1`) Parareal Uniform Contraction (`TM.6`) -/

/-- TM.6a Continuous-time L-stable Backward-Euler Parareal uniform bounds for all `u > 0`:
`|e^{-u} - (1 + u)⁻¹| ≤ 3/10` and Gander–Vandewalle factor
`|e^{-u} - (1 + u)⁻¹| / (1 - (1 + u)⁻¹) ≤ 1/3 < 1`. -/
theorem exp_backward_euler_discrepancy_bound (u : ℝ) (hu : 0 < u) :
    |Real.exp (-u) - (1 + u)⁻¹| ≤ 3 / 10 ∧
    |Real.exp (-u) - (1 + u)⁻¹| / (1 - (1 + u)⁻¹) ≤ 1 / 3 := by
  have h1u : 0 < 1 + u := by linarith
  have hexp_le : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1u (by linarith [Real.add_one_le_exp u])
  have habs : |Real.exp (-u) - (1 + u)⁻¹| = (1 + u)⁻¹ - Real.exp (-u) := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]
  constructor
  · by_cases hbig : (7 / 3 : ℝ) ≤ u
    · have hinv : (1 + u)⁻¹ ≤ 3 / 10 := by
        rw [← one_div, div_le_iff₀ h1u]
        linarith
      linarith [Real.exp_pos (-u)]
    · have hbig' : u < (7 / 3 : ℝ) := not_le.mp hbig
      have hbase : 0 ≤ 1 - u / 3 := by linarith
      have hcube : (1 - u / 3) ^ 3 ≤ Real.exp (-u) := by
        have h1 : 1 - u / 3 ≤ Real.exp (-u / 3) := by linarith [Real.add_one_le_exp (-u / 3)]
        have hpow : (1 - u / 3) ^ 3 ≤ (Real.exp (-u / 3)) ^ 3 := pow_le_pow_left₀ hbase h1 3
        have hexp3 : (Real.exp (-u / 3)) ^ 3 = Real.exp (-u) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        linarith
      have hpoly : (1 + u)⁻¹ - (1 - u / 3) ^ 3 ≤ 3 / 10 := by
        have hmul : 0 ≤ (3 / 10 + (1 - u / 3) ^ 3) * (1 + u) - 1 := by
          let t : ℝ := 2 - u
          have ht1 : -(1 / 3 : ℝ) < t := by dsimp only [t]; linarith
          have ht2 : t < 2 := by dsimp only [t]; linarith
          have hfact : 270 * ((3 / 10 + (1 - u / 3) ^ 3) * (1 + u) - 1) =
              (3 - t + 20 * t ^ 2) + 10 * t ^ 2 * (4 - t ^ 2) := by
            dsimp only [t]; ring
          have h1 : 0 ≤ 3 - t + 20 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 40)]
          have h2 : 0 ≤ 4 - t ^ 2 := by nlinarith
          have h3 : 0 ≤ 10 * t ^ 2 * (4 - t ^ 2) := by positivity
          linarith
        have hinv : (1 + u)⁻¹ ≤ 3 / 10 + (1 - u / 3) ^ 3 := by
          rw [← one_div, div_le_iff₀ h1u]
          linarith
        linarith
      linarith
  · have hden_eq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [ne_of_gt h1u]
      ring
    have hden_pos : 0 < 1 - (1 + u)⁻¹ := by
      rw [hden_eq]; exact div_pos hu h1u
    rw [div_le_iff₀ hden_pos, hden_eq]
    have hgoal : 1 - u / 3 ≤ (1 + u) * Real.exp (-u) →
        (1 + u)⁻¹ - Real.exp (-u) ≤ 1 / 3 * (u / (1 + u)) := by
      intro hmain
      have h1 : (1 + u) * ((1 + u)⁻¹ - Real.exp (-u)) ≤ (1 + u) * (1 / 3 * (u / (1 + u))) := by
        have hL : (1 + u) * ((1 + u)⁻¹ - Real.exp (-u)) = 1 - (1 + u) * Real.exp (-u) := by
          field_simp [ne_of_gt h1u]
        have hR : (1 + u) * (1 / 3 * (u / (1 + u))) = u / 3 := by
          field_simp [ne_of_gt h1u]
        rw [hL, hR]
        linarith
      exact le_of_mul_le_mul_left h1 h1u
    apply hgoal
    by_cases hbig : (3 : ℝ) ≤ u
    · have : 0 ≤ (1 + u) * Real.exp (-u) := mul_nonneg (le_of_lt h1u) (le_of_lt (Real.exp_pos (-u)))
      linarith
    · exact exp_neg_lower_third hu (not_le.mp hbig)

/-- TM.6b Discrete Backward-Euler (`θ_F = θ_G = 1`) Parareal uniform contraction:
for all `m ≥ 2` and all `z > 0`, `|R_1(z)^m - R_1(m z)| ≤ 3/10` and `ρ(1, 1, m, z) ≤ 1/3`. -/
theorem backward_euler_parareal_contraction (m : ℕ) (z : ℝ)
    (h : BackwardEulerPararealValid m z) :
    |thetaAmp 1 z ^ m - thetaAmp 1 ((m : ℝ) * z)| ≤ 3 / 10 ∧
    pararealRho 1 1 m z ≤ 1 / 3 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have hm2 := h.hMGeTwo
    exact_mod_cast (by omega : 0 < m)
  have hu : 0 < (m : ℝ) * z := mul_pos hmpos h.hZPos
  have h1z : 0 < 1 + z := by linarith [h.hZPos]
  have h1u : 0 < 1 + (m : ℝ) * z := by linarith
  have hbern : 1 + (m : ℝ) * z ≤ (1 + z) ^ m := bernoulli_one_add m (le_of_lt h.hZPos)
  have hexp_pow : (1 + z) ^ m ≤ Real.exp ((m : ℝ) * z) := by
    have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have hp := pow_le_pow_left₀ (le_of_lt h1z) h1 m
    rw [← Real.exp_nat_mul] at hp
    exact hp
  have hR1_le : ((1 + z) ^ m)⁻¹ ≤ (1 + (m : ℝ) * z)⁻¹ :=
    inv_anti₀ h1u hbern
  have hexp_le_R1 : Real.exp (-((m : ℝ) * z)) ≤ ((1 + z) ^ m)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (pow_pos h1z m) hexp_pow
  have hdisc_le :
      |thetaAmp 1 z ^ m - thetaAmp 1 ((m : ℝ) * z)| ≤
        |Real.exp (-((m : ℝ) * z)) - (1 + (m : ℝ) * z)⁻¹| := by
    rw [thetaAmp_one, thetaAmp_one, inv_pow]
    have h1 : |((1 + z) ^ m)⁻¹ - (1 + (m : ℝ) * z)⁻¹| =
        (1 + (m : ℝ) * z)⁻¹ - ((1 + z) ^ m)⁻¹ := by
      rw [abs_of_nonpos (by linarith)]; ring
    have h2 : |Real.exp (-((m : ℝ) * z)) - (1 + (m : ℝ) * z)⁻¹| =
        (1 + (m : ℝ) * z)⁻¹ - Real.exp (-((m : ℝ) * z)) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2]
    linarith
  have hcont := exp_backward_euler_discrepancy_bound ((m : ℝ) * z) hu
  refine ⟨le_trans hdisc_le hcont.1, ?_⟩
  unfold pararealRho
  have hR1_pos : 0 < thetaAmp 1 ((m : ℝ) * z) := by
    rw [thetaAmp_one]; exact inv_pos.mpr h1u
  have hR1_abs : |thetaAmp 1 ((m : ℝ) * z)| = (1 + (m : ℝ) * z)⁻¹ := by
    rw [abs_of_pos hR1_pos, thetaAmp_one]
  rw [hR1_abs]
  have hden_pos : 0 < 1 - (1 + (m : ℝ) * z)⁻¹ := by
    have : (1 + (m : ℝ) * z)⁻¹ < 1 := by
      rw [← one_div, div_lt_one h1u]; linarith
    linarith
  exact le_trans (div_le_div_of_nonneg_right hdisc_le (le_of_lt hden_pos)) hcont.2

/-- TM.6 L-stable coarse (`θ_G = 1`) Parareal uniform contraction over `θ_F ∈ [3/5, 1]`:
for all `θ_F ∈ [3/5, 1]`, all even `m ≥ 2`, and all `z > 0`, pairing fine `θ_F` with
L-stable Backward-Euler coarse `θ_G = 1` gives strict uniform contraction:
`|R_{θF}(z)^m - R_1(m z)| ≤ 1/2 < 1` AND `ρ(θ_F, 1, m, z) ≤ 8/15 < 1`. -/
theorem lstable_coarse_parareal_uniform_contraction (θF : ℝ) (m : ℕ) (z : ℝ)
    (h : LStableFineValid θF m z) :
    |thetaAmp θF z ^ m - thetaAmp 1 ((m : ℝ) * z)| ≤ 1 / 2 ∧
    pararealRho θF 1 m z ≤ 8 / 15 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.hMGeTwo
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hz : 0 < z := h.hZPos
  let u : ℝ := (m : ℝ) * z
  have hu : 0 < u := mul_pos hmpos hz
  have h1u : 0 < 1 + u := by linarith
  have hθpos : 0 < θF := by linarith [h.hThetaLo]
  have h1θz : 0 < 1 + θF * z := by nlinarith
  have hR1_eq : thetaAmp 1 u = (1 + u)⁻¹ := thetaAmp_one u
  have hR1_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr h1u
  have hden_eq : 1 - |thetaAmp 1 u| = u / (1 + u) := by
    rw [hR1_eq, abs_of_pos hR1_pos]
    field_simp [ne_of_gt h1u]
    ring
  have hden_pos : 0 < u / (1 + u) := div_pos hu h1u
  have hpow_nonneg : 0 ≤ thetaAmp θF z ^ m := h.hMEven.pow_nonneg (thetaAmp θF z)
  -- Upper side: thetaAmp θF z ^ m - R_1(u) ≤ 4/9 (≤ 1/2) and divided by (1 - R_1(u)) ≤ 8/15
  have hupper :
      thetaAmp θF z ^ m - thetaAmp 1 u ≤ 1 / 2 ∧
      (thetaAmp θF z ^ m - thetaAmp 1 u) / (u / (1 + u)) ≤ 8 / 15 := by
    by_cases hsign : 0 ≤ thetaAmp θF z
    · have hle1 : thetaAmp θF z ≤ (1 + z)⁻¹ := by
        rw [← thetaAmp_one]
        exact thetaAmp_le_backwardEuler (le_of_lt hθpos) h.hThetaHi (le_of_lt hz)
      have hpow_le : thetaAmp θF z ^ m ≤ (1 + u)⁻¹ := by
        have hp := pow_le_pow_left₀ hsign hle1 m
        rw [inv_pow] at hp
        have hb : ((1 + z) ^ m)⁻¹ ≤ (1 + u)⁻¹ :=
          inv_anti₀ h1u (bernoulli_one_add m (le_of_lt hz))
        exact le_trans hp hb
      rw [hR1_eq]
      have hnonpos : thetaAmp θF z ^ m - (1 + u)⁻¹ ≤ 0 := by linarith
      refine ⟨by linarith, ?_⟩
      have : (thetaAmp θF z ^ m - (1 + u)⁻¹) / (u / (1 + u)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hden_pos)
      linarith
    · have hsign' : thetaAmp θF z < 0 := not_le.mp hsign
      have hnum_neg : 1 - (1 - θF) * z < 0 := by
        unfold thetaAmp at hsign'
        have := (div_lt_iff₀ h1θz).mp hsign'
        linarith
      have hz_gt : (5 / 2 : ℝ) < z := by nlinarith [h.hThetaLo]
      have hu_gt : (5 : ℝ) < u := by dsimp only [u]; nlinarith
      let a : ℝ := (1 - θF) / θF
      have ha_le : a ≤ 2 / 3 := by
        dsimp only [a]
        rw [div_le_iff₀ hθpos]
        linarith [h.hThetaLo]
      have hneg_lt : -thetaAmp θF z ≤ a := by
        unfold thetaAmp
        dsimp only [a]
        have hadd : (1 - (1 - θF) * z) / (1 + θF * z) + (1 - θF) / θF =
            1 / (θF * (1 + θF * z)) := by
          field_simp [ne_of_gt hθpos, ne_of_gt h1θz]
          ring
        have hpos : 0 < 1 / (θF * (1 + θF * z)) := by positivity
        linarith
      have hneg_le_23 : -thetaAmp θF z ≤ 2 / 3 := le_trans hneg_lt ha_le
      have hpow_le_49 : thetaAmp θF z ^ m ≤ 4 / 9 := by
        have heq : thetaAmp θF z ^ m = (-thetaAmp θF z) ^ m := by
          rw [h.hMEven.neg_pow]
        rw [heq]
        have hp1 : (-thetaAmp θF z) ^ m ≤ (2 / 3 : ℝ) ^ m :=
          pow_le_pow_left₀ (by linarith) hneg_le_23 m
        have hp2 : (2 / 3 : ℝ) ^ m ≤ (2 / 3 : ℝ) ^ 2 := by
          have hm_eq : m = 2 + (m - 2) := (Nat.add_sub_of_le h.hMGeTwo).symm
          rw [hm_eq, pow_add]
          have hle1 : (2 / 3 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        linarith [show ((2 / 3 : ℝ) ^ 2) = 4 / 9 by norm_num]
      rw [hR1_eq]
      have hdiff_lt : thetaAmp θF z ^ m - (1 + u)⁻¹ ≤ 4 / 9 := by linarith
      refine ⟨by linarith, ?_⟩
      have hden_gt : (5 / 6 : ℝ) < u / (1 + u) := by
        rw [lt_div_iff₀ h1u]; linarith
      rw [div_le_iff₀ hden_pos]
      linarith
  -- Lower side: R_1(u) - thetaAmp θF z ^ m ≤ 1/2 and divided by (1 - R_1(u)) ≤ 1/2 ≤ 8/15
  have hlower :
      thetaAmp 1 u - thetaAmp θF z ^ m ≤ 1 / 2 ∧
      (thetaAmp 1 u - thetaAmp θF z ^ m) / (u / (1 + u)) ≤ 8 / 15 := by
    rw [hR1_eq]
    by_cases hu2 : (2 : ℝ) < u
    · have hR1_lt : (1 + u)⁻¹ < 1 / 3 := by
        rw [← one_div, div_lt_iff₀ h1u]; linarith
      refine ⟨by linarith, ?_⟩
      rw [div_le_iff₀ hden_pos]
      have h1 : (1 + u)⁻¹ ≤ (1 / 2 : ℝ) * (u / (1 + u)) := by
        have hmul : (1 + u) * (1 + u)⁻¹ ≤ (1 + u) * ((1 / 2 : ℝ) * (u / (1 + u))) := by
          have hL : (1 + u) * (1 + u)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt h1u)
          have hR : (1 + u) * ((1 / 2 : ℝ) * (u / (1 + u))) = u / 2 := by
            field_simp [ne_of_gt h1u]
          rw [hL, hR]; linarith
        exact le_of_mul_le_mul_left hmul h1u
      linarith
    · have hu2' : u ≤ 2 := not_lt.mp hu2
      have hz_le1 : z ≤ 1 := by
        have : (2 : ℝ) * z ≤ u := by dsimp only [u]; nlinarith
        linarith
      have htheta_mono : thetaAmp (3 / 5) z ≤ thetaAmp θF z := by
        unfold thetaAmp
        have hd35 : 0 < 1 + (3 / 5 : ℝ) * z := by linarith
        rw [div_le_div_iff₀ hd35 h1θz]
        have hdiff :
            (1 - (1 - θF) * z) * (1 + (3 / 5 : ℝ) * z) -
              (1 - (1 - (3 / 5 : ℝ)) * z) * (1 + θF * z) =
              (θF - 3 / 5) * z ^ 2 := by ring
        have hnn : 0 ≤ (θF - 3 / 5) * z ^ 2 :=
          mul_nonneg (by linarith [h.hThetaLo]) (sq_nonneg z)
        linarith
      have hexp_le_F : Real.exp (-(6 / 5 : ℝ) * z) ≤ thetaAmp θF z :=
        le_trans (theta35_ge_exp_neg_six_fifths hz hz_le1) htheta_mono
      have hexp_u_le : Real.exp (-(6 / 5 : ℝ) * u) ≤ thetaAmp θF z ^ m := by
        have hp := pow_le_pow_left₀ (le_of_lt (Real.exp_pos (-(6 / 5 : ℝ) * z))) hexp_le_F m
        have heq : (Real.exp (-(6 / 5 : ℝ) * z)) ^ m = Real.exp (-(6 / 5 : ℝ) * u) := by
          rw [← Real.exp_nat_mul]; dsimp only [u]; congr 1; ring
        linarith
      have h65 := exp_neg_six_fifths_bound hu hu2'
      have hdiff_le : (1 + u)⁻¹ - thetaAmp θF z ^ m ≤
          (1 + u)⁻¹ - Real.exp (-(6 / 5 : ℝ) * u) := by linarith
      refine ⟨le_trans hdiff_le h65.1, ?_⟩
      exact le_trans (div_le_div_of_nonneg_right hdiff_le (le_of_lt hden_pos)) h65.2
  -- Combine upper and lower bounds
  have habs_le : |thetaAmp θF z ^ m - thetaAmp 1 u| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [hlower.1], hupper.1⟩
  refine ⟨habs_le, ?_⟩
  unfold pararealRho
  change |thetaAmp θF z ^ m - thetaAmp 1 u| / (1 - |thetaAmp 1 u|) ≤ 8 / 15
  rw [hden_eq, div_le_iff₀ hden_pos]
  rw [abs_le]
  have hup := (div_le_iff₀ hden_pos).mp hupper.2
  have hlo := (div_le_iff₀ hden_pos).mp hlower.2
  exact ⟨by linarith, by linarith⟩

/-! ### Part 3: Dyadic Courant Slab Alignment (`TM.6c`–`TM.6d`) -/

private lemma dyadic_aligned {K : ℕ} {nSeq eSeq : ℕ → ℕ}
    (h : DyadicSlabSchedule K nSeq eSeq) :
    ∀ k : ℕ, 2 ^ eSeq k ∣ nSeq k := by
  intro k
  induction k with
  | zero =>
    rw [h.hStart]
    exact dvd_zero _
  | succ r ih =>
    have hstep_dvd : 2 ^ eSeq r ∣ nSeq (r + 1) := by
      rw [h.hStep r]
      exact dvd_add ih (dvd_refl _)
    rcases h.hAdapt r with hle | ⟨heq, hdvd⟩
    · exact dvd_trans (Nat.pow_dvd_pow 2 hle) hstep_dvd
    · rw [heq]; exact hdvd

private lemma dyadic_no_overshoot {K : ℕ} {nSeq eSeq : ℕ → ℕ}
    (h : DyadicSlabSchedule K nSeq eSeq) (k M : ℕ)
    (hM : 2 ^ K ∣ M) (hlt : nSeq k < M) :
    nSeq (k + 1) ≤ M := by
  have he_dvd_K : 2 ^ eSeq k ∣ 2 ^ K := Nat.pow_dvd_pow 2 (h.hExpBound k)
  have he_dvd_M : 2 ^ eSeq k ∣ M := dvd_trans he_dvd_K hM
  have he_dvd_n : 2 ^ eSeq k ∣ nSeq k := dyadic_aligned h k
  rcases he_dvd_n with ⟨q, hq⟩
  rcases he_dvd_M with ⟨r, hr⟩
  have hpow_pos : 0 < 2 ^ eSeq k := by positivity
  have hqr : q < r := by
    rw [hq, hr] at hlt
    exact (Nat.mul_lt_mul_left hpow_pos).mp hlt
  have hq1 : q + 1 ≤ r := Nat.succ_le_of_lt hqr
  rw [h.hStep k, hq, hr]
  calc
    2 ^ eSeq k * q + 2 ^ eSeq k = 2 ^ eSeq k * (q + 1) := by ring
    _ ≤ 2 ^ eSeq k * r := Nat.mul_le_mul_left _ hq1

private lemma dyadic_hits_multiple_aux {K : ℕ} {nSeq eSeq : ℕ → ℕ}
    (h : DyadicSlabSchedule K nSeq eSeq) (M : ℕ) (hM : 2 ^ K ∣ M) :
    ∀ d k : ℕ, nSeq k ≤ M → M - nSeq k = d → ∃ j : ℕ, nSeq j = M := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hle hd
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact ⟨k, heq⟩
    · have hle1 : nSeq (k + 1) ≤ M := dyadic_no_overshoot h k M hM hlt
      have hinc : nSeq k < nSeq (k + 1) := by
        rw [h.hStep k]
        exact Nat.lt_add_of_pos_right (by positivity)
      have hd_lt : M - nSeq (k + 1) < d := by omega
      exact ih (M - nSeq (k + 1)) hd_lt (k + 1) hle1 rfl

/-- TM.6c Dyadic Courant slab alignment: under `DyadicSlabSchedule K nSeq eSeq`,
every step stays aligned (`2^{e_k} ∣ n_k`), and every coarse slab boundary `m * 2^K * Δt_min`
is hit at an exact step `k` with zero overshoot. -/
theorem dyadic_courant_slab_alignment (K : ℕ) (nSeq eSeq : ℕ → ℕ)
    (h : DyadicSlabSchedule K nSeq eSeq) :
    (∀ k : ℕ, 2 ^ eSeq k ∣ nSeq k) ∧
    (∀ m : ℕ, ∃ k : ℕ, nSeq k = m * 2 ^ K) ∧
    (∀ (m : ℕ) (dtMin : ℝ), ∃ k : ℕ, (nSeq k : ℝ) * dtMin = (m : ℝ) * (2 : ℝ) ^ K * dtMin) := by
  have hAlign := dyadic_aligned h
  have hHit : ∀ m : ℕ, ∃ k : ℕ, nSeq k = m * 2 ^ K := by
    intro m
    have hM : 2 ^ K ∣ m * 2 ^ K := dvd_mul_left (2 ^ K) m
    exact dyadic_hits_multiple_aux h (m * 2 ^ K) hM (m * 2 ^ K) 0 (by rw [h.hStart]; omega)
      (by rw [h.hStart]; simp)
  refine ⟨hAlign, hHit, ?_⟩
  intro m dtMin
  rcases hHit m with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk]
  push_cast
  ring

/-- TM.6d Counterexample showing unaligned step doubling overshoots the slab boundary:
doubling at tick `1` (not a multiple of `2`) for `K = 1` jumps `0 → 1 → 3 → ...`, never
hitting the coarse slab boundary `m * 2^1 = 2`. -/
theorem unaligned_doubling_overshoots_slab :
    ∃ (nSeq eSeq : ℕ → ℕ),
      nSeq 0 = 0 ∧
      (∀ k, eSeq k ≤ 1) ∧
      (∀ k, nSeq (k + 1) = nSeq k + 2 ^ eSeq k) ∧
      (∀ k, nSeq k ≠ 1 * 2 ^ 1) := by
  let eSeq : ℕ → ℕ := fun k => if k = 0 then 0 else 1
  let nSeq : ℕ → ℕ := fun k => if k = 0 then 0 else 2 * k - 1
  refine ⟨nSeq, eSeq, rfl, ?_, ?_, ?_⟩
  · intro k; dsimp only [eSeq]; split_ifs <;> omega
  · intro k
    cases k with
    | zero => dsimp only [nSeq, eSeq]; norm_num
    | succ r => dsimp only [nSeq, eSeq]; simp; omega
  · intro k
    cases k with
    | zero => dsimp only [nSeq]; norm_num
    | succ r => dsimp only [nSeq]; simp; omega

end FloodLeanAlgebraicTnnmgMultirate.LStableParareal
