module

public import FloodLeanTiltedWeir.Spec.Models

/-!
Proof plan — Strip and crest
Use the sign of the affine slope, then expand the thrust difference.
Compare squares of nonnegative discharges and factor the capacity deficit.
Lemmas: capacity_bound, head_ratio and the two headline identities (proved).
first_unjustified_step: Extrapolation to clipped strips or a different sonic branch.
Paired controls in falsify/controls.py include a zero endpoint and a small celerity.
-/

@[expose] public section
noncomputable section
namespace FloodLeanTiltedWeir

theorem tilted_surface_gauss_balance (L z b c g : ℝ) (h : Wet L z b c g) :
    let l := depth z b c g (-L / 2)
    let r := depth z b c g (L / 2)
    let V := volume L l r
    (∀ x : ℝ, -L / 2 ≤ x → x ≤ L / 2 → 0 ≤ depth z b c g x) ∧
    0 ≤ V ∧ V = L * (c - z) ∧
    thrust r - thrust l - V * g = V * b ∧
    (g = -b → l = c - z ∧ r = c - z ∧ thrust r - thrust l = 0) ∧
    (g = 0 → l + bed z b (-L / 2) = r + bed z b (L / 2) ∧
      V * b - (thrust r - thrust l) = 0) := by
  obtain ⟨hL, hl, hr⟩ := h
  dsimp only
  refine ⟨?_, div_nonneg (mul_nonneg hL.le (add_nonneg hl hr)) (by norm_num),
    ?_, ?_, ?_, ?_⟩
  · intro x xl xr
    unfold depth bed at hl hr ⊢
    rcases le_total 0 (g + b) with pos | neg
    · nlinarith only [hl, mul_nonneg pos (sub_nonneg.mpr xl)]
    · nlinarith only [hr, mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr xr)]
  · unfold volume depth bed
    ring
  · unfold volume thrust depth bed
    ring
  · intro hg
    subst g
    unfold thrust depth bed
    constructor
    · ring
    constructor <;> ring
  · intro hg
    subst g
    unfold volume thrust depth bed
    constructor <;> ring

private theorem capacity_bound (f : ℝ) (hf : 0 ≤ f) :
    capacity f ≤ Real.sqrt ((2 / 3) ^ 3) ∧
    (capacity f = Real.sqrt ((2 / 3) ^ 3) ↔ f = 1) := by
  have hd : 0 < (1 + f ^ 2 / 2) ^ 3 := by positivity
  have hc : 0 ≤ capacity f := by unfold capacity; positivity
  have ident : (2 / 3 : ℝ) ^ 3 * (1 + f ^ 2 / 2) ^ 3 - f ^ 2 =
      (f ^ 2 - 1) ^ 2 * (f ^ 2 + 8) / 27 := by ring
  rw [← sq_le_sq₀ hc (Real.sqrt_nonneg _), ← sq_eq_sq₀ hc (Real.sqrt_nonneg _)]
  unfold capacity
  rw [div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by norm_num), div_le_iff₀ hd,
    div_eq_iff hd.ne']
  constructor
  · rw [← sub_nonneg, ident]
    positivity
  · constructor
    · intro he
      have eq : (f ^ 2 - 1) ^ 2 * (f ^ 2 + 8) = 0 := by linarith
      have h1 := (mul_eq_zero.mp eq).resolve_right (by positivity)
      have h2 : f ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h1
      nlinarith
    · rintro rfl
      norm_num

private theorem head_ratio (a u c g : ℝ) (ha : 0 < a) (hu : 0 ≤ u) (hc : 0 < c)
    (hg : 0 < g) (link : c ^ 2 = g * a) :
    a * u / (Real.sqrt g * Real.sqrt ((a + u ^ 2 / (2 * g)) ^ 3)) = capacity (u / c) := by
  have head : a + u ^ 2 / (2 * g) = a * (1 + (u / c) ^ 2 / 2) := by
    rw [div_pow, link]
    field_simp
  rw [head]
  unfold capacity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow (Real.sqrt g), Real.sq_sqrt hg.le, Real.sq_sqrt (by positivity),
    div_pow (u / c), Real.sq_sqrt (by positivity), mul_pow a (1 + (u / c) ^ 2 / 2),
    div_pow u, link]
  field_simp

theorem broad_crest_weir_optimum_vs_fwave (a u c : ℝ) (h : Crest a u c) :
    let peak := Real.sqrt ((2 / 3) ^ 3)
    (∀ f : ℝ, 0 ≤ f → capacity f ≤ peak ∧ (capacity f = peak ↔ f = 1)) ∧
    (∀ g : ℝ, 0 < g → c ^ 2 = g * a →
      a * u / (Real.sqrt g * Real.sqrt ((a + u ^ 2 / (2 * g)) ^ 3)) = capacity (u / c)) ∧
    hll a u c - fwave a u c = a * c / 2 ∧
    capacity (1 / 4) = Real.sqrt ((32 / 33) ^ 3) / 4 ∧ capacity (1 / 4) < peak ∧
    (fwave a u c = a * u ↔ u / c = 1 / 4) ∧
    (hll a u c = a * u ↔ u / c = 1) := by
  obtain ⟨ha, hc, hu, _⟩ := h
  have den : u + 2 * c - (u - c) ≠ 0 := by linarith
  have fw : fwave a u c = a * (u + c / 2) / 3 := by
    unfold fwave
    dsimp only
    field_simp
    ring
  have hf : hll a u c = a * (u + 2 * c) / 3 := by
    unfold hll
    dsimp only
    field_simp
    ring
  dsimp only
  refine ⟨capacity_bound, fun g hg link => head_ratio a u c g ha hu hc hg link, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fw, hf]
    ring
  · unfold capacity
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, div_pow (Real.sqrt _), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · obtain ⟨hle, heq⟩ := capacity_bound (1 / 4) (by norm_num)
    exact lt_of_le_of_ne hle (fun he => absurd (heq.mp he) (by norm_num))
  · rw [fw, div_eq_iff hc.ne', div_eq_iff (by norm_num : (3 : ℝ) ≠ 0)]
    constructor
    · intro eq
      apply mul_left_cancel₀ ha.ne'
      linarith
    · intro eq
      rw [eq]
      ring
  · rw [hf, div_eq_iff hc.ne', div_eq_iff (by norm_num : (3 : ℝ) ≠ 0)]
    constructor
    · intro eq
      apply mul_left_cancel₀ ha.ne'
      linarith
    · intro eq
      rw [eq]
      ring

end FloodLeanTiltedWeir
