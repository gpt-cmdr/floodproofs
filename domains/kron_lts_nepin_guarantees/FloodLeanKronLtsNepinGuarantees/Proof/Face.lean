module

public import FloodLeanKronLtsNepinGuarantees.Spec.Face
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Strategy: Compare ordered residual secants. The damped map preserves the band.
Take the supremum of the points below their images and bound the error geometrically.
Evaluate consecutive Picard iterates separately to rule out convergence.
Lemmas: secant, bandFixed, contractionLimit, cycleAlternates and T4 (proved).
first_unjustified_step: a conductance law or majorant taken from a higher dimensional solver.
Boundary cases in `falsify/controls.py` check exact model inputs only.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

open Face

private theorem secant {p : Law} {M : ℝ} (h : FaceData p M)
    (hd : 0 < diagonal p M) {x y : ℝ} (hx : band p x) (hy : band p y) (hxy : x ≤ y) :
    0 ≤ damp p M y - damp p M x ∧
    damp p M y - damp p M x ≤ rho p M * (y - x) := by
  obtain ⟨hlo, _, _, _, ha, hs, _, _, hm⟩ := h
  obtain ⟨a, b⟩ := ha x hx
  obtain ⟨c, e⟩ := hs x y hx hy hxy
  have hy0 := hlo.trans hy.1
  have hgap := sub_nonneg.mpr hxy
  have lower : p.s * (y - x) ≤ residual p y - residual p x := by
    unfold residual
    linarith only [mul_nonneg a hgap, mul_nonneg hy0 (sub_nonneg.mpr c)]
  have upper : residual p y - residual p x ≤ diagonal p M * (y - x) := by
    unfold residual diagonal
    linarith only [mul_le_mul_of_nonneg_right b hgap,
      mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr c),
      mul_le_mul_of_nonneg_left e (hy0.trans hy.2), mul_le_mul_of_nonneg_right hm hgap]
  unfold damp rho
  constructor
  · field_simp
    linarith only [upper]
  · field_simp
    linarith only [lower]

private theorem bandFixed {p : Law} {f : ℝ → ℝ}
    (hband : ∀ x, band p x → band p (f x))
    (hmono : ∀ x y, band p x → band p y → x ≤ y → f x ≤ f y)
    (hlo : band p p.lo) : ∃ u, band p u ∧ f u = u := by
  let S := {x | band p x ∧ x ≤ f x}
  have first : p.lo ∈ S := ⟨hlo, (hband _ hlo).1⟩
  have bound : ∀ x ∈ S, x ≤ p.hi := fun _ hx => hx.1.2
  have hb : BddAbove S := ⟨p.hi, bound⟩
  have hn : S.Nonempty := ⟨p.lo, first⟩
  have hu : band p (sSup S) := ⟨le_csSup hb first, csSup_le hn bound⟩
  have hle : sSup S ≤ f (sSup S) := by
    apply csSup_le hn
    exact fun x hx => hx.2.trans (hmono x _ hx.1 hu (le_csSup hb hx))
  have hf := hband _ hu
  have hfmem : f (sSup S) ∈ S := ⟨hf, hmono _ _ hu hf hle⟩
  exact ⟨_, hu, le_antisymm (le_csSup hb hfmem) hle⟩

private theorem contractionLimit {z : ℕ → ℝ} {u r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (step : ∀ n, |z (n + 1) - u| ≤ r * |z n - u|) : Converges z u := by
  have bound (n : ℕ) : |z n - u| ≤ r ^ n * (|z 0 - u| + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_left ih hr)
  intro ε he
  have hd : 0 < |z 0 - u| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos he hd) hr1
  refine ⟨N, fun n hn => lt_of_le_of_lt (bound n) ?_⟩
  exact (lt_div_iff₀ hd).mp (lt_of_le_of_lt (pow_le_pow_of_le_one hr hr1.le hn) hN)

private theorem cycleAlternates (h₁ : picard 1 = 2) (h₂ : picard 2 = 1) (n : ℕ) :
    (iterate picard 1 n = 1 ∧ iterate picard 1 (n+1) = 2) ∨
    (iterate picard 1 n = 2 ∧ iterate picard 1 (n+1) = 1) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, h₁⟩
  | succ n ih =>
    rcases ih with h | h
    · exact Or.inr ⟨h.2, by rw [iterate, h.2, h₂]⟩
    · exact Or.inl ⟨h.2, by rw [iterate, h.2, h₁]⟩

set_option maxHeartbeats 1500000 in
theorem nonconvex_face_area_picard_cycle_vs_majorant_contraction :
    ((Face.area 1 + Face.area 2) / 2 < Face.area ((1 + 2) / 2) ∧
      (∀ x, Face.InBand x → 0 ≤ Face.area x ∧ 0 < 1 + Face.area x ∧
        Face.InBand (Face.picard x)) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 5 / 3 → Face.area x = 3 / 2 * (x - 1) ∧ 1 < x * (3 / 2)) ∧
      Face.picard 1 = 2 ∧ Face.picard 2 = 1 ∧
      (∀ n, Face.iterate Face.picard 1 (n + 2) = Face.iterate Face.picard 1 n) ∧
      ¬ ∃ y, Face.Converges (Face.iterate Face.picard 1) y) ∧
    (Face.residual Face.capped (4 / 3) = 0 ∧ ∀ M, 3 ≤ M → Face.FaceData Face.capped M) ∧
    (∀ (p : Face.Law) (M : ℝ), Face.FaceData p M →
      let f := Face.damp p M
      let r := Face.rho p M
      0 < Face.diagonal p M ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ x y, Face.band p x → Face.band p y →
        |f x - f y| ≤ r * |x - y| ∧ (x ≤ y → f x ≤ f y)) ∧
      ∃ u, Face.band p u ∧ Face.residual p u = 0 ∧ f u = u ∧
        ∀ x, Face.band p x →
          let z := Face.iterate f x
          Face.band p (f x) ∧ (f x = x ↔ x = u) ∧ (Face.residual p x = 0 ↔ x = u) ∧
          Face.Converges z u ∧ ∀ n, Face.band p (z n) ∧
            |z (n + 1) - u| ≤ r * |z n - u| ∧
            (x ≤ u → z n ≤ z (n + 1) ∧ z (n + 1) ≤ u) ∧
            (u ≤ x → u ≤ z (n + 1) ∧ z (n + 1) ≤ z n)) := by
  have h₁ : picard 1 = 2 := by norm_num [picard, area]
  have h₂ : picard 2 = 1 := by norm_num [picard, area]
  refine ⟨⟨?_, ?_, ?_, h₁, h₂, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · norm_num [area]
  · intro x hx
    have hx0 : 0 ≤ area x := le_min (by norm_num) (by linarith [hx.1])
    have hx1 : area x ≤ 1 := min_le_left _ _
    have pos : 0 < 1 + area x := by linarith
    exact ⟨hx0, pos, (le_div_iff₀ pos).mpr (by linarith), (div_le_iff₀ pos).mpr (by linarith)⟩
  · intro x h hx
    exact ⟨min_eq_right (by linarith), by linarith⟩
  · intro n
    rw [iterate]
    rcases cycleAlternates h₁ h₂ n with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b, h₂, a]
    · rw [b, h₁, a]
  · rintro ⟨y, hy⟩
    obtain ⟨n, hn⟩ := hy (1 / 3) (by norm_num)
    have a := abs_lt.mp (hn n le_rfl)
    have b := abs_lt.mp (hn (n+1) (Nat.le_succ _))
    rcases cycleAlternates h₁ h₂ n with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [c] at a <;> rw [e] at b <;>
      linarith
  · norm_num [residual, capped, area]
  · intro M hm
    refine ⟨by norm_num [capped], by norm_num [capped], by norm_num [capped],
      by norm_num [capped], ?_, ?_, by norm_num [residual, capped, area],
      by norm_num [residual, capped, area], ?_⟩
    · intro x hx
      change 1 ≤ x ∧ x ≤ 2 at hx
      change 0 ≤ min 1 (3 / 2 * (x - 1)) ∧ min 1 (3 / 2 * (x - 1)) ≤ 1
      exact ⟨le_min (by norm_num) (by linarith [hx.1]), min_le_left _ _⟩
    · intro x y _ _ hxy
      simp only [capped, area, min_def]
      split_ifs <;> constructor <;> linarith
    · change 2 * (3 / 2) ≤ M
      linarith
  · intro p M h
    have sc := secant h
    obtain ⟨hlo, hb, hs, hl, ha, _, el, er, hm⟩ := h
    have left : band p p.lo := ⟨le_rfl, hb.le⟩
    have right : band p p.hi := ⟨hb.le, le_rfl⟩
    have hc := (ha _ left).1.trans (ha _ left).2
    have hm0 := (mul_nonneg (hlo.trans hb.le) hl).trans hm
    have hd₀ : p.s ≤ diagonal p M := by unfold diagonal; linarith
    have hd := hs.trans_le hd₀
    have hr : 0 ≤ rho p M := sub_nonneg.mpr ((div_le_one hd).mpr hd₀)
    have hr1 : rho p M < 1 := sub_lt_self _ (div_pos hs hd)
    let f := damp p M
    have mono : ∀ x y, band p x → band p y → x ≤ y → f x ≤ f y :=
      fun _ _ hx hy hxy => sub_nonneg.mp (sc hd hx hy hxy).1
    have keep : ∀ x, band p x → band p (f x) := by
      intro x hx
      have ll : p.lo ≤ f p.lo := by
        change p.lo ≤ p.lo - residual p p.lo / diagonal p M
        linarith only [div_nonpos_of_nonpos_of_nonneg el hd.le]
      have rr : f p.hi ≤ p.hi := sub_le_self _ (div_nonneg er hd.le)
      exact ⟨ll.trans (mono _ _ left hx hx.1), (mono _ _ hx right hx.2).trans rr⟩
    have lip : ∀ x y, band p x → band p y → |f x - f y| ≤ rho p M * |x - y| := by
      intro x y hx hy
      rcases le_total x y with hxy | hyx
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
          abs_of_nonneg (sub_nonneg.mpr (mono _ _ hx hy hxy))]
        exact (sc hd hx hy hxy).2
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
          abs_of_nonneg (sub_nonneg.mpr (mono _ _ hy hx hyx))]
        exact (sc hd hy hx hyx).2
    obtain ⟨u, hu, fixed⟩ := bandFixed keep mono left
    have root (x : ℝ) : f x = x ↔ residual p x = 0 := by
      change x - residual p x / diagonal p M = x ↔ _
      rw [sub_eq_self, div_eq_zero_iff]
      simp [hd.ne']
    refine ⟨hd, hr, hr1, fun x y hx hy => ⟨lip x y hx hy, mono x y hx hy⟩,
      u, hu, (root u).mp fixed, fixed, ?_⟩
    intro x hx
    have unique : f x = x ↔ x = u := by
      constructor
      · intro eq
        have bound := lip x u hx hu
        rw [eq, fixed] at bound
        by_contra ne
        exact (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr ne)) hr1).not_ge bound
      · rintro rfl
        exact fixed
    let z := Face.iterate f x
    have closed (n : ℕ) : band p (z n) := by
      induction n with
      | zero => exact hx
      | succ n ih => exact keep _ ih
    have step (n : ℕ) : |z (n+1) - u| ≤ rho p M * |z n - u| := by
      have b := lip (z n) u (closed n) hu
      rw [fixed] at b
      exact b
    refine ⟨keep _ hx, unique, (root x).symm.trans unique,
      contractionLimit hr hr1 step, ?_⟩
    intro n
    have toward := step n
    have bound := mul_le_of_le_one_left (abs_nonneg (z n - u)) hr1.le
    have close := toward.trans bound
    refine ⟨closed n, step n, ?_, ?_⟩
    · intro hxu
      have below (k : ℕ) : z k ≤ u := by
        induction k with
        | zero => exact hxu
        | succ k ih => exact (mono _ _ (closed k) hu ih).trans fixed.le
      rw [abs_of_nonpos (sub_nonpos.mpr (below (n+1))),
        abs_of_nonpos (sub_nonpos.mpr (below n))] at close
      exact ⟨by linarith only [close], below _⟩
    · intro hux
      have above (k : ℕ) : u ≤ z k := by
        induction k with
        | zero => exact hux
        | succ k ih => exact fixed.ge.trans (mono _ _ hu (closed k) ih)
      rw [abs_of_nonneg (sub_nonneg.mpr (above (n+1))),
        abs_of_nonneg (sub_nonneg.mpr (above n))] at close
      exact ⟨above _, by linarith only [close]⟩

end FloodLeanKronLtsNepinGuarantees
