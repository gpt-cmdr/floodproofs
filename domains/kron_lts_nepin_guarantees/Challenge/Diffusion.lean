module

public import FloodLeanKronLtsNepinGuarantees.Spec.Diffusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Strategy: Sum the fixed transfer by induction. Parameterize both updates by
transferred volume and solve the scalar equation for the implicit transfer.
Lemmas: fixedBook, characterize, implicitBounds (proved).
first_unjustified_step: applying a held rate to a solver that may refresh it.
Boundary cases in `falsify/controls.py` check exact model inputs only.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

open Diffusion

private theorem fixedBook (d : Diffusion) (l r : ℝ) (n : ℕ) :
    d.book l r n = ((n : ℝ) * d.dt * d.w * (l - r),
      r + (n : ℝ) * d.dt * d.w * (l - r) / d.sR) := by
  induction n with
  | zero => simp [book]
  | succ n ih =>
    rw [book, ih]
    simp only [Nat.cast_succ, Prod.mk.injEq]
    constructor <;> ring

private def shifted (d : Diffusion) (l r v : ℝ) : ℝ × ℝ :=
  (l - v / d.sL, r + v / d.sR)

private def drag (d : Diffusion) : ℝ :=
  1 + d.duration * d.w / d.sL + d.duration * d.w / d.sR

private def moved (d : Diffusion) (l r : ℝ) : ℝ := d.duration * d.w * (l - r) / drag d

private theorem characterize (d : Diffusion) (l r : ℝ)
    (hl : 0 < d.sL) (hr : 0 < d.sR) (hd : 0 < drag d) (z : ℝ × ℝ) :
    d.implicitPair l r z ↔ z = shifted d l r (moved d l r) := by
  let k := d.duration * d.w
  have ident (v : ℝ) :
      v = k * ((l - v / d.sL) - (r + v / d.sR)) ↔ v = moved d l r := by
    unfold moved
    rw [eq_div_iff hd.ne']
    change _ ↔ v * (1 + k / d.sL + k / d.sR) = k * (l - r)
    simp only [div_eq_mul_inv]
    constructor <;> intro e <;> linarith
  constructor
  · intro h
    let v := k * (z.1 - z.2)
    have e₁ : z.1 = l - v / d.sL := by
      have hv : l - z.1 = v / d.sL := by
        rw [eq_div_iff hl.ne']
        dsimp [v, k]
        linarith [h.1]
      linarith
    have e₂ : z.2 = r + v / d.sR := by
      rw [add_comm, ← sub_eq_iff_eq_add, eq_div_iff hr.ne']
      dsimp [v, k]
      linarith [h.2]
    have e : v = moved d l r := (ident v).mp (by rw [← e₁, ← e₂])
    rw [← e]
    exact Prod.ext e₁ e₂
  · rintro rfl
    let v := moved d l r
    have e := (ident v).mpr rfl
    change d.sL * (l - v / d.sL - l) + k * (l - v / d.sL - (r + v / d.sR)) = 0 ∧
      d.sR * (r + v / d.sR - r) + k * (r + v / d.sR - (l - v / d.sL)) = 0
    constructor
    · rw [← e]
      field_simp
      ring
    · rw [← neg_sub (l - v / d.sL), mul_neg, ← e]
      field_simp
      ring

private theorem implicitBounds (d : Diffusion) (l r : ℝ) (hl : 0 < d.sL)
    (hr : 0 < d.sR) (h : r < l) (hk : 0 < d.duration * d.w) (hd : 0 < drag d)
    (z : ℝ × ℝ) (hz : d.implicitPair l r z) :
    r < z.2 ∧ z.2 < z.1 ∧ z.1 < l ∧ d.sL * z.1 + d.sR * z.2 = d.sL * l + d.sR * r := by
  have hm : 0 < moved d l r := div_pos (mul_pos hk (sub_pos.mpr h)) hd
  have e := (characterize d l r hl hr hd z).mp hz
  have h₁ : z.1 < l := by rw [e]; exact sub_lt_self _ (div_pos hm hl)
  have h₂ : r < z.2 := by rw [e]; exact lt_add_of_pos_right _ (div_pos hm hr)
  refine ⟨h₂, ?_, h₁, ?_⟩
  · by_contra! hn
    have a := mul_nonneg hk.le (sub_nonneg.mpr hn)
    have b := mul_pos hl (sub_pos.mpr h₁)
    linarith [hz.1]
  · linarith [hz.1, hz.2]

theorem diffusive_multirate_monotonicity_barrier :
    (∀ (d : Diffusion) (l r : ℝ), d.DiffData l r →
      let y := d.frozen l r
      d.dt * d.w / d.sR ≤ 1 ∧ 1 < d.duration * d.w / d.sL ∧
      y = (l - d.duration * d.w * (l - r) / d.sL, r + d.duration * d.w * (l - r) / d.sR) ∧
      y.1 < r ∧ r < y.2 ∧ y.1 < y.2 ∧
      d.sL * y.1 + d.sR * y.2 = d.sL * l + d.sR * r ∧
      (∃! z, d.implicitPair l r z) ∧
      (∀ z, d.implicitPair l r z → r < z.2 ∧ z.2 < z.1 ∧ z.1 < l ∧
        d.sL * z.1 + d.sR * z.2 = d.sL * l + d.sR * r)) ∧
    (let d := Diffusion.exampleEdge
     d.DiffData 1 0 ∧ d.duration * d.w / d.sL = 2 ∧ d.dt * d.w / d.sR = 1 / 4 ∧
     d.frozen 1 0 = (-1, 1) ∧ d.implicitPair 1 0 (1 / 2, 1 / 4)) := by
  constructor
  · intro d l r h
    obtain ⟨hl, hr, _, _, _, hrl, hbig, hsmall⟩ := h
    have hk := hl.trans hbig
    have hd : 0 < drag d := by
      unfold drag
      exact add_pos (add_pos one_pos (div_pos hk hl)) (div_pos hk hr)
    have gap := sub_pos.mpr hrl
    have el : l - d.duration * d.w * (l - r) / d.sL < r := by
      rw [sub_lt_comm, lt_div_iff₀ hl]
      nlinarith [mul_lt_mul_of_pos_right hbig gap]
    have er := lt_add_of_pos_right r (div_pos (mul_pos hk gap) hr)
    have ef : d.frozen l r = (l - d.duration * d.w * (l - r) / d.sL,
        r + d.duration * d.w * (l - r) / d.sR) := by
      rw [frozen, fixedBook]
      rfl
    dsimp only
    rw [ef]
    refine ⟨(div_le_one hr).mpr hsmall, (one_lt_div hl).mpr hbig, rfl, el, er, el.trans er,
      ?_, ?_, implicitBounds d l r hl hr hrl hk hd⟩
    · dsimp only
      field_simp
      ring
    · exact ⟨_, (characterize d l r hl hr hd _).mpr rfl,
        fun z hz => (characterize d l r hl hr hd z).mp hz⟩
  · norm_num [exampleEdge, DiffData, duration, frozen, settle, book, implicitPair]

end FloodLeanKronLtsNepinGuarantees
