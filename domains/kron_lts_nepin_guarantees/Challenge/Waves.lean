module

public import FloodLeanKronLtsNepinGuarantees.Spec.Waves
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Staggered wave energy on a finite graph

Strategy: Exchange the incidence sums and telescope both quadratic increments.
Bound either sign of the cross term by two squares per edge and the local CFL charges.
At the threshold evaluate a null state. Above it iterate an expanding eigenvector.
Lemmas (proved): adjointSum → invariant, chargeSum and edgeBound → crossBound → sandwich,
physicalNonneg, expandingStep → expandingOrbit → T3.
first_unjustified_step: agreement with an implementation's incidence, staggering and active weights.
An L2 probe would compare amplitudes below, at and above the threshold from the first step.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

namespace Wave

section Graph

variable {C F : Type} [Fintype C] [Fintype F] [DecidableEq C]

private theorem adjointSum (a : Wave C F) (q : F → ℝ) (x : C → ℝ) :
    (∑ i, a.adj q i * x i) = ∑ f, q f * a.grad x f := by
  simp only [adj, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, grad, mul_sub]

private theorem invariant (a : Wave C F) (ha : a.WaveData) (z : State C F) :
    a.energy (a.next z) = a.energy z := by
  have hs : (∑ i, a.s i * (a.next z).1 i ^ 2) - (∑ i, a.s i * z.1 i ^ 2) =
      -a.dt * ((∑ f, z.2 f * a.grad (a.next z).1 f) + ∑ f, z.2 f * a.grad z.1 f) := by
    rw [← adjointSum a z.2 (a.next z).1, ← adjointSum a z.2 z.1,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := ha.2.1 i
    dsimp only [Wave.next, stage]
    field_simp
    ring
  have hg : (∑ f, (a.next z).2 f ^ 2 / a.g f) - (∑ f, z.2 f ^ 2 / a.g f) =
      a.dt * ((∑ f, (a.next z).2 f * a.grad (a.next z).1 f) +
        ∑ f, z.2 f * a.grad (a.next z).1 f) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    have hf := (ha.2.2 f).1
    dsimp only [Wave.next]
    field_simp
    ring
  unfold energy physical
  linarith only [hs, hg]

private theorem chargeSum (a : Wave C F) (x : C → ℝ) :
    (∑ i, a.charge i * x i ^ 2) =
      ∑ f, (a.g f * x (a.left f) ^ 2 + a.g f * x (a.right f) ^ 2) := by
  simp only [charge, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

private theorem edgeBound (r t q u v g : ℝ) (hg : 0 < g) :
    r * (t * (q * (u - v))) ≤ r ^ 2 * (q ^ 2 / g) +
      t ^ 2 / 2 * (g * u ^ 2 + g * v ^ 2) := by
  field_simp
  nlinarith only [sq_nonneg (r * q - t * g * u), sq_nonneg (r * q + t * g * v)]

/-- The two signs of the time parameter give the two sides of the energy bound. -/
private theorem crossBound (a : Wave C F) (ha : a.WaveData) (z : State C F)
    {r : ℝ} (hr : a.CFL r) (t : ℝ) (ht : t ^ 2 = a.dt ^ 2) :
    t * (∑ f, z.2 f * a.grad z.1 f) ≤ 2 * r * a.physical z := by
  have rows : a.dt ^ 2 / 2 * (∑ i, a.charge i * z.1 i ^ 2) ≤
      r ^ 2 * (∑ i, a.s i * z.1 i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (hr.2.2 i) (sq_nonneg (z.1 i))]
  apply le_of_mul_le_mul_left _ hr.1
  calc
    _ ≤ r ^ 2 * (∑ f, z.2 f ^ 2 / a.g f) +
        t ^ 2 / 2 * (∑ f, (a.g f * z.1 (a.left f) ^ 2 + a.g f * z.1 (a.right f) ^ 2)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro f _
      exact edgeBound r t (z.2 f) (z.1 (a.left f)) (z.1 (a.right f)) (a.g f) (ha.2.2 f).1
    _ ≤ _ := by
      rw [ht, ← chargeSum a z.1]
      unfold physical
      linarith only [rows]

private theorem sandwich (a : Wave C F) (ha : a.WaveData) (z : State C F)
    {r : ℝ} (hr : a.CFL r) :
    (1 - r) * a.physical z ≤ a.energy z ∧ a.energy z ≤ (1 + r) * a.physical z := by
  unfold energy
  constructor
  · linarith only [crossBound a ha z hr a.dt rfl]
  · linarith only [crossBound a ha z hr (-a.dt) (neg_sq _)]

omit [DecidableEq C] in
private theorem physicalNonneg (a : Wave C F) (ha : a.WaveData) (z : State C F) :
    0 ≤ a.physical z := by
  apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
  exact add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (ha.2.1 i).le (sq_nonneg _))
    (Finset.sum_nonneg fun f _ => div_nonneg (sq_nonneg _) (ha.2.2 f).1.le)

end Graph

private theorem expandingStep (b : ℝ) :
    (edge (9 / 4)).next (scaleState b expanding) = scaleState (b * -2) expanding := by
  apply Prod.ext
  · funext i
    cases i <;> norm_num [Wave.next, stage, adj, edge, scaleState, expanding] <;> ring
  · funext f
    norm_num [Wave.next, grad, stage, adj, edge, scaleState, expanding]
    ring

private theorem expandingOrbit (n : ℕ) :
    (edge (9 / 4)).orbit expanding n = scaleState ((-2) ^ n) expanding := by
  induction n with
  | zero => simp [orbit, scaleState]
  | succ n ih => rw [orbit, ih, expandingStep, pow_succ]

end Wave

theorem staggered_forward_backward_wave_cfl_stability :
    (∀ {C F : Type} [Fintype C] [Fintype F] [DecidableEq C] (a : Wave C F),
      a.WaveData → ∀ z : State C F,
      a.energy (a.next z) = a.energy z ∧
      (∀ n, a.energy (a.orbit z n) = a.energy z) ∧
      ∀ r, a.CFL r →
        0 ≤ a.energy z ∧ (1 - r) * a.physical z ≤ a.energy z ∧
        a.energy z ≤ (1 + r) * a.physical z ∧
        (r < 1 → ∀ n, a.physical (a.orbit z n) ≤ a.energy z / (1 - r) ∧
          a.physical (a.orbit z n) ≤ (1 + r) / (1 - r) * a.physical z)) ∧
    (let a := Wave.edge 2
     let z : State Bool Unit := (fun i => if i then -1 else 1, fun _ => 2)
     a.WaveData ∧ a.CFL 1 ∧ 0 < a.physical z ∧ a.energy z = 0) ∧
    (let a := Wave.edge (9 / 4)
     let z := Wave.expanding
     a.WaveData ∧ (¬ ∃ r, a.CFL r) ∧ 4 < a.dt ^ 2 * (2 * a.g ()) ∧ z.1 false ≠ 0 ∧
     a.next z = scaleState (-2) z ∧ 1 < |(-2 : ℝ)| ∧
     (∀ n, a.orbit z n = scaleState ((-2) ^ n) z) ∧
     ∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, B < |(a.orbit z n).1 false|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C F _ _ _ a ha z
    have hE (n : ℕ) : a.energy (a.orbit z n) = a.energy z := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Wave.orbit, Wave.invariant a ha, ih]
    refine ⟨Wave.invariant a ha z, hE, ?_⟩
    intro r hr
    obtain ⟨lower, upper⟩ := Wave.sandwich a ha z hr
    have hn := mul_nonneg (sub_nonneg.mpr hr.2.1) (Wave.physicalNonneg a ha z)
    refine ⟨hn.trans lower, lower, upper, ?_⟩
    intro h n
    have hpos := sub_pos.mpr h
    have bound : a.physical (a.orbit z n) ≤ a.energy z / (1 - r) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (Wave.sandwich a ha (a.orbit z n) hr).1.trans_eq (hE n)
    refine ⟨bound, bound.trans ?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right upper hpos.le
  · norm_num [Wave.edge, Wave.WaveData, Wave.CFL, Wave.charge, Wave.physical,
      Wave.energy, Wave.grad, Bool.forall_bool, Fintype.sum_bool]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Wave.expandingOrbit, ?_⟩
    · norm_num [Wave.edge, Wave.WaveData]
    · rintro ⟨r, hr⟩
      have hf := hr.2.2 false
      norm_num [Wave.edge, Wave.charge] at hf
      nlinarith only [hf, hr.1, hr.2.1]
    · norm_num [Wave.edge]
    · norm_num [Wave.expanding]
    · simpa [scaleState] using Wave.expandingStep 1
    · norm_num
    · intro B
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
      refine ⟨N, fun n hn => ?_⟩
      rw [Wave.expandingOrbit]
      change B < |(-2 : ℝ) ^ n * 1|
      rw [mul_one, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact hN.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)

end FloodLeanKronLtsNepinGuarantees
