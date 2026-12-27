module

public import FloodLeanKronLtsNepinGuarantees.Spec.Transfers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive donor limiting and conservative dyadic settlement

Strategy: Count one closing pulse per cell interval inside each face block.
Factor the debit sum by donor and induct on stock and pending credits.
Telescope the registers and the stocks, then evaluate the misaligned control.
Lemmas (proved): blockPulse → quadrature → rawTotals, factorPaid → debitTotal →
ledgerNonneg, registerSum → settledNet → endpointSum and macroTotal → T2.
first_unjustified_step: correspondence of an engine's actual rate refresh,
startup and step-growth policy with the fixed block schedule and empty registers.
A companion L2 probe would vary the first duration across donor exhaustion.
-/

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

namespace TransferProof

open Schedule

private theorem periodPos (l : ℕ) : 0 < period l :=
  pow_pos (by decide : 0 < (2 : ℕ)) _

private theorem splits {l r : ℕ} (h : l ≤ r) : ∃ n, period r = period l * n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  exact ⟨period k, by rw [hk, period, pow_add]; rfl⟩

private theorem blocks (s n : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (s * n), f m) =
      ∑ b ∈ Finset.range n, ∑ k ∈ Finset.range s, f (s * b + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- One full face block. Count the last tick of each cell interval. -/
private theorem blockPulse {l r : ℕ} (h : l ≤ r) (b : ℕ) (v : ℝ) :
    (∑ k ∈ Finset.range (period r),
      if (period r * b + k + 1) % period l = 0 then (period l : ℝ) * v else 0) =
      (period r : ℝ) * v := by
  obtain ⟨n, hn⟩ := splits h
  obtain ⟨last, hl⟩ := Nat.exists_eq_succ_of_ne_zero (periodPos l).ne'
  have hit (j : ℕ) :
      (∑ i ∈ Finset.range (period l),
        if (period l * n * b + (period l * j + i) + 1) % period l = 0
          then (period l : ℝ) * v else 0) = (period l : ℝ) * v := by
    have shift (i : ℕ) :
        (period l * n * b + (period l * j + i) + 1) % period l = (i + 1) % period l := by
      rw [Nat.mul_assoc, Nat.add_assoc, Nat.mul_add_mod, Nat.add_assoc, Nat.mul_add_mod]
    rw [Finset.sum_eq_single_of_mem last (Finset.mem_range.mpr (by omega))]
    · rw [shift, show last + 1 = period l from hl.symm, Nat.mod_self, ite_eq_left rfl]
    · intro i hi hne
      have := Finset.mem_range.mp hi
      rw [shift, Nat.mod_eq_of_lt (by omega : i + 1 < period l), ite_eq_right (by omega)]
  rw [hn, blocks]
  simp only [hit]
  simp [nsmul_eq_mul, mul_comm, mul_left_comm]

variable {C F : Type} (g : Schedule C F)

/-- The endpoint chosen to make a request can depend on the sign of the held
rate. Both that endpoint and its requested rate are fixed within the block. -/
private theorem quadrature (f : F) (pick : ℝ → C) (rate : ℝ → ℝ)
    (hc : ∀ q, g.cell (pick q) ≤ g.face f) (ht : g.face f ≤ g.top) :
    (∑ m ∈ Finset.range (period g.top),
      if g.due (pick (g.held f m)) m then
        (period (g.cell (pick (g.held f m))) : ℝ) * rate (g.held f m) else 0) =
    ∑ m ∈ Finset.range (period g.top), rate (g.held f m) := by
  obtain ⟨n, hn⟩ := splits ht
  rw [hn, blocks, blocks (period (g.face f)) n (fun m => rate (g.held f m))]
  apply Finset.sum_congr rfl
  intro b _
  have fixed (k : ℕ) (hk : k ∈ Finset.range (period (g.face f))) :
      g.held f (period (g.face f) * b + k) = g.q f b := by
    rw [held, Nat.mul_add_div (periodPos _), Nat.div_eq_of_lt (Finset.mem_range.mp hk), add_zero]
  calc
    _ = ∑ k ∈ Finset.range (period (g.face f)),
        if g.due (pick (g.q f b)) (period (g.face f) * b + k)
        then (period (g.cell (pick (g.q f b))) : ℝ) * rate (g.q f b) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [fixed k hk]
    _ = (period (g.face f) : ℝ) * rate (g.q f b) := blockPulse (hc _) b _
    _ = ∑ _k ∈ Finset.range (period (g.face f)), rate (g.q f b) := by
          simp [nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => congrArg rate (fixed k hk).symm

private theorem rawTotals (h : g.LtsData) (f : F) :
    (∑ m ∈ Finset.range (period g.top), g.request f m) =
      (∑ m ∈ Finset.range (period g.top), g.dt * |g.held f m|) ∧
    (∑ m ∈ Finset.range (period g.top), g.pulse (g.left f) f m) =
      (∑ m ∈ Finset.range (period g.top), g.pulse (g.right f) f m) := by
  obtain ⟨hl, hr, ht⟩ := h.1.2 f
  constructor
  · let pick (q : ℝ) := if 0 ≤ q then g.left f else g.right f
    have hc (q : ℝ) : g.cell (pick q) ≤ g.face f := by
      unfold pick
      split
      · exact hl
      · exact hr
    rw [← quadrature g f pick (fun q => g.dt * |q|) hc ht]
    apply Finset.sum_congr rfl
    intro m _
    change |g.pulse (g.donor f m) f m| =
      if g.due (g.donor f m) m then
        (period (g.cell (g.donor f m)) : ℝ) * (g.dt * |g.held f m|) else 0
    rw [pulse]
    split
    · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg h.2.1.le, mul_assoc]
    · exact abs_zero
  · have endpoint (c : C) (hc : g.cell c ≤ g.face f) :
        (∑ m ∈ Finset.range (period g.top), g.pulse c f m) =
        ∑ m ∈ Finset.range (period g.top), g.dt * g.held f m := by
      simpa only [pulse, mul_assoc] using
        quadrature g f (fun _ => c) (fun q => g.dt * q) (fun _ => hc) ht
    exact (endpoint _ hl).trans (endpoint _ hr).symm

private theorem factorBounds (V D : ℝ) :
    0 ≤ factor V D ∧ factor V D ≤ 1 ∧ (D ≤ V → factor V D = 1) := by
  unfold factor
  split
  next h =>
    refine ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _, ?_⟩
    intro hV
    have dt : 1 ≤ V / D := (le_div_iff₀ h).mpr (by simpa using hV)
    exact min_eq_left (dt.trans (le_max_right _ _))
  next => exact ⟨zero_le_one, le_rfl, fun _ => rfl⟩

private theorem factorPaid {V D : ℝ} (hv : 0 ≤ V) :
    factor V D * D = min D V := by
  by_cases h : D ≤ V
  · rw [(factorBounds V D).2.2 h, one_mul, min_eq_left h]
  have hd := lt_of_not_ge h
  have pos := hv.trans_lt hd
  have small : V / D ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using hd.le)
  rw [factor, ite_eq_left pos, max_eq_right (div_nonneg hv pos.le), min_eq_right small,
    div_mul_cancel₀ _ pos.ne', min_eq_right hd.le]

variable [DecidableEq C] [Fintype F]

/-- Every outgoing face of a given donor uses the same pre-update stock. -/
private theorem debitTotal (v : Ledger C F) (c : C) (m : ℕ) (hv : 0 ≤ v.stock c) :
    (∑ f, g.debit v c f m) = min (g.demand c m) (v.stock c) := by
  rw [← factorPaid hv]
  let a := factor (v.stock c) (g.demand c m)
  change _ = a * (∑ f, if g.donor f m = c then g.request f m else 0)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hd : g.donor f m = c <;> simp [debit, transfer, alpha, hd, a]

private theorem incomingNonneg (v : Ledger C F) (c : C) (f : F) (m : ℕ) :
    0 ≤ g.incoming v c f m := by
  rw [incoming]
  split
  · exact mul_nonneg (factorBounds _ _).1 (abs_nonneg _)
  · exact le_rfl

private theorem ledgerNonneg (h : g.Inputs) (m : ℕ) (c : C) :
    0 ≤ g.volume c m ∧ ∀ f, 0 ≤ (g.ledger m).pending c f := by
  induction m with
  | zero => exact ⟨h.2.1 c, fun _ => le_rfl⟩
  | succ m ih =>
    have available (f : F) :
        0 ≤ (g.ledger m).pending c f + g.incoming (g.ledger m) c f m :=
      add_nonneg (ih.2 f) (incomingNonneg g _ _ _ _)
    have budget : 0 ≤ (g.ledger m).stock c := ih.1
    constructor
    · have received : 0 ≤ ∑ f, g.released (g.ledger m) c f m := by
        apply Finset.sum_nonneg
        intro f _
        rw [released]
        split
        · exact available f
        · exact le_rfl
      change 0 ≤ (g.ledger m).stock c + ∑ f,
        (g.released (g.ledger m) c f m - g.debit (g.ledger m) c f m)
      rw [Finset.sum_sub_distrib, debitTotal g _ _ _ budget]
      linarith only [received, min_le_right (g.demand c m) ((g.ledger m).stock c)]
    · intro f
      simp only [ledger, advance]
      split
      · exact le_rfl
      · exact available f

private theorem idle (c : C) (m : ℕ) (h : ¬ g.due c m) :
    g.volume c (m + 1) = g.volume c m := by
  change (g.ledger m).stock c + ∑ f, g.net (g.ledger m) c f m = (g.ledger m).stock c
  suffices (∑ f, g.net (g.ledger m) c f m) = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hd : g.donor f m = c <;>
    simp [net, released, debit, transfer, request, pulse, hd, h]

/-- Add pending credit to the settled net for a telescoping identity, even
at a tick where the receiver is idle. -/
private theorem registerSum (c : C) (f : F) (n : ℕ) :
    (∑ m ∈ Finset.range n, g.net (g.ledger m) c f m) + (g.ledger n).pending c f =
      ∑ m ∈ Finset.range n, (g.incoming (g.ledger m) c f m - g.debit (g.ledger m) c f m) := by
  induction n with
  | zero => simp [ledger]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp only [ledger, advance, net, released]
    split <;> ring

private theorem pendingZero (h : g.Clocks) (c : C) (f : F) :
    (g.ledger (period g.top)).pending c f = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (periodPos g.top).ne'
  have dueAtEnd : g.due c m := by
    change (m + 1) % period (g.cell c) = 0
    rw [show m + 1 = period g.top from hm.symm]
    exact Nat.mod_eq_zero_of_dvd (splits (h.1 c))
  rw [hm, ledger]
  simp only [advance, ite_eq_left dueAtEnd]

private theorem settledNet (h : g.Clocks) (c : C) (f : F) :
    (∑ m ∈ Finset.range (period g.top), g.net (g.ledger m) c f m) =
      ∑ m ∈ Finset.range (period g.top),
        (g.incoming (g.ledger m) c f m - g.debit (g.ledger m) c f m) := by
  rw [← registerSum g c f, pendingZero g h, add_zero]

private theorem endpointSum (h : g.LtsData) (f : F) :
    (∑ m ∈ Finset.range (period g.top), g.net (g.ledger m) (g.left f) f m) +
      (∑ m ∈ Finset.range (period g.top), g.net (g.ledger m) (g.right f) f m) = 0 := by
  rw [settledNet g h.1, settledNet g h.1, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m _
  have ne := h.2.2.2 f
  by_cases hs : 0 ≤ g.held f m <;>
    simp [incoming, debit, receiver, donor, ne, ne.symm, hs]

private theorem stockSum (c : C) (n : ℕ) :
    g.volume c n - g.initial c =
      ∑ m ∈ Finset.range n, ∑ f, g.net (g.ledger m) c f m := by
  induction n with
  | zero => simp [volume, ledger]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [volume, ledger, advance]
    ring

private theorem macroTotal [Fintype C] (h : g.Clocks) :
    (∑ c, g.macroChange c) = 0 := by
  have changeOfStock (c : C) : g.macroChange c =
      ∑ f, ∑ m ∈ Finset.range (period g.top),
        (g.incoming (g.ledger m) c f m - g.debit (g.ledger m) c f m) := by
    rw [macroChange, stockSum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => settledNet g h c f
  simp_rw [changeOfStock]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  simp [Finset.sum_sub_distrib, incoming, debit]

end TransferProof

open TransferProof Schedule

theorem lts_donor_limiter_positivity_and_conservation :
    (∀ {C F : Type} [Fintype C] [Fintype F] [DecidableEq C] (g : Schedule C F),
      g.LtsData →
      let ticks := Finset.range (period g.top)
      (∀ m < period g.top, ∀ f,
        let c := g.donor f m
        let α := g.alpha (g.ledger m) f m
        0 ≤ α ∧ α ≤ 1 ∧ (g.demand c m ≤ g.volume c m → α = 1)) ∧
      (∀ m < period g.top, ∀ c,
        (∑ f, g.debit (g.ledger m) c f m) = min (g.demand c m) (g.volume c m) ∧
        (¬ g.due c m → g.volume c (m + 1) = g.volume c m)) ∧
      (∀ m ≤ period g.top, ∀ c, 0 ≤ g.volume c m ∧ ∀ f, 0 ≤ (g.ledger m).pending c f) ∧
      (∀ f,
        (∑ m ∈ ticks, g.request f m) = (∑ m ∈ ticks, g.dt * |g.held f m|) ∧
        (∑ m ∈ ticks, g.pulse (g.left f) f m) = (∑ m ∈ ticks, g.pulse (g.right f) f m) ∧
        (∀ c, (g.ledger (period g.top)).pending c f = 0) ∧
        (∑ m ∈ ticks, g.net (g.ledger m) (g.left f) f m) +
          (∑ m ∈ ticks, g.net (g.ledger m) (g.right f) f m) = 0) ∧
      (∑ c, g.macroChange c) = 0) ∧
    (let g := Schedule.mismatch
     g.Inputs ∧ g.cell (g.left ()) ≤ g.face () ∧ g.face () < g.cell (g.right ()) ∧
     (∀ c, g.cell c ≤ g.top) ∧ g.face () ≤ g.top ∧
     (∀ m < period g.top, g.alpha (g.ledger m) () m = 1) ∧
     g.naiveChange false = -4 ∧ g.naiveChange true = 2 ∧
     (∑ c, g.naiveChange c) = -2 ∧ (∑ c, g.macroChange c) = 0) := by
  constructor
  · intro C F _ _ _ g h ticks
    refine ⟨?_, ?_, fun m _ => ledgerNonneg g h.2 m, ?_, macroTotal g h.1⟩
    · intro m _ f
      exact factorBounds ((g.ledger m).stock (g.donor f m)) (g.demand (g.donor f m) m)
    · intro m _ c
      exact ⟨debitTotal g _ c m (ledgerNonneg g h.2 m c).1, idle g c m⟩
    · intro f
      exact ⟨(rawTotals g h f).1, (rawTotals g h f).2, fun c => pendingZero g h.1 c f,
        endpointSum g h f⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [Inputs, mismatch, Bool.forall_bool]
    · decide
    · decide
    · norm_num [mismatch, Bool.forall_bool]
    · decide
    · intro m hm
      change m < 2 at hm
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;>
        norm_num [mismatch, ledger, advance, net, released, incoming, debit, transfer, alpha,
          factor, demand, request, pulse, due, donor, receiver, held, period]
    · norm_num [mismatch, naiveChange, pulse, due, held, period, Finset.sum_range_succ]
    · norm_num [mismatch, naiveChange, pulse, due, held, period, Finset.sum_range_succ]
    · norm_num [mismatch, naiveChange, pulse, due, held, period, Finset.sum_range_succ,
        Fintype.sum_bool]
    · norm_num [mismatch, macroChange, volume, ledger, advance, net, released, incoming,
        debit, transfer, alpha, factor, demand, request, pulse, due, donor, receiver, held,
        period, Fintype.sum_bool]

end FloodLeanKronLtsNepinGuarantees
