module

import Mathlib.Tactic.NormNum
public import FloodLeanKronLtsNepinGuarantees.Spec.Kron
public import FloodLeanKronLtsNepinGuarantees.Spec.Transfers

@[expose] public section
noncomputable section

namespace FloodLeanKronLtsNepinGuarantees

open Network Schedule

/-- Chain 0–1–2–3 with successive weights 1, 2 and 3. Its exact full
solution is (1,2,3,4). The two core errors have opposite signs. -/
def pathFour : Network where
  nodes := {0, 1, 2, 3}
  s i := if i = 0 then 2 else if i = 3 then 3 else 1
  w i j := if i + 1 = j ∨ j + 1 = i then
    (if i + j = 1 then 1 else if i + j = 3 then 2 else 3) else 0
  b i := if i = 3 then 15 else if i = 2 then 2 else 1

set_option maxHeartbeats 1600000 in
theorem kron_witness :
    ∃ (a : Network) (ps : List ℕ) (x y : ℕ → ℝ) (ε : ℝ),
      a.KronData ps ∧ a.nodes.card = 4 ∧ ps = [1, 2] ∧
      a.w 0 2 = 0 ∧ (a.eliminate 1).w 0 2 = 1 / 2 ∧
      (a.reduceNet ps).nodes = {0, 3} ∧ (a.reduceNet ps).w 0 3 = 3 / 10 ∧
      (a.reduceNet ps).Solves x ∧ 0 < ε ∧ (a.reduceNet ps).Close y x ε ∧
      x 0 < y 0 ∧ y 3 < x 3 ∧ (a.reduceNet ps).flux x 0 = -9 / 10 ∧
      (a.reduceNet ps).flux y 0 = -3 / 5 ∧
      a.recover ps x 2 = 3 ∧ a.recover ps y 2 = 11 / 4 := by
  have h₁ : ({0, 1, 2, 3} : Finset ℕ).erase 1 = {0, 2, 3} := by decide
  have h₂ : ({0, 2, 3} : Finset ℕ).erase 2 = {0, 3} := by decide
  have h₃ (f : ℕ → ℝ) : (∑ i ∈ ({0, 2, 3} : Finset ℕ), f i) = f 0 + (f 2 + f 3) := by
    norm_num [Finset.sum_insert]
  have h₄ (f : ℕ → ℝ) : (∑ i ∈ ({0, 3} : Finset ℕ), f i) = f 0 + f 3 := by
    norm_num [Finset.sum_insert]
  refine ⟨pathFour, [1, 2], fun i => if i = 0 then 1 else 4,
    fun i => if i = 0 then 3 / 2 else 7 / 2, 1 / 2, ⟨?_, by decide, ?_⟩, ?_⟩
  · norm_num [SDDM, pathFour]
  · refine ⟨by decide, ⟨0, 2, ?_⟩, by decide, ⟨0, 3, ?_⟩, trivial⟩
    · simp only [pathFour, h₁]
      norm_num
    · simp only [pathFour, eliminate, h₁, h₂]
      norm_num
  · simp only [pathFour, reduceNet, recover, liftRow, eliminate, diag, coupling,
      h₁, h₂, h₃, h₄, Solves, flux, Close]
    norm_num

/-- Two face blocks. A fast donor spends two units and then only one.
The initially dry slow cell receives three at synchronization and sends two back. -/
def staggered : Schedule Bool Unit where
  left _ := false
  right _ := true
  cell i := if i then 1 else 0
  face _ := 1
  top := 2
  dt := 1
  q _ k := if k = 0 then 2 else -1
  initial i := if i then 0 else 3

set_option maxHeartbeats 1600000 in
theorem lts_witness :
    ∃ g : Schedule Bool Unit, g.LtsData ∧ g.cell false < g.cell true ∧ g.face () < g.top ∧
      g.held () 1 = 2 ∧ g.held () 2 = -1 ∧ g.volume true 0 = 0 ∧
      g.demand false 0 = 2 ∧ g.alpha (g.ledger 0) () 0 = 1 ∧
      (g.ledger 1).pending true () = 2 ∧ g.volume true 1 = 0 ∧
      g.demand false 1 = 2 ∧ g.volume false 1 = 1 ∧ g.alpha (g.ledger 1) () 1 = 1 / 2 ∧
      g.volume false 2 = 0 ∧ g.volume true 2 = 3 ∧
      g.demand true 2 = 0 ∧ g.demand true 3 = 2 ∧
      g.volume false 4 = 2 ∧ g.volume true 4 = 1 := by
  refine ⟨staggered, ?_⟩
  norm_num [LtsData, Clocks, Inputs, staggered, Bool.forall_bool, volume, ledger, advance,
    net, released, incoming, debit, transfer, alpha, factor, demand, request, pulse,
    due, donor, receiver, held, period]

end FloodLeanKronLtsNepinGuarantees
