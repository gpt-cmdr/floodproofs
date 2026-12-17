module

public import FloodLeanStorageScaledTileIC.Spec.Model

/-! Frozen L1 statements for IC.1–6. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanStorageScaledTileIC

/-- IC.1 Exact factor assembly, solve equivalence and dense work saved. -/
theorem wet_components {a b : ℕ} (A L : Mat (Fin a)) (B R : Mat (Fin b))
    (h : Components A L B R) (x f : Fin a ⊕ Fin b → ℝ) :
    Chol (Sum.elim Fin.val (fun i => a + i.val)) (block A B) (block L R) ∧
    (mv (block A B) x = f ↔
      mv A (x ∘ Sum.inl) = f ∘ Sum.inl ∧ mv B (x ∘ Sum.inr) = f ∘ Sum.inr) ∧
    work6 (a + b) = work6 a + work6 b + 6 * a * b * (a + b + 1) := sorry

/-- IC.2 Weak margins cannot decrease. Strict margins survive both dropping and elimination. -/
theorem drop_safe {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (h : Drop A B) :
    Z B ∧ (∀ i, 0 < B i i) ∧ (∀ i, margin A i ≤ margin B i) ∧
    (PD A → PD B) ∧ (Strict A → Strict B ∧ PD B ∧
      ∀ C, Relation.ReflTransGen Step B C →
        Z C ∧ Strict C ∧ PD C ∧ ∀ p, 0 < C p p) := sorry

/-- IC.3 A storage-relative perturbation controls the complete Rayleigh spread. -/
theorem storage_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T E : Mat ι) (δ : ℝ) (h : Storage d T E δ) :
    Spectral (system d T) (perturbed (system d T) E) δ ∧
    (δ = 1 / 10 → (1 + δ) / (1 - δ) = 11 / 9) := sorry

/-- IC.4 No positive diagonal-relative threshold gives a uniform condition bound. -/
theorem diagonal_failure :
    ∀ ε K : ℝ, 0 < ε → ∃ g t : ℝ, 0 < t ∧ t < g ∧ K * t < g ∧
      let A := chain g t false
      let B := chain g t true
      Drop A B ∧ Strict A ∧ PD A ∧ PD B ∧
      (∀ i, ∑ j, |A i j - B i j| ≤ ε * A i i) ∧
      K < rq A B ![1, 0, 0, 0] / rq A B (fun _ => 1) := sorry

/-- IC.5 The pointwise and peak prediction errors on any nonempty new front. -/
theorem front_obstruction {ι : Type} {k : ℕ} (W : Set ι) (u : Fin k → ι → ℝ)
    (h : History W u) (c : Fin k → ℝ) (f : ι → ℝ) (F : Finset ι)
    (hne : F.Nonempty) (hf : ∀ i ∈ F, i ∉ W) :
    (∀ i, i ∉ W → predict u c i = 0) ∧
    peak F hne (fun i => f i - predict u c i) = peak F hne f := sorry

/-- IC.6 Soundness for any accepted rational certificate and a three-cell cascade. -/
theorem certificate :
    (∀ {n : ℕ} (d : Fin n → ℚ) (E : Fin n → Fin n → ℚ) (δ : ℚ),
      check d E δ = true → ∀ T : Mat (Fin n), Sym T → (∀ x, 0 ≤ energy T x) →
      let A := system (fun i => (d i : ℝ)) T
      Spectral A (perturbed A (liftMat E)) δ) ∧
    check (fun _ => 10) bridge (1 / 10) = true ∧
    check (fun _ => 10) bridge (1 / 11) = false ∧
    let A := system (fun _ => 10) (liftMat cascade)
    Spectral A (perturbed A (liftMat bridge)) (1 / 10) := sorry

end FloodLeanStorageScaledTileIC
