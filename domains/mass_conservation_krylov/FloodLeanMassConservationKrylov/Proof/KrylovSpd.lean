module

public import FloodLeanMassConservationKrylov.Proof.FluxBalance

/-!
Proof plan — `MC.2` (SPD, Hilbert space, Krylov subspaces of the frozen linear system)
Strategy: prove `xᵀ A y = ∑ d_i x_i y_i + α ∑ t_f (x_L - x_R)(y_L - y_R)` once
(`dotProduct_casulliStelling`) and read off symmetry, coercivity, and the anchored-storage case.
Build an `InnerProductSpace.Core` from any real `PosDef` matrix; completeness is finite-dimensional.
Solution membership in `K_N` uses Cayley–Hamilton invariance; best approximation uses orthogonal
projection in the energy inner product.
Lemmas: dotProduct_casulliStelling, casulliStelling_isSymm, posDef_inducesHilbertSpace,
core_best_approx, krylov_card_invariant, solution_mem_krylov,
casulliStelling_posDef (all proved).
Paired L2 probes: PENDING-L2 (see the `Spec/` Abstraction & Placeholder Ledger).
first_unjustified_step: that the assembled engine matrix has this frozen-coefficient symmetric form
(a full Newton Jacobian with transmissivity derivatives may differ).
-/

@[expose] public section

open Finset Matrix

namespace FloodLeanMassConservationKrylov

/-! ### General real SPD matrices -/

section General

variable {C : Type*} [Fintype C]

/-- The energy inner product of a real positive definite matrix. -/
@[instance_reducible]
noncomputable def energyCore (A : Matrix C C ℝ) (hA : A.PosDef) :
    InnerProductSpace.Core ℝ (C → ℝ) where
  inner x y := x ⬝ᵥ A *ᵥ y
  conj_inner_symm x y := by
    have hT : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.1
    simp only [conj_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  re_inner_nonneg x := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
  add_left x y z := by simp [add_dotProduct]
  smul_left x y r := by simp [smul_dotProduct]
  definite x hx := by
    by_contra hne
    have := hA.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    exact this.ne' hx

theorem core_completeSpace {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (c : InnerProductSpace.Core ℝ E) :
    @CompleteSpace E
      c.toNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace := by
  let : NormedAddCommGroup E := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  exact FiniteDimensional.completeSpace ℝ E

theorem posDef_inducesHilbertSpace (A : Matrix C C ℝ) (hA : A.PosDef) : InducesHilbertSpace A :=
  ⟨energyCore A hA, fun _ _ => rfl, core_completeSpace _⟩

/-- Unique best approximation from a subspace in the norm of an inner-product core. -/
theorem core_best_approx {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (c : InnerProductSpace.Core ℝ E) (K : Submodule ℝ E) (x : E) :
    ∃! y, y ∈ K ∧ ∀ z ∈ K, c.inner (y - x) (y - x) ≤ c.inner (z - x) (z - x) := by
  let : NormedAddCommGroup E := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  have hI : ∀ v : E, c.inner v v = ‖v‖ ^ 2 := fun v => real_inner_self_eq_norm_sq v
  simp only [hI]
  have hPyth : ∀ z ∈ K,
      ‖z - x‖ ^ 2 = ‖z - K.starProjection x‖ ^ 2 + ‖K.starProjection x - x‖ ^ 2 := by
    intro z hz
    have h0 : inner ℝ (z - K.starProjection x) (K.starProjection x - x) = 0 := by
      have := Submodule.starProjection_inner_eq_zero (K := K) x (z - K.starProjection x)
        (K.sub_mem hz (K.starProjection_apply_mem x))
      rw [real_inner_comm, ← neg_sub x, inner_neg_left, this, neg_zero]
    have hSplit : z - x = (z - K.starProjection x) + (K.starProjection x - x) := by abel
    rw [hSplit, norm_add_sq_real, h0]
    ring
  refine ⟨K.starProjection x, ⟨K.starProjection_apply_mem x, fun z hz => ?_⟩, ?_⟩
  · rw [hPyth z hz]
    nlinarith [sq_nonneg ‖z - K.starProjection x‖]
  · rintro y ⟨hy, hMin⟩
    have h1 := hMin _ (K.starProjection_apply_mem x)
    rw [hPyth y hy] at h1
    have h2 : ‖y - K.starProjection x‖ ^ 2 ≤ 0 := by linarith
    have h3 : ‖y - K.starProjection x‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)

variable [DecidableEq C]

theorem krylov_mono (A : Matrix C C ℝ) (r : C → ℝ) {m n : ℕ} (h : m ≤ n) :
    krylov A r m ≤ krylov A r n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k, k.2.trans_le h⟩, rfl⟩

theorem pow_mulVec_mem_krylov (A : Matrix C C ℝ) (r : C → ℝ) {k m : ℕ} (h : k < m) :
    (A ^ k) *ᵥ r ∈ krylov A r m :=
  Submodule.subset_span ⟨⟨k, h⟩, rfl⟩

theorem mulVec_mem_krylov_succ (A : Matrix C C ℝ) (r : C → ℝ) (m : ℕ) {x : C → ℝ}
    (hx : x ∈ krylov A r m) : A *ᵥ x ∈ krylov A r (m + 1) := by
  have hle : krylov A r m ≤ (krylov A r (m + 1)).comap A.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have h : A *ᵥ ((A ^ (k : ℕ)) *ᵥ r) = (A ^ ((k : ℕ) + 1)) *ᵥ r := by
      rw [Matrix.mulVec_mulVec, pow_succ']
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, h]
    exact pow_mulVec_mem_krylov A r (Nat.succ_lt_succ k.2)
  exact hle hx

theorem finrank_krylov_le (A : Matrix C C ℝ) (r : C → ℝ) (m : ℕ) :
    Module.finrank ℝ (krylov A r m) ≤ m := by
  have h := finrank_range_le_card (R := ℝ) (fun k : Fin m => (A ^ (k : ℕ)) *ᵥ r)
  rw [Fintype.card_fin] at h
  exact h

/-- Cayley–Hamilton: `K_N(A, r)` with `N` the number of cells is invariant under `A`. -/
theorem krylov_card_invariant [Nonempty C] (A : Matrix C C ℝ) (r : C → ℝ) {x : C → ℝ}
    (hx : x ∈ krylov A r (Fintype.card C)) : A *ᵥ x ∈ krylov A r (Fintype.card C) := by
  have hdeg : A.charpoly.natDegree = Fintype.card C := A.charpoly_natDegree_eq_dim
  have hpos : 0 < Fintype.card C := Fintype.card_pos
  have hTop : (A ^ Fintype.card C) *ᵥ r ∈ krylov A r (Fintype.card C) := by
    have hne : A.charpoly ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hdeg
      omega
    have hlt : (Polynomial.X ^ Fintype.card C %ₘ A.charpoly).natDegree < Fintype.card C :=
      hdeg ▸ Polynomial.natDegree_modByMonic_lt _ A.charpoly_monic hne
    rw [A.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hlt, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (pow_mulVec_mem_krylov A r (Finset.mem_range.mp hk))
  have hle : krylov A r (Fintype.card C + 1) ≤ krylov A r (Fintype.card C) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp k.2 with hk | hk
    · exact pow_mulVec_mem_krylov A r hk
    · change (A ^ (k : ℕ)) *ᵥ r ∈ krylov A r (Fintype.card C)
      rw [hk]
      exact hTop
  exact hle (mulVec_mem_krylov_succ A r _ hx)

/-- For an injective square matrix the solution of `A x = r` exists and lies in `K_N(A, r)`. -/
theorem solution_mem_krylov (A : Matrix C C ℝ) (hA : Function.Injective A.mulVec) (r : C → ℝ) :
    ∃ x, A *ᵥ x = r ∧ x ∈ krylov A r (Fintype.card C) := by
  rcases isEmpty_or_nonempty C with hE | hN
  · exact ⟨0, Subsingleton.elim _ _, Submodule.zero_mem _⟩
  let T : krylov A r (Fintype.card C) →ₗ[ℝ] krylov A r (Fintype.card C) :=
    A.mulVecLin.restrict fun x hx => krylov_card_invariant A r hx
  have hInj : Function.Injective T := by
    intro x y hxy
    have h : A *ᵥ (x : C → ℝ) = A *ᵥ (y : C → ℝ) := congrArg Subtype.val hxy
    exact Subtype.ext (hA h)
  have hr : r ∈ krylov A r (Fintype.card C) := by
    simpa using pow_mulVec_mem_krylov A r (k := 0) (Fintype.card_pos (α := C))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hInj ⟨r, hr⟩
  exact ⟨x, congrArg Subtype.val hx, x.2⟩

end General

/-! ### The Casulli–Stelling matrix -/

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

/-- `xᵀ A y = ∑ d_i x_i y_i + α ∑ t_f (x_L - x_R)(y_L - y_R)`. -/
theorem dotProduct_casulliStelling (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (x y : C → ℝ) :
    x ⬝ᵥ M.casulliStelling α d t *ᵥ y = ∑ i, d i * (x i * y i) +
      α * ∑ f, t f * ((x (M.left f) - x (M.right f)) * (y (M.left f) - y (M.right f))) := by
  simp only [dotProduct, casulliStelling_mulVec_apply, netFlux_eq_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h : ∑ i, x i * M.sgn i f = x (M.left f) - x (M.right f) := by
      simp [FaceMesh.sgn, mul_sub, Finset.sum_sub_distrib]
    rw [← h, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype C] in
theorem casulliStelling_isSymm (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ) :
    (M.casulliStelling α d t)ᵀ = M.casulliStelling α d t := by
  simp [FaceMesh.casulliStelling, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem casulliStelling_posDef_of_energy_pos (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (h : ∀ x : C → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.casulliStelling α d t *ᵥ x) :
    (M.casulliStelling α d t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact casulliStelling_isSymm M α d t
  · simpa using h x hx

/-- MC.2a For nonempty cells with positive storage slopes, `α > 0`, and nonnegative transmissivities, the
frozen-coefficient matrix `A = diag d + α Bᵀ diag(t) B` is symmetric, coercive with constant
`min_i d_i > 0`, and positive definite; `(x, y)_A = xᵀ A y` makes `ℝ^N` a Hilbert space. This is a
statement about the finite linear system inside one step, not about any PDE. -/
theorem casulli_stelling_linearization_spd_hilbert [Nonempty C] (M : FaceMesh C F) (α : ℝ)
    (d : C → ℝ) (t : F → ℝ) (h : CasulliStellingValid α d t) :
    (M.casulliStelling α d t)ᵀ = M.casulliStelling α d t ∧
    0 < univ.inf' univ_nonempty d ∧
    (∀ x : C → ℝ, univ.inf' univ_nonempty d * ∑ i, x i ^ 2 ≤
      x ⬝ᵥ M.casulliStelling α d t *ᵥ x) ∧
    (∀ x : C → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.casulliStelling α d t *ᵥ x) ∧
    (M.casulliStelling α d t).PosDef ∧
    InducesHilbertSpace (M.casulliStelling α d t) := by
  have hMin : 0 < univ.inf' univ_nonempty d :=
    (Finset.lt_inf'_iff _).mpr fun i _ => h.hStoragePos i
  have hCoer : ∀ x : C → ℝ, univ.inf' univ_nonempty d * ∑ i, x i ^ 2 ≤
      x ⬝ᵥ M.casulliStelling α d t *ᵥ x := by
    intro x
    rw [dotProduct_casulliStelling, Finset.mul_sum]
    have h1 : ∑ i, univ.inf' univ_nonempty d * x i ^ 2 ≤ ∑ i, d i * (x i * x i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le d hi) (sq_nonneg _)
    have h2 : 0 ≤ α * ∑ f, t f *
        ((x (M.left f) - x (M.right f)) * (x (M.left f) - x (M.right f))) :=
      mul_nonneg h.hAlphaPos.le
        (Finset.sum_nonneg fun f _ => mul_nonneg (h.hTransNonneg f) (mul_self_nonneg _))
    linarith
  have hPos : ∀ x : C → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.casulliStelling α d t *ᵥ x := by
    intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi' : x i ≠ 0 := hi
    have hSq : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
    exact (mul_pos hMin hSq).trans_le (hCoer x)
  have hPD := casulliStelling_posDef_of_energy_pos M α d t hPos
  exact ⟨casulliStelling_isSymm M α d t, hMin, hCoer, hPos, hPD, posDef_inducesHilbertSpace _ hPD⟩

theorem casulliStelling_posDef (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (h : CasulliStellingValid α d t) : (M.casulliStelling α d t).PosDef := by
  rcases isEmpty_or_nonempty C with hE | hN
  · exact casulliStelling_posDef_of_energy_pos M α d t fun x hx =>
      absurd (Subsingleton.elim x 0) hx
  · exact (casulli_stelling_linearization_spd_hilbert M α d t h).2.2.2.2.1

/-- MC.2b Krylov subspaces of the linearized step. `K_m(A, r)` is a linear subspace of `ℝ^N` of
dimension at most `m`, nested, and mapped by `A` into `K_{m+1}`. The linear step has exactly one
solution `x`, `x ∈ K_N(A, r)`, and for every `m` there is exactly one element of `K_m(A, r)` with
smallest energy error. (That exact-arithmetic conjugate gradients from a zero start computes this
element is classical and is not proved here.) -/
theorem casulli_stelling_krylov_subspace_valid (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (r : C → ℝ) (h : CasulliStellingValid α d t) :
    (∀ m, Module.finrank ℝ (krylov (M.casulliStelling α d t) r m) ≤ m) ∧
    (∀ m, krylov (M.casulliStelling α d t) r m ≤ krylov (M.casulliStelling α d t) r (m + 1)) ∧
    (∀ m, ∀ x ∈ krylov (M.casulliStelling α d t) r m,
      M.casulliStelling α d t *ᵥ x ∈ krylov (M.casulliStelling α d t) r (m + 1)) ∧
    ∃ x : C → ℝ, M.casulliStelling α d t *ᵥ x = r ∧
      (∀ y : C → ℝ, M.casulliStelling α d t *ᵥ y = r → y = x) ∧
      x ∈ krylov (M.casulliStelling α d t) r (Fintype.card C) ∧
      ∀ m, ∃! y, y ∈ krylov (M.casulliStelling α d t) r m ∧
        ∀ z ∈ krylov (M.casulliStelling α d t) r m,
          energy (M.casulliStelling α d t) (y - x) ≤ energy (M.casulliStelling α d t) (z - x) := by
  refine ⟨finrank_krylov_le _ r, fun m => krylov_mono _ r (Nat.le_succ m),
    fun m x hx => mulVec_mem_krylov_succ _ r m hx, ?_⟩
  have hPD := casulliStelling_posDef M α d t h
  obtain ⟨x, hx, hxK⟩ := solution_mem_krylov _ hPD.mulVec_injective r
  exact ⟨x, hx, fun y hy => hPD.mulVec_injective (hy.trans hx.symm), hxK,
    fun m => core_best_approx (energyCore _ hPD) (krylov _ r m) x⟩

/-- MC.2e Preconditioned Krylov subspaces. Given `CasulliStellingValid` and one fixed
invertible matrix `P`, the solution of `A x = r` lies in `K_N(P A, P r)`, and every
`K_m(P A, P r)` holds exactly one element with smallest `A`-energy error. The subspace may change. No iterative
algorithm or varying preconditioner is modeled. -/
theorem casulli_stelling_preconditioned_krylov_valid (M : FaceMesh C F) (α : ℝ) (d : C → ℝ)
    (t : F → ℝ) (P : Matrix C C ℝ) (r : C → ℝ) (h : CasulliStellingValid α d t) (hP : IsUnit P) :
    ∃ x : C → ℝ, M.casulliStelling α d t *ᵥ x = r ∧
      x ∈ krylov (P * M.casulliStelling α d t) (P *ᵥ r) (Fintype.card C) ∧
      ∀ m, ∃! y, y ∈ krylov (P * M.casulliStelling α d t) (P *ᵥ r) m ∧
        ∀ z ∈ krylov (P * M.casulliStelling α d t) (P *ᵥ r) m,
          energy (M.casulliStelling α d t) (y - x) ≤
            energy (M.casulliStelling α d t) (z - x) := by
  have hPD := casulliStelling_posDef M α d t h
  have hPinj : Function.Injective P.mulVec := Matrix.mulVec_injective_of_isUnit hP
  have hInj : Function.Injective (P * M.casulliStelling α d t).mulVec := by
    intro x y hxy
    have h1 : P *ᵥ (M.casulliStelling α d t *ᵥ x) = P *ᵥ (M.casulliStelling α d t *ᵥ y) := by
      simpa only [Matrix.mulVec_mulVec] using hxy
    exact hPD.mulVec_injective (hPinj h1)
  obtain ⟨x, hx, hxK⟩ := solution_mem_krylov _ hInj (P *ᵥ r)
  refine ⟨x, hPinj ?_, hxK, fun m => core_best_approx (energyCore _ hPD) (krylov _ _ m) x⟩
  simpa only [Matrix.mulVec_mulVec] using hx

/-- MC.2c For positive α and nonnegative storage slopes and transmissivities, `A` is positive
definite and induces a Hilbert space if each cell reaches positive storage through zero or more
faces of positive transmissivity. -/
theorem casulli_stelling_anchored_spd (M : FaceMesh C F) (α : ℝ) (d : C → ℝ) (t : F → ℝ)
    (h : AnchoredStorageValid M α d t) :
    (M.casulliStelling α d t).PosDef ∧ InducesHilbertSpace (M.casulliStelling α d t) := by
  have hPD : (M.casulliStelling α d t).PosDef := by
    refine casulliStelling_posDef_of_energy_pos M α d t fun x hx => ?_
    rw [dotProduct_casulliStelling]
    have hD : ∀ i ∈ (univ : Finset C), 0 ≤ d i * (x i * x i) := fun i _ =>
      mul_nonneg (h.hStorageNonneg i) (mul_self_nonneg _)
    have hT : ∀ f ∈ (univ : Finset F),
        0 ≤ t f * ((x (M.left f) - x (M.right f)) * (x (M.left f) - x (M.right f))) := fun f _ =>
      mul_nonneg (h.hTransNonneg f) (mul_self_nonneg _)
    have hD' := Finset.sum_nonneg hD
    have hT' := Finset.sum_nonneg hT
    have hαT := mul_nonneg h.hAlphaPos.le hT'
    refine lt_of_le_of_ne (add_nonneg hD' hαT) fun h0 => hx ?_
    have hD0 : ∑ i, d i * (x i * x i) = 0 := by linarith
    have hT0 : ∑ f, t f *
        ((x (M.left f) - x (M.right f)) * (x (M.left f) - x (M.right f))) = 0 := by
      have : α * ∑ f, t f *
        ((x (M.left f) - x (M.right f)) * (x (M.left f) - x (M.right f))) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h.hAlphaPos.ne'
    have hAdj : ∀ i j, M.WetAdj t i j → x i = x j := by
      rintro i j ⟨f, hf, hc⟩
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hT).mp hT0 f (Finset.mem_univ f)
      have h2 := mul_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hf.ne')
      rcases hc with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] at h2 <;> linarith
    funext i
    obtain ⟨j, hj, hij⟩ := h.hAnchored i
    have hEq : x i = x j := by
      clear hj
      induction hij with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hAdj _ _ hbc)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hD).mp hD0 j (Finset.mem_univ j)
    rw [hEq]
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hj.ne')
  exact ⟨hPD, posDef_inducesHilbertSpace _ hPD⟩

/-- MC.2d On a nonempty cell set with zero storage everywhere, the matrix fails positive
definiteness for any α and any transmissivities. -/
theorem zero_storage_not_posDef [Nonempty C] (M : FaceMesh C F) (α : ℝ) (t : F → ℝ) :
    ¬ (M.casulliStelling α (fun _ => 0) t).PosDef := by
  intro hPD
  have hne : (fun _ : C => (1 : ℝ)) ≠ 0 := fun h => by
    simpa using congrFun h (Classical.arbitrary C)
  have h := hPD.dotProduct_mulVec_pos hne
  rw [star_trivial, dotProduct_casulliStelling] at h
  simp at h

end FloodLeanMassConservationKrylov
