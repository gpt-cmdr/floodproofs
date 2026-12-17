module

public import FloodLeanFenchelZeroSolveCert.Spec.Common
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Proof plan — `Common` (shared weighted-graph, calculus, Bregman, Fenchel, and rational lemmas)
Strategy: Prove every structural identity once in this file (Bram Cohen Principles 1 & 2:
Modularize & Memoize): discrete Green's identity `⟨B q, η⟩ = ⟨q, Δ η⟩` and all Laplacian energy /
Taylor / derivative / connectedness / Fiedler-coercivity consequences; piecewise `HasDerivAt`
gluing; Bregman non-negativity, strict positivity, and quadratic lower bounds via MVT; exact
Fenchel conjugate evaluation at a derivative point; convex subgradient inequality; and rational
fold bridges (`finSum`, `finAll`).
Lemmas: `ratCast_finSum` (proved) · `finAll_eq_true_iff` (proved) · `dot_edgeDiv_eq_edgeGrad` (proved) ·
  `dot_laplacian_eq_bilinear` (proved) · `laplacianEnergy_sub_expand` (proved) ·
  `laplacianEnergy_convex_identity` (proved) · `sum_laplacian_eq_zero` (proved) ·
  `hasDerivAt_half_laplacianEnergy_update` (proved) · `connected_ker_grad` (proved) ·
  `connected_fiedler_coercive` (proved) · `hasDerivAt_ite_le_all` (proved) ·
  `hasDerivAt_subgridPsi` (proved) · `bregman_nonneg_on` (proved) ·
  `bregman_pos_of_strict_at` (proved) · `bregman_ge_half_quad_on` (proved) ·
  `fenchelConj_eq_of_deriv` (proved) · `fenchelConj_subgridPsi` (proved) ·
  `convexOn_subgrad_ineq` (proved)
Paired L2 probes: PENDING-L2 (see `Spec/Common.lean` Abstraction & Placeholder Ledger).
first_unjustified_step: Whether real 2D solver face conductances stay fixed within an outer
iteration and whether FP64/GPU summation preserves exact real Green's identity within tolerance
(both abstract inputs in `Spec/Common.lean`, PENDING-L2).
-/

@[expose] public section

open Finset Set Filter Topology

namespace FloodLeanFenchelZeroSolveCert

/-! ### Rational fold bridges -/

lemma ratCast_finSum : ∀ {n : Nat} (f : Fin n → Rat),
    ((finSum f : Rat) : ℝ) = ∑ i : Fin n, ((f i : Rat) : ℝ)
  | 0, _ => by simp [finSum]
  | n + 1, f => by
      simp only [finSum, Rat.cast_add, Fin.sum_univ_castSucc]
      rw [ratCast_finSum]

lemma finAll_eq_true_iff : ∀ {n : Nat} (p : Fin n → Bool),
    finAll p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => by simp [finAll]
  | n + 1, p => by
      simp only [finAll, Bool.and_eq_true, finAll_eq_true_iff]
      constructor
      · rintro ⟨hinit, hlast⟩ i
        exact Fin.lastCases hlast (fun j => hinit j) i
      · intro h
        exact ⟨fun j => h j.castSucc, h (Fin.last n)⟩

noncomputable section

/-! ### Norm & inner-product helpers -/

lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t) ^ 2) (2 * f x * f') x := by
  have hm := hf.mul hf
  have hfn : (f * f) = fun t => (f t) ^ 2 := by funext t; simp [Pi.mul_apply, sq]
  rw [hfn] at hm
  have hder : f' * f x + f x * f' = 2 * f x * f' := by ring
  rwa [hder] at hm

lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : ℝ)))
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma normSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma cauchy_schwarz_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  by_cases hv : normSq v = 0
  · have hv0 : ∀ i, v i = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hv
      intro i
      exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
    have hdot0 : dot u v = 0 := Finset.sum_eq_zero fun i _ => by rw [hv0 i, mul_zero]
    rw [hdot0, hv]; norm_num
  · have hvpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
    let t : ℝ := dot u v / normSq v
    have h0 : 0 ≤ normSq (fun i => u i - t * v i) := normSq_nonneg _
    have hexp : normSq (fun i => u i - t * v i) =
        normSq u - 2 * t * dot u v + t ^ 2 * normSq v := by
      unfold normSq dot
      calc
        ∑ i : ι, (u i - t * v i) * (u i - t * v i)
            = ∑ i : ι, (u i * u i - 2 * t * (u i * v i) + t ^ 2 * (v i * v i)) :=
              Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : ι, u i * u i) - 2 * t * (∑ i : ι, u i * v i) +
              t ^ 2 * (∑ i : ι, v i * v i) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp] at h0
    have hmul : 0 ≤ (normSq u - 2 * t * dot u v + t ^ 2 * normSq v) * normSq v :=
      mul_nonneg h0 (le_of_lt hvpos)
    have hsimp : (normSq u - 2 * t * dot u v + t ^ 2 * normSq v) * normSq v =
        normSq u * normSq v - (dot u v) ^ 2 := by
      dsimp only [t]; field_simp [hv]; ring
    linarith

/-! ### Weighted graph Laplacian & discrete Green's identity -/

/-- Discrete Green's identity: `⟨B q, η⟩ = ⟨q, Δ η⟩`. -/
lemma dot_edgeDiv_eq_edgeGrad {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (q : E → ℝ) (η : ι → ℝ) :
    dot (edgeDiv G q) η = ∑ e : E, q e * edgeGrad G η e := by
  unfold dot edgeDiv edgeGrad
  calc
    ∑ i : ι, (∑ e : E, ((if G.src e = i then q e else 0) -
        (if G.dst e = i then q e else 0))) * η i
        = ∑ i : ι, ∑ e : E, ((if G.src e = i then q e * η i else 0) -
            (if G.dst e = i then q e * η i else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
    _ = ∑ e : E, ∑ i : ι, ((if G.src e = i then q e * η i else 0) -
          (if G.dst e = i then q e * η i else 0)) := Finset.sum_comm
    _ = ∑ e : E, q e * (η (G.src e) - η (G.dst e)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
          ring

lemma dot_laplacian_eq_bilinear {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (u v : ι → ℝ) :
    dot (laplacian G u) v = ∑ e : E, G.C e * edgeGrad G u e * edgeGrad G v e := by
  unfold laplacian
  rw [dot_edgeDiv_eq_edgeGrad]

lemma dot_laplacian_self {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (η : ι → ℝ) :
    dot (laplacian G η) η = laplacianEnergy G η := by
  rw [dot_laplacian_eq_bilinear]
  unfold laplacianEnergy
  refine Finset.sum_congr rfl fun e _ => by ring

lemma laplacianEnergy_nonneg {ι E : Type*} [Fintype E]
    (G : WeightedGraph ι E) (hC : ∀ e, 0 ≤ G.C e) (η : ι → ℝ) :
    0 ≤ laplacianEnergy G η :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hC e) (sq_nonneg _)

/-- Exact second-order Taylor expansion of the Laplacian quadratic energy. -/
lemma laplacianEnergy_sub_expand {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (η η₀ : ι → ℝ) :
    (1 / 2) * laplacianEnergy G η - (1 / 2) * laplacianEnergy G η₀ =
      dot (laplacian G η₀) (fun i => η i - η₀ i) +
      (1 / 2) * laplacianEnergy G (fun i => η i - η₀ i) := by
  rw [dot_laplacian_eq_bilinear]
  unfold laplacianEnergy edgeGrad
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Exact convexity identity for the Laplacian quadratic energy when `a + c = 1`. -/
lemma laplacianEnergy_convex_identity {ι E : Type*} [Fintype E]
    (G : WeightedGraph ι E) (x y : ι → ℝ) {a c : ℝ} (hac : a + c = 1) :
    a * ((1 / 2) * laplacianEnergy G x) + c * ((1 / 2) * laplacianEnergy G y) -
      (1 / 2) * laplacianEnergy G (fun i => a * x i + c * y i) =
      (a * c / 2) * laplacianEnergy G (fun i => x i - y i) := by
  have h1 : a - a ^ 2 = a * c := by
    have hc : c = 1 - a := by linarith
    rw [hc]; ring
  have h2 : c - c ^ 2 = a * c := by
    have ha : a = 1 - c := by linarith
    rw [ha]; ring
  unfold laplacianEnergy edgeGrad
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hsq :
      a * ((1 / 2) * (G.C e * (x (G.src e) - x (G.dst e)) ^ 2)) +
      c * ((1 / 2) * (G.C e * (y (G.src e) - y (G.dst e)) ^ 2)) -
      (1 / 2) * (G.C e * ((a * x (G.src e) + c * y (G.src e)) -
        (a * x (G.dst e) + c * y (G.dst e))) ^ 2) =
      (1 / 2) * G.C e *
        ((a - a ^ 2) * (x (G.src e) - x (G.dst e)) ^ 2 -
          2 * (a * c) * (x (G.src e) - x (G.dst e)) * (y (G.src e) - y (G.dst e)) +
          (c - c ^ 2) * (y (G.src e) - y (G.dst e)) ^ 2) := by ring
  rw [hsq, h1, h2]
  ring

/-- Pure-Neumann mass conservation: `∑_i (L_C η)_i = 0`. -/
lemma sum_laplacian_eq_zero {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (η : ι → ℝ) :
    ∑ i : ι, laplacian G η i = 0 := by
  have h1 : ∑ i : ι, laplacian G η i = dot (laplacian G η) (fun _ => 1) := by
    unfold dot; simp
  rw [h1, dot_laplacian_eq_bilinear]
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold edgeGrad; ring

lemma edgeGrad_shift_const {ι E : Type*} (G : WeightedGraph ι E) (η : ι → ℝ) (c : ℝ) (e : E) :
    edgeGrad G (fun i => η i + c) e = edgeGrad G η e := by
  unfold edgeGrad; ring

lemma laplacian_shift_const {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (η : ι → ℝ) (c : ℝ) (i : ι) :
    laplacian G (fun j => η j + c) i = laplacian G η i := by
  unfold laplacian edgeDiv
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  rw [edgeGrad_shift_const]

lemma laplacianEnergy_shift_const {ι E : Type*} [Fintype E]
    (G : WeightedGraph ι E) (η : ι → ℝ) (c : ℝ) :
    laplacianEnergy G (fun j => η j + c) = laplacianEnergy G η := by
  unfold laplacianEnergy
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeGrad_shift_const]

lemma laplacian_sub {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (u v : ι → ℝ) (i : ι) :
    laplacian G u i - laplacian G v i = laplacian G (fun j => u j - v j) i := by
  unfold laplacian edgeDiv edgeGrad
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- Partial derivative of `(1/2) ηᵀ L_C η` along coordinate `i` equals `(L_C η)_i`. -/
lemma hasDerivAt_half_laplacianEnergy_update {ι E : Type*} [Fintype E] [DecidableEq ι]
    (G : WeightedGraph ι E) (η : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => (1 / 2) * laplacianEnergy G (Function.update η i t))
      (laplacian G η i) (η i) := by
  have hsum_fn : (fun t : ℝ => (1 / 2) * laplacianEnergy G (Function.update η i t)) =
      fun t : ℝ => ∑ e : E, (1 / 2) * (G.C e * (edgeGrad G (Function.update η i t) e) ^ 2) := by
    funext t; unfold laplacianEnergy; rw [Finset.mul_sum]
  rw [hsum_fn]
  have hterm : ∀ e : E,
      HasDerivAt
        (fun t : ℝ => (1 / 2) * (G.C e * (edgeGrad G (Function.update η i t) e) ^ 2))
        ((if G.src e = i then G.C e * edgeGrad G η e else 0) -
          (if G.dst e = i then G.C e * edgeGrad G η e else 0)) (η i) := by
    intro e
    let s : ℝ := (if G.src e = i then 1 else 0) - (if G.dst e = i then 1 else 0)
    have hlin : (fun t : ℝ => edgeGrad G (Function.update η i t) e) =
        fun t : ℝ => edgeGrad G η e + s * (t - η i) := by
      funext t
      unfold edgeGrad
      simp only [Function.update_apply, s]
      by_cases hs : G.src e = i <;> by_cases hd : G.dst e = i <;> simp [hs, hd]
    have hd_grad : HasDerivAt (fun t : ℝ => edgeGrad G (Function.update η i t) e) s (η i) := by
      rw [hlin]
      have h1 : HasDerivAt (fun t : ℝ => t - η i) 1 (η i) := (hasDerivAt_id (η i)).sub_const (η i)
      have h2 := h1.const_mul s
      have h3 := h2.const_add (edgeGrad G η e)
      simpa using h3
    have hd_sq := ((hasDerivAt_sq_comp hd_grad).const_mul (G.C e)).const_mul (1 / 2)
    have hval : edgeGrad G (Function.update η i (η i)) e = edgeGrad G η e := by
      simp [Function.update_eq_self]
    have hder :
        (1 / 2) * (G.C e * (2 * edgeGrad G (Function.update η i (η i)) e * s)) =
        (if G.src e = i then G.C e * edgeGrad G η e else 0) -
          (if G.dst e = i then G.C e * edgeGrad G η e else 0) := by
      rw [hval]
      dsimp only [s]
      by_cases hs : G.src e = i <;> by_cases hd : G.dst e = i <;> simp [hs, hd] <;> ring
    rwa [hder] at hd_sq
  have htot := HasDerivAt.fun_sum (u := Finset.univ) fun e _ => hterm e
  simpa [laplacian, edgeDiv] using htot

/-! ### Connectedness & Fiedler coercivity on zero-mean subspace -/

lemma connected_ker_grad {ι E : Type*} [Fintype E]
    (G : WeightedGraph ι E) (hCPos : ∀ e, 0 < G.C e) (hConn : GraphConnected G)
    (x : ι → ℝ) (hZero : laplacianEnergy G x = 0) :
    ∀ i j : ι, x i = x j := by
  have hEdgeZero : ∀ e : E, edgeGrad G x e = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e _ => mul_nonneg (le_of_lt (hCPos e)) (sq_nonneg (edgeGrad G x e)))).mp hZero
    intro e
    have he := hall e (Finset.mem_univ e)
    rcases mul_eq_zero.mp he with hC0 | hsq0
    · exact absurd hC0 (ne_of_gt (hCPos e))
    · exact sq_eq_zero_iff.mp hsq0
  intro i j
  induction hConn i j with
  | refl => rfl
  | tail _ hadj ih =>
    rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hge := hEdgeZero e
      unfold edgeGrad at hge
      rw [h1, h2] at hge
      linarith
    · have hge := hEdgeZero e
      unfold edgeGrad at hge
      rw [h1, h2] at hge
      linarith

/-- Fiedler coercivity on the zero-mean subspace `W₀ = {w | ∑ w_i = 0}` for any nonempty
connected graph with positive conductances. -/
lemma connected_fiedler_coercive {ι E : Type*} [Fintype ι] [Fintype E]
    (G : WeightedGraph ι E) (hNe : Nonempty ι) (hCPos : ∀ e, 0 < G.C e)
    (hConn : GraphConnected G) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ w : ι → ℝ, ∑ i : ι, w i = 0 → lam * normSq w ≤ (1 / 2) * laplacianEnergy G w := by
  let S : Set (ι → ℝ) := {w | (∑ i : ι, w i = 0) ∧ normSq w = 1}
  let Q : (ι → ℝ) → ℝ := fun w => (1 / 2) * laplacianEnergy G w
  have hQCont : Continuous Q := by
    refine continuous_const.mul (continuous_finset_sum' Finset.univ _ fun e _ => ?_)
    exact continuous_const.mul
      (((continuous_apply (G.src e)).sub (continuous_apply (G.dst e))).pow 2)
  have hQScale : ∀ (w : ι → ℝ) (r : ℝ), r ≠ 0 →
      Q (fun i => w i / r) = Q w / r ^ 2 := by
    intro w r hr
    dsimp only [Q]
    unfold laplacianEnergy edgeGrad
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp [hr]
  by_cases hSNe : S.Nonempty
  · have hSClosed : IsClosed S := by
      have h1 : IsClosed {w : ι → ℝ | ∑ i : ι, w i = 0} :=
        isClosed_eq (continuous_finset_sum' Finset.univ _ fun i _ => continuous_apply i)
          continuous_const
      have h2 : IsClosed {w : ι → ℝ | normSq w = 1} :=
        isClosed_eq (continuous_finset_sum' Finset.univ _ fun i _ =>
          (continuous_apply i).mul (continuous_apply i)) continuous_const
      exact h1.inter h2
    have hSSub : S ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1) := by
      intro w hw i _
      have hle : w i * w i ≤ normSq w :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
      rw [hw.2] at hle
      constructor <;> nlinarith
    have hSComp : IsCompact S :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hSClosed hSSub
    obtain ⟨w₀, hw₀S, hw₀Min⟩ := hSComp.exists_isMinOn hSNe hQCont.continuousOn
    refine ⟨Q w₀, ?_, ?_⟩
    · have hQnn : 0 ≤ Q w₀ :=
        mul_nonneg (by norm_num) (laplacianEnergy_nonneg G (fun e => le_of_lt (hCPos e)) w₀)
      refine lt_of_le_of_ne hQnn ?_
      intro hQ0
      have hE0 : laplacianEnergy G w₀ = 0 := by dsimp only [Q] at hQ0; linarith
      have hConst := connected_ker_grad G hCPos hConn w₀ hE0
      obtain ⟨i₀⟩ := hNe
      have hsum : ∑ i : ι, w₀ i = (Fintype.card ι : ℝ) * w₀ i₀ := by
        calc
          ∑ i : ι, w₀ i = ∑ _ : ι, w₀ i₀ := Finset.sum_congr rfl fun i _ => hConst i i₀
          _ = (Fintype.card ι : ℝ) * w₀ i₀ := by simp
      have hCardPos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
        have : Nonempty ι := ⟨i₀⟩
        exact Nat.cast_pos.mpr Fintype.card_pos
      have hw₀0 : w₀ i₀ = 0 := by
        have h0 : (Fintype.card ι : ℝ) * w₀ i₀ = 0 := by linarith [hw₀S.1]
        rcases mul_eq_zero.mp h0 with hc | hv
        · exact absurd hc (ne_of_gt hCardPos)
        · exact hv
      have hns : normSq w₀ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hConst i i₀, hw₀0, mul_zero]
      linarith [hw₀S.2]
    · intro w hwSum
      by_cases hns : normSq w = 0
      · rw [hns, mul_zero]
        exact mul_nonneg (by norm_num) (laplacianEnergy_nonneg G (fun e => le_of_lt (hCPos e)) w)
      · have hnsPos : 0 < normSq w := lt_of_le_of_ne (normSq_nonneg w) (Ne.symm hns)
        let r : ℝ := Real.sqrt (normSq w)
        have hrPos : 0 < r := Real.sqrt_pos.mpr hnsPos
        have hrNe : r ≠ 0 := ne_of_gt hrPos
        have hrSq : r ^ 2 = normSq w := Real.sq_sqrt (le_of_lt hnsPos)
        let u : ι → ℝ := fun i => w i / r
        have huS : u ∈ S := by
          refine ⟨?_, ?_⟩
          · dsimp only [u]; rw [← Finset.sum_div, hwSum, zero_div]
          · unfold normSq dot
            dsimp only [u]
            have h1 : ∑ i : ι, (w i / r) * (w i / r) = (∑ i : ι, w i * w i) / r ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [h1, hrSq]
            exact div_self hns
        have hle : Q w₀ ≤ Q u := hw₀Min huS
        rw [show Q u = Q w / normSq w by rw [← hrSq]; exact hQScale w r hrNe] at hle
        exact (le_div_iff₀ hnsPos).mp hle
  · refine ⟨1, by norm_num, fun w hwSum => ?_⟩
    by_cases hns : normSq w = 0
    · rw [hns, mul_zero]
      exact mul_nonneg (by norm_num) (laplacianEnergy_nonneg G (fun e => le_of_lt (hCPos e)) w)
    · exfalso
      have hnsPos : 0 < normSq w := lt_of_le_of_ne (normSq_nonneg w) (Ne.symm hns)
      let r : ℝ := Real.sqrt (normSq w)
      have hrSq : r ^ 2 = normSq w := Real.sq_sqrt (le_of_lt hnsPos)
      refine hSNe ⟨fun i => w i / r, ?_, ?_⟩
      · rw [← Finset.sum_div, hwSum, zero_div]
      · unfold normSq dot
        have h1 : ∑ i : ι, (w i / r) * (w i / r) = (∑ i : ι, w i * w i) / r ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hrSq]
        exact div_self hns

/-! ### Piecewise `HasDerivAt`, Bregman divergence, Fenchel conjugate, and convex subgradient -/

/-- Gluing lemma for a piecewise `C¹` function joined at knot `k` with matching value and
derivative. Reused for both `subgridPsi` and the Control `C4` potential `c4StrictPotential`. -/
lemma hasDerivAt_ite_le_all {g h g' h' : ℝ → ℝ} {k : ℝ}
    (heq : g k = h k) (hd : g' k = h' k)
    (hg : ∀ x ≤ k, HasDerivAt g (g' x) x)
    (hh : ∀ x ≥ k, HasDerivAt h (h' x) x) :
    ∀ x : ℝ, HasDerivAt (fun t : ℝ => if t ≤ k then g t else h t)
      (if x ≤ k then g' x else h' x) x := by
  intro x
  rcases lt_trichotomy x k with hlt | hxk | hgt
  · rw [ite_eq_left (le_of_lt hlt)]
    refine (hg x (le_of_lt hlt)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact ite_eq_left (le_of_lt ht)
  · subst hxk
    rw [ite_eq_left le_rfl, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have h1 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hg x le_rfl))) hc
    have h2 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (hh x le_rfl))) hc
    filter_upwards [h1, h2] with t ht1 ht2
    by_cases hle : t ≤ x
    · simpa [hle] using ht1
    · simpa [hle, heq, hd] using ht2
  · rw [ite_eq_right (not_le_of_gt hgt)]
    refine (hh x (le_of_lt hgt)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    exact ite_eq_right (not_le_of_gt ht)

lemma hasDerivAt_subgridPsi (A z x : ℝ) :
    HasDerivAt (subgridPsi A z) (subgridV A z x) x := by
  have hfn : subgridPsi A z = fun t => if t ≤ z then (0 : ℝ) else (A * (t - z) ^ 2) / 2 := by
    funext t
    unfold subgridPsi
    by_cases h : t ≤ z
    · rw [ite_eq_left h, max_eq_left (by linarith)]; ring
    · rw [ite_eq_right h, max_eq_right (by linarith)]
  have hdv : subgridV A z x = if x ≤ z then (0 : ℝ) else A * (x - z) := by
    unfold subgridV
    by_cases h : x ≤ z
    · rw [ite_eq_left h, max_eq_left (by linarith)]; ring
    · rw [ite_eq_right h, max_eq_right (by linarith)]
  rw [hfn, hdv]
  refine hasDerivAt_ite_le_all (g := fun _ => (0 : ℝ)) (h := fun t => (A * (t - z) ^ 2) / 2)
    (g' := fun _ => (0 : ℝ)) (h' := fun t => A * (t - z)) (by ring) (by ring)
    (fun t _ => hasDerivAt_const t (0 : ℝ)) (fun t _ => ?_) x
  have h1 := ((hasDerivAt_sq_comp ((hasDerivAt_id t).sub_const z)).const_mul A).div_const 2
  have hder : A * (2 * (id t - z) * 1) / 2 = A * (t - z) := by simp; ring
  rwa [hder] at h1

/-- First-order Bregman excess is non-negative on any interval where `v = ψ'` is monotone
non-decreasing (requiring NO convexity of `v`). -/
lemma bregman_nonneg_on {ψ v : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hDeriv : ∀ t, HasDerivAt ψ (v t) t)
    (hMono : MonotoneOn v s)
    (hSub : Set.Icc (min x y) (max x y) ⊆ s) :
    0 ≤ bregman ψ v y x := by
  have hCont : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt
  unfold bregman
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hxy : min x y = x ∧ max x y = y := ⟨min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)⟩
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope ψ v hlt hCont.continuousOn (fun t _ => hDeriv t)
    have hxmem : x ∈ s := hSub (by rw [hxy.1, hxy.2]; exact ⟨le_rfl, le_of_lt hlt⟩)
    have hcmem : c ∈ s := hSub (by rw [hxy.1, hxy.2]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
    have hle : v x ≤ v c := hMono hxmem hcmem (le_of_lt hc.1)
    rw [hslope] at hle
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hle
    linarith
  · ring_nf; exact le_rfl
  · have hxy : min x y = y ∧ max x y = x := ⟨min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)⟩
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope ψ v hgt hCont.continuousOn (fun t _ => hDeriv t)
    have hxmem : x ∈ s := hSub (by rw [hxy.1, hxy.2]; exact ⟨le_of_lt hgt, le_rfl⟩)
    have hcmem : c ∈ s := hSub (by rw [hxy.1, hxy.2]; exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩)
    have hle : v c ≤ v x := hMono hcmem hxmem (le_of_lt hc.2)
    rw [hslope] at hle
    have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hle
    linarith

lemma bregman_nonneg {ψ v : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt ψ (v t) t) (hMono : Monotone v) (y x : ℝ) :
    0 ≤ bregman ψ v y x :=
  bregman_nonneg_on hDeriv (hMono.monotoneOn Set.univ) (Set.subset_univ _)

/-- Strict positivity of Bregman excess when `v = ψ'` is strictly separated at `x`. -/
lemma bregman_pos_of_strict_at {ψ v : ℝ → ℝ} {x y : ℝ}
    (hDeriv : ∀ t, HasDerivAt ψ (v t) t)
    (hBelow : ∀ c < x, v c < v x)
    (hAbove : ∀ c > x, v x < v c)
    (hne : y ≠ x) :
    0 < bregman ψ v y x := by
  have hCont : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt
  unfold bregman
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope ψ v hlt hCont.continuousOn (fun t _ => hDeriv t)
    have hvc : v c < v x := hBelow c hc.2
    rw [hslope] at hvc
    have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hvc
    linarith
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope ψ v hgt hCont.continuousOn (fun t _ => hDeriv t)
    have hvc : v x < v c := hAbove c hc.1
    rw [hslope] at hvc
    have hmul := (lt_div_iff₀ (sub_pos.mpr hgt)).mp hvc
    linarith

lemma bregman_pos_of_strictMono {ψ v : ℝ → ℝ}
    (hDeriv : ∀ t, HasDerivAt ψ (v t) t) (hStrict : StrictMono v) {x y : ℝ} (hne : y ≠ x) :
    0 < bregman ψ v y x :=
  bregman_pos_of_strict_at hDeriv (fun _ hc => hStrict hc) (fun _ hc => hStrict hc) hne

/-- Quadratic lower bound `D_ψ(y, x) ≥ (m / 2) (y - x)²` on `[z, ∞)` via the shifted potential
`ψ̃(t) = ψ(t) - (m / 2) t²`. -/
lemma bregman_ge_half_quad_on {ψ v : ℝ → ℝ} {z m x y : ℝ}
    (hDeriv : ∀ t, HasDerivAt ψ (v t) t)
    (hSlope : ∀ t₁ t₂ : ℝ, z ≤ t₁ → t₁ ≤ t₂ → m * (t₂ - t₁) ≤ v t₂ - v t₁)
    (hx : z ≤ x) (hy : z ≤ y) :
    (m / 2) * (y - x) ^ 2 ≤ bregman ψ v y x := by
  let ψ' : ℝ → ℝ := fun t => ψ t - (m / 2) * t ^ 2
  let v' : ℝ → ℝ := fun t => v t - m * t
  have hDeriv' : ∀ t, HasDerivAt ψ' (v' t) t := by
    intro t
    have hq' : HasDerivAt (fun u : ℝ => (m / 2) * u ^ 2) (m * t) t := by
      have hm := (hasDerivAt_sq_comp (hasDerivAt_id t)).const_mul (m / 2)
      have hder : (m / 2) * (2 * id t * 1) = m * t := by simp; ring
      rwa [hder] at hm
    exact (hDeriv t).sub hq'
  have hMono' : MonotoneOn v' (Set.Ici z) := by
    intro t₁ ht₁ t₂ ht₂ hle
    dsimp only [v']
    linarith [hSlope t₁ t₂ ht₁ hle]
  have hSub : Set.Icc (min x y) (max x y) ⊆ Set.Ici z := by
    intro t ht
    exact le_trans (le_min hx hy) ht.1
  have hnn := bregman_nonneg_on hDeriv' hMono' hSub
  have hid : bregman ψ' v' y x = bregman ψ v y x - (m / 2) * (y - x) ^ 2 := by
    unfold bregman; dsimp only [ψ', v']; ring
  linarith

/-- Exact Legendre–Fenchel conjugate evaluation when `v u₀ = s` for monotone `v = ψ'`. -/
lemma fenchelConj_eq_of_deriv {ψ v : ℝ → ℝ} {u₀ s : ℝ}
    (hDeriv : ∀ t, HasDerivAt ψ (v t) t) (hMono : Monotone v) (hu₀ : v u₀ = s) :
    BddAbove (Set.range fun u : ℝ => s * u - ψ u) ∧
      fenchelConj ψ s = s * u₀ - ψ u₀ := by
  have hub : ∀ u : ℝ, s * u - ψ u ≤ s * u₀ - ψ u₀ := by
    intro u
    have hbr := bregman_nonneg hDeriv hMono u u₀
    unfold bregman at hbr
    rw [hu₀] at hbr
    linarith
  have hBdd : BddAbove (Set.range fun u : ℝ => s * u - ψ u) :=
    ⟨s * u₀ - ψ u₀, by rintro _ ⟨u, rfl⟩; exact hub u⟩
  refine ⟨hBdd, ?_⟩
  unfold fenchelConj
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨s * u₀ - ψ u₀, ⟨u₀, rfl⟩⟩ (by rintro _ ⟨u, rfl⟩; exact hub u)
  · exact le_csSup hBdd ⟨u₀, rfl⟩

/-- Exact Fenchel conjugate of the piecewise-linear subgrid potential `subgridPsi A z` for
`A > 0` and `s ≥ 0`: `Ψ*(s) = s * z + s² / (2 * A)`. -/
lemma fenchelConj_subgridPsi {A z s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    BddAbove (Set.range fun u : ℝ => s * u - subgridPsi A z u) ∧
      fenchelConj (subgridPsi A z) s = s * z + s ^ 2 / (2 * A) := by
  have hMono : Monotone (subgridV A z) := by
    intro x y hxy
    unfold subgridV
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (le_of_lt hA)
  let u₀ : ℝ := z + s / A
  have hu₀_ge : 0 ≤ s / A := div_nonneg hs (le_of_lt hA)
  have hv : subgridV A z u₀ = s := by
    unfold subgridV
    dsimp only [u₀]
    rw [show z + s / A - z = s / A by ring, max_eq_right hu₀_ge]
    field_simp [ne_of_gt hA]
  obtain ⟨hBdd, hEq⟩ := fenchelConj_eq_of_deriv (hasDerivAt_subgridPsi A z) hMono hv
  refine ⟨hBdd, ?_⟩
  rw [hEq]
  unfold subgridPsi
  dsimp only [u₀]
  rw [show z + s / A - z = s / A by ring, max_eq_right hu₀_ge]
  field_simp [ne_of_gt hA]
  ring

/-- First-order supporting-hyperplane inequality for a convex differentiable real function
(used in `FC.4`). -/
lemma convexOn_subgrad_ineq {v : ℝ → ℝ} {x d : ℝ}
    (hConv : ConvexOn ℝ Set.univ v) (hDeriv : HasDerivAt v d x) (y : ℝ) :
    v x + d * (y - x) ≤ v y := by
  by_cases hyx : y = x
  · subst hyx; ring_nf; exact le_rfl
  · let h : ℝ → ℝ := fun t => v (x + t * (y - x))
    have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
      simpa using h1
    have hDerivAt : HasDerivAt v d ((fun t : ℝ => x + t * (y - x)) 0) := by
      simpa using hDeriv
    have hDeriv0 : HasDerivAt h (d * (y - x)) 0 :=
      HasDerivAt.comp (0 : ℝ) hDerivAt hlin
    have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hDeriv0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) =>
        show t ∈ ({0} : Set ℝ)ᶜ from ne_of_gt ht))
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun t ⟨ht1, ht0⟩ => ⟨ht0, ht1⟩⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (h (0 + t) - h 0) ≤ v y - v x := by
      filter_upwards [hIoo] with t ht
      have h1mt : 0 ≤ 1 - t := by linarith [ht.2]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have hconv_t := hConv.2 (Set.mem_univ x) (Set.mem_univ y) h1mt ht0 (by ring)
      have hpt : (1 - t) • x + t • y = x + t * (y - x) := by
        simp only [smul_eq_mul]; ring
      rw [hpt] at hconv_t
      simp only [smul_eq_mul, h, zero_add, zero_mul, add_zero] at hconv_t ⊢
      have hdiff : v (x + t * (y - x)) - v x ≤ t * (v y - v x) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht0)
      have hcancel : t⁻¹ * (t * (v y - v x)) = v y - v x := by
        field_simp [ne_of_gt ht.1]
      linarith
    have hlim := le_of_tendsto htend hev
    linarith

end

end FloodLeanFenchelZeroSolveCert
