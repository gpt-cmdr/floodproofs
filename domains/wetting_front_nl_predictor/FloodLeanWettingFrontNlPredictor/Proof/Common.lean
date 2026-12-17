module

public import FloodLeanWettingFrontNlPredictor.Spec.WettingFrontNlPredictor

/-!
Proof plan — `Common` (shared rational folds, multi-knot PWL evaluation/inversion, and point-implicit lemmas)
Strategy: Prove every structural identity once in this file (Bram Cohen Principles 1 & 2:
Modularize & Memoize): rational fold bridges (`finSum`, `finAll`, `finAny`), exact multi-knot
piecewise-linear table continuity, monotonicity, `Rat`-to-`ℝ` embedding, and exact scalar
bracket-walk inversion (`ratPwlPhiInvAux_spec`); scalar point-implicit strict monotonicity and
surjectivity via `intermediate_value_Icc`; and canonical `nlJacobiStep` characterization and
order-reflection lemmas.
Lemmas: `ratCast_finSum` (proved) · `finAll_eq_true_iff` (proved) · `finAny_eq_true_iff` (proved) ·
  `ratCast_finSum_ite_ne` (proved) · `ratPwlEvalAux_eq_zero_of_le` (proved) ·
  `ratPwlPhiInvAux_gt_of_gt` (proved) · `ratPwlPhiInvAux_spec` (proved) ·
  `ratCast_ratPwlEvalAux` (proved) · `continuous_realPwlEvalAux` (proved) ·
  `monotone_realPwlEvalAux` (proved) · `pointImplicit_strictMono` (proved) ·
  `pointImplicit_surjective` (proved) · `pointImplicit_bijective` (proved) ·
  `nlJacobiStep_spec` (proved) · `nlJacobiStep_eq_of_eq` (proved) ·
  `nlJacobiStep_fixed_of_root` (proved)
Paired L2 probes: PENDING-L2 (see `Spec/Common.lean` Abstraction & Placeholder Ledger).
first_unjustified_step: Whether production FP64 multi-knot table inversion and fixed-conductance
inner-step assembly match the exact rational and real point-implicit operators within tolerance
(abstract inputs in `Spec/Common.lean`, PENDING-L2).
-/

@[expose] public section

open Finset Set

namespace FloodLeanWettingFrontNlPredictor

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

lemma finAny_eq_true_iff : ∀ {n : Nat} (p : Fin n → Bool),
    finAny p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => by simp [finAny]
  | n + 1, p => by
      simp only [finAny, Bool.or_eq_true, finAny_eq_true_iff]
      constructor
      · rintro (⟨j, hj⟩ | hlast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, hlast⟩
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun j hj => Or.inl ⟨j, hj⟩) i hi
        intro hlast
        exact Or.inr hlast

lemma ratCast_finSum_ite_ne {n : Nat} (i : Fin n) (f : Fin n → Rat) :
    ((finSum (fun j : Fin n => if j = i then (0 : Rat) else f j) : Rat) : ℝ) =
      ∑ j ∈ Finset.univ.erase i, ((f j : Rat) : ℝ) := by
  rw [ratCast_finSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, Rat.cast_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [hne]

/-! ### Exact `Rat` multi-knot PWL storage & bracket-walk inversion lemmas -/

lemma ratPwlSegsValid_nil : ratPwlSegsValid [] = true := rfl

lemma ratPwlSegsValid_cons (dz a : Rat) (rest : List (Rat × Rat)) :
    ratPwlSegsValid ((dz, a) :: rest) =
      (decide (0 < dz) && decide (0 ≤ a) && ratPwlSegsValid rest) := rfl

lemma ratPwlEvalAux_nil (z0 topA z : Rat) :
    ratPwlEvalAux z0 [] topA z = topA * max 0 (z - z0) := rfl

lemma ratPwlEvalAux_cons (z0 dz a : Rat) (rest : List (Rat × Rat)) (topA z : Rat) :
    ratPwlEvalAux z0 ((dz, a) :: rest) topA z =
      a * min dz (max 0 (z - z0)) + ratPwlEvalAux (z0 + dz) rest topA z := rfl

lemma ratPwlPhiInvAux_nil (z0 v0 topA Tii beta : Rat) :
    ratPwlPhiInvAux z0 v0 [] topA Tii beta =
      if beta ≤ v0 + Tii * z0 then
        (beta - v0) / Tii
      else
        z0 + (beta - (v0 + Tii * z0)) / (topA + Tii) := rfl

lemma ratPwlPhiInvAux_cons (z0 v0 dz a : Rat) (rest : List (Rat × Rat)) (topA Tii beta : Rat) :
    ratPwlPhiInvAux z0 v0 ((dz, a) :: rest) topA Tii beta =
      if beta ≤ v0 + Tii * z0 then
        (beta - v0) / Tii
      else if beta ≤ (v0 + a * dz) + Tii * (z0 + dz) then
        z0 + (beta - (v0 + Tii * z0)) / (a + Tii)
      else
        ratPwlPhiInvAux (z0 + dz) (v0 + a * dz) rest topA Tii beta := rfl

lemma ratPwlEvalAux_eq_zero_of_le :
    ∀ (segs : List (Rat × Rat)) (z0 topA z : Rat),
      ratPwlSegsValid segs = true → 0 ≤ topA → z ≤ z0 →
      ratPwlEvalAux z0 segs topA z = 0
  | [], z0, topA, z, _, _, hz => by
      unfold ratPwlEvalAux
      rw [max_eq_left (by linarith)]
      ring
  | (dz, a) :: rest, z0, topA, z, hval, htop, hz => by
      unfold ratPwlSegsValid at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      rcases hval with ⟨⟨hdz, _⟩, hrest⟩
      unfold ratPwlEvalAux
      rw [max_eq_left (by linarith : z - z0 ≤ 0)]
      rw [min_eq_right (le_of_lt hdz)]
      rw [ratPwlEvalAux_eq_zero_of_le rest (z0 + dz) topA z hrest htop (by linarith)]
      ring

lemma ratPwlPhiInvAux_gt_of_gt :
    ∀ (segs : List (Rat × Rat)) (z0 v0 topA Tii beta : Rat),
      ratPwlSegsValid segs = true → 0 ≤ topA → 0 < Tii →
      v0 + Tii * z0 < beta →
      z0 < ratPwlPhiInvAux z0 v0 segs topA Tii beta
  | [], z0, v0, topA, Tii, beta, _, htop, hT, hlt => by
      unfold ratPwlPhiInvAux
      simp only [not_le.mpr hlt, ↓reduceIte]
      have hden : 0 < topA + Tii := by linarith
      have hnum : 0 < beta - (v0 + Tii * z0) := by linarith
      have hq : 0 < (beta - (v0 + Tii * z0)) / (topA + Tii) := div_pos hnum hden
      linarith
  | (dz, a) :: rest, z0, v0, topA, Tii, beta, hval, htop, hT, hlt => by
      unfold ratPwlSegsValid at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      rcases hval with ⟨⟨hdz, ha⟩, hrest⟩
      unfold ratPwlPhiInvAux
      simp only [not_le.mpr hlt, ↓reduceIte]
      split_ifs with hbr
      · have hden : 0 < a + Tii := by linarith
        have hnum : 0 < beta - (v0 + Tii * z0) := by linarith
        have hq : 0 < (beta - (v0 + Tii * z0)) / (a + Tii) := div_pos hnum hden
        linarith
      · have hnext : (v0 + a * dz) + Tii * (z0 + dz) < beta := not_le.mp hbr
        have ih := ratPwlPhiInvAux_gt_of_gt rest (z0 + dz) (v0 + a * dz) topA Tii beta
          hrest htop hT hnext
        linarith

lemma ratPwlPhiInvAux_spec :
    ∀ (segs : List (Rat × Rat)) (z0 v0 topA Tii beta : Rat),
      ratPwlSegsValid segs = true → 0 ≤ topA → 0 < Tii →
      v0 + ratPwlEvalAux z0 segs topA (ratPwlPhiInvAux z0 v0 segs topA Tii beta) +
        Tii * ratPwlPhiInvAux z0 v0 segs topA Tii beta = beta
  | [], z0, v0, topA, Tii, beta, _, htop, hT => by
      unfold ratPwlPhiInvAux
      split_ifs with hle
      · set z := (beta - v0) / Tii
        have hzle : z ≤ z0 := by
          rw [div_le_iff₀ hT]
          linarith
        have heval : ratPwlEvalAux z0 [] topA z = 0 :=
          ratPwlEvalAux_eq_zero_of_le [] z0 topA z rfl htop hzle
        rw [heval]
        have hTne : Tii ≠ 0 := ne_of_gt hT
        have hmul : Tii * z = beta - v0 := mul_div_cancel₀ (beta - v0) hTne
        linarith
      · have hlt : v0 + Tii * z0 < beta := not_le.mp hle
        have hden : 0 < topA + Tii := by linarith
        set z := z0 + (beta - (v0 + Tii * z0)) / (topA + Tii)
        have hdiff : z - z0 = (beta - (v0 + Tii * z0)) / (topA + Tii) := by
          dsimp only [z]; ring
        have hdiff_nn : 0 ≤ z - z0 := by
          rw [hdiff]
          exact le_of_lt (div_pos (by linarith) hden)
        unfold ratPwlEvalAux
        rw [max_eq_right hdiff_nn]
        have hmul : (topA + Tii) * (z - z0) = beta - (v0 + Tii * z0) := by
          rw [hdiff]
          exact mul_div_cancel₀ _ (ne_of_gt hden)
        linarith
  | (dz, a) :: rest, z0, v0, topA, Tii, beta, hval, htop, hT => by
      have hval' := hval
      unfold ratPwlSegsValid at hval'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval'
      rcases hval' with ⟨⟨hdz, ha⟩, hrest⟩
      unfold ratPwlPhiInvAux
      split_ifs with h1 h2
      · set z := (beta - v0) / Tii
        have hzle : z ≤ z0 := by
          rw [div_le_iff₀ hT]
          linarith
        have heval : ratPwlEvalAux z0 ((dz, a) :: rest) topA z = 0 :=
          ratPwlEvalAux_eq_zero_of_le ((dz, a) :: rest) z0 topA z hval htop hzle
        rw [heval]
        have hmul : Tii * z = beta - v0 := mul_div_cancel₀ (beta - v0) (ne_of_gt hT)
        linarith
      · have hlt : v0 + Tii * z0 < beta := not_le.mp h1
        have hden : 0 < a + Tii := by linarith
        set z := z0 + (beta - (v0 + Tii * z0)) / (a + Tii)
        have hdiff : z - z0 = (beta - (v0 + Tii * z0)) / (a + Tii) := by
          dsimp only [z]; ring
        have hdiff_nn : 0 ≤ z - z0 := by
          rw [hdiff]
          exact le_of_lt (div_pos (by linarith) hden)
        have hdiff_le : z - z0 ≤ dz := by
          rw [hdiff, div_le_iff₀ hden]
          linarith
        have hrest_zero : ratPwlEvalAux (z0 + dz) rest topA z = 0 :=
          ratPwlEvalAux_eq_zero_of_le rest (z0 + dz) topA z hrest htop (by linarith)
        unfold ratPwlEvalAux
        rw [max_eq_right hdiff_nn, min_eq_right hdiff_le, hrest_zero]
        have hmul : (a + Tii) * (z - z0) = beta - (v0 + Tii * z0) := by
          rw [hdiff]
          exact mul_div_cancel₀ _ (ne_of_gt hden)
        linarith
      · have hnext : (v0 + a * dz) + Tii * (z0 + dz) < beta := not_le.mp h2
        set z := ratPwlPhiInvAux (z0 + dz) (v0 + a * dz) rest topA Tii beta
        have hzgt : z0 + dz < z :=
          ratPwlPhiInvAux_gt_of_gt rest (z0 + dz) (v0 + a * dz) topA Tii beta hrest htop hT hnext
        have hdiff_nn : 0 ≤ z - z0 := by linarith
        have hdz_le : dz ≤ z - z0 := by linarith
        have ih := ratPwlPhiInvAux_spec rest (z0 + dz) (v0 + a * dz) topA Tii beta hrest htop hT
        unfold ratPwlEvalAux
        rw [max_eq_right hdiff_nn, min_eq_left hdz_le]
        linarith

lemma ratPwlPhi_ratPwlPhiInv (tab : RatPwlTable) (Tii beta : Rat)
    (h : RatPwlPhiValid tab Tii) :
    ratPwlPhi tab Tii (ratPwlPhiInv tab Tii beta) = beta := by
  have hv := h.hTabValid
  unfold ratPwlValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hspec := ratPwlPhiInvAux_spec tab.segments tab.z0 0 tab.topArea Tii beta hv.1 hv.2 h.hTPos
  unfold ratPwlPhi ratPwlEval ratPwlPhiInv
  linarith

noncomputable section

/-! ### Real embedding, continuity & monotonicity of `realPwlEval` -/

lemma ratCast_ratPwlEvalAux :
    ∀ (segs : List (Rat × Rat)) (z0 topA z : Rat),
      ((ratPwlEvalAux z0 segs topA z : Rat) : ℝ) =
        realPwlEvalAux (z0 : ℝ) segs (topA : ℝ) (z : ℝ)
  | [], z0, topA, z => by
      simp [ratPwlEvalAux, realPwlEvalAux]
  | (dz, a) :: rest, z0, topA, z => by
      simp only [ratPwlEvalAux, realPwlEvalAux, Rat.cast_add, Rat.cast_mul, Rat.cast_min,
        Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
      rw [ratCast_ratPwlEvalAux rest (z0 + dz) topA z, Rat.cast_add]

lemma ratCast_ratPwlEval (tab : RatPwlTable) (z : Rat) :
    ((ratPwlEval tab z : Rat) : ℝ) = realPwlEval tab (z : ℝ) :=
  ratCast_ratPwlEvalAux tab.segments tab.z0 tab.topArea z

lemma continuous_realPwlEvalAux :
    ∀ (segs : List (Rat × Rat)) (z0 topA : ℝ),
      Continuous (realPwlEvalAux z0 segs topA)
  | [], z0, topA => by
      have hfn : realPwlEvalAux z0 [] topA = fun z : ℝ => topA * max 0 (z - z0) :=
        funext fun _ => rfl
      rw [hfn]
      exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
  | (dz, a) :: rest, z0, topA => by
      have hfn : realPwlEvalAux z0 ((dz, a) :: rest) topA =
          fun z : ℝ => (a : ℝ) * min (dz : ℝ) (max 0 (z - z0)) +
            realPwlEvalAux (z0 + (dz : ℝ)) rest topA z :=
        funext fun _ => rfl
      rw [hfn]
      have h1 : Continuous (fun z : ℝ => (a : ℝ) * min (dz : ℝ) (max 0 (z - z0))) :=
        continuous_const.mul
          (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const)))
      exact h1.add (continuous_realPwlEvalAux rest (z0 + (dz : ℝ)) topA)

lemma continuous_realPwlEval (tab : RatPwlTable) :
    Continuous (realPwlEval tab) :=
  continuous_realPwlEvalAux tab.segments (tab.z0 : ℝ) (tab.topArea : ℝ)

lemma monotone_realPwlEvalAux :
    ∀ (segs : List (Rat × Rat)) (z0 topA : ℝ),
      ratPwlSegsValid segs = true → 0 ≤ topA →
      Monotone (realPwlEvalAux z0 segs topA)
  | [], z0, topA, _, htop => by
      intro x y hxy
      unfold realPwlEvalAux
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) htop
  | (dz, a) :: rest, z0, topA, hval, htop => by
      unfold ratPwlSegsValid at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      rcases hval with ⟨⟨_, haQ⟩, hrest⟩
      have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haQ
      have hih := monotone_realPwlEvalAux rest (z0 + (dz : ℝ)) topA hrest htop
      intro x y hxy
      unfold realPwlEvalAux
      have h1 : (a : ℝ) * min (dz : ℝ) (max 0 (x - z0)) ≤
          (a : ℝ) * min (dz : ℝ) (max 0 (y - z0)) :=
        mul_le_mul_of_nonneg_left (min_le_min le_rfl (max_le_max le_rfl (by linarith))) haR
      exact add_le_add h1 (hih hxy)

lemma monotone_realPwlEval (tab : RatPwlTable) (h : ratPwlValid tab = true) :
    Monotone (realPwlEval tab) := by
  unfold ratPwlValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have htopR : (0 : ℝ) ≤ (tab.topArea : ℝ) := by exact_mod_cast h.2
  exact monotone_realPwlEvalAux tab.segments (tab.z0 : ℝ) (tab.topArea : ℝ) h.1 htopR

/-! ### Scalar point-implicit strict monotonicity, bijectivity & multi-cell `nlJacobiStep` lemmas -/

lemma pointImplicit_strictMono (V : ℝ → ℝ) (Tii : ℝ) (h : PointImplicitValid V Tii) :
    StrictMono (pointImplicitPhi V Tii) := by
  intro x y hxy
  unfold pointImplicitPhi
  rcases h.hStrictOrPos with hTPos | ⟨hVStrict, _⟩
  · have hV : V x ≤ V y := h.hMono (le_of_lt hxy)
    have hT : Tii * x < Tii * y := mul_lt_mul_of_pos_left hxy hTPos
    linarith
  · have hV : V x < V y := hVStrict hxy
    have hT : Tii * x ≤ Tii * y := mul_le_mul_of_nonneg_left (le_of_lt hxy) h.hTNonneg
    linarith

private lemma pointImplicit_surjective_of_pos (V : ℝ → ℝ) (Tii : ℝ)
    (hMono : Monotone V) (hCont : Continuous V) (hTPos : 0 < Tii) :
    Function.Surjective (pointImplicitPhi V Tii) := by
  intro β
  have hContPhi : Continuous (pointImplicitPhi V Tii) :=
    hCont.add (continuous_const.mul continuous_id)
  set a : ℝ := min 0 ((β - V 0) / Tii)
  set b : ℝ := max 0 ((β - V 0) / Tii)
  have ha0 : a ≤ 0 := min_le_left _ _
  have h0b : 0 ≤ b := le_max_left _ _
  have hab : a ≤ b := le_trans ha0 h0b
  have hfa : pointImplicitPhi V Tii a ≤ β := by
    unfold pointImplicitPhi
    have hVa : V a ≤ V 0 := hMono ha0
    have ha1 : a ≤ (β - V 0) / Tii := min_le_right _ _
    have hTa : Tii * a ≤ β - V 0 := by
      have := (le_div_iff₀' hTPos).mp ha1
      linarith
    linarith
  have hfb : β ≤ pointImplicitPhi V Tii b := by
    unfold pointImplicitPhi
    have hVb : V 0 ≤ V b := hMono h0b
    have hb1 : (β - V 0) / Tii ≤ b := le_max_right _ _
    have hTb : β - V 0 ≤ Tii * b := by
      have := (div_le_iff₀' hTPos).mp hb1
      linarith
    linarith
  have hmem : β ∈ Set.Icc (pointImplicitPhi V Tii a) (pointImplicitPhi V Tii b) := ⟨hfa, hfb⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab hContPhi.continuousOn hmem
  exact ⟨z, hz⟩

lemma pointImplicit_surjective (V : ℝ → ℝ) (Tii : ℝ) (h : PointImplicitValid V Tii) :
    Function.Surjective (pointImplicitPhi V Tii) := by
  rcases h.hStrictOrPos with hTPos | ⟨_, hVSurj⟩
  · exact pointImplicit_surjective_of_pos V Tii h.hMono h.hCont hTPos
  · by_cases hT0 : Tii = 0
    · intro β
      obtain ⟨z, hz⟩ := hVSurj β
      refine ⟨z, ?_⟩
      unfold pointImplicitPhi
      rw [hT0]
      linarith
    · exact pointImplicit_surjective_of_pos V Tii h.hMono h.hCont
        (lt_of_le_of_ne h.hTNonneg (Ne.symm hT0))

lemma pointImplicit_bijective (V : ℝ → ℝ) (Tii : ℝ) (h : PointImplicitValid V Tii) :
    Function.Bijective (pointImplicitPhi V Tii) :=
  ⟨(pointImplicit_strictMono V Tii h).injective, pointImplicit_surjective V Tii h⟩

lemma nlJacobiStep_spec {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (h : NlJacobiSystemValid V w) (i : Fin n) :
    pointImplicitPhi (V i) (diagCond w i) (nlJacobiStep V w b z i) =
      b i + offDiagFlux w z i := by
  unfold nlJacobiStep
  exact Function.rightInverse_invFun (pointImplicit_surjective _ _ (h.hPhiValid i)) _

lemma nlJacobiStep_eq_of_eq {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (h : NlJacobiSystemValid V w) (i : Fin n) (y : ℝ)
    (hy : pointImplicitPhi (V i) (diagCond w i) y = b i + offDiagFlux w z i) :
    y = nlJacobiStep V w b z i := by
  have hInj := (pointImplicit_strictMono _ _ (h.hPhiValid i)).injective
  apply hInj
  rw [hy, nlJacobiStep_spec V w b z h i]

lemma nlJacobiStep_le_of_phi_le {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (h : NlJacobiSystemValid V w) (i : Fin n) (y : ℝ)
    (hy : b i + offDiagFlux w z i ≤ pointImplicitPhi (V i) (diagCond w i) y) :
    nlJacobiStep V w b z i ≤ y := by
  have hSM := pointImplicit_strictMono _ _ (h.hPhiValid i)
  rw [← nlJacobiStep_spec V w b z h i] at hy
  exact hSM.le_iff_le.mp hy

lemma le_nlJacobiStep_of_phi_le {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (h : NlJacobiSystemValid V w) (i : Fin n) (y : ℝ)
    (hy : pointImplicitPhi (V i) (diagCond w i) y ≤ b i + offDiagFlux w z i) :
    y ≤ nlJacobiStep V w b z i := by
  have hSM := pointImplicit_strictMono _ _ (h.hPhiValid i)
  rw [← nlJacobiStep_spec V w b z h i] at hy
  exact hSM.le_iff_le.mp hy

lemma lt_nlJacobiStep_of_phi_lt {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b z : Fin n → ℝ) (h : NlJacobiSystemValid V w) (i : Fin n) (y : ℝ)
    (hy : pointImplicitPhi (V i) (diagCond w i) y < b i + offDiagFlux w z i) :
    y < nlJacobiStep V w b z i := by
  have hSM := pointImplicit_strictMono _ _ (h.hPhiValid i)
  rw [← nlJacobiStep_spec V w b z h i] at hy
  exact hSM.lt_iff_lt.mp hy

lemma nlJacobiStep_fixed_of_root {n : Nat} (V : Fin n → ℝ → ℝ) (w : Fin n → Fin n → ℝ)
    (b zStar : Fin n → ℝ) (h : NlJacobiSystemValid V w)
    (hRoot : IsCasulliRoot V w b zStar) :
    nlJacobiStep V w b zStar = zStar := by
  funext i
  symm
  apply nlJacobiStep_eq_of_eq V w b zStar h i (zStar i)
  have hr := hRoot i
  unfold casulliResidual at hr
  linarith

end

end FloodLeanWettingFrontNlPredictor
