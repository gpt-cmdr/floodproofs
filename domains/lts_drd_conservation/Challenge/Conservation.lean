module

public import FloodLeanLtsDrdConservation.Spec.Lts
public import FloodLeanLtsDrdConservation.Spec.Redistribution

/-!
# Reference derivation on dyadic clocks and overlapping neighborhoods

This root imports only the two specification modules.

Strategy: Group ticks by cell interval and compare both face readings with the base sum.
Use incidence cancellation and count one event per interval. Factor the redistribution
action through the overlap transpose. Cancel exchanges in pairs and evaluate the two-cell cases.
Blueprint (proved): blocks → bookedExact, eventCount → T1, T2.
Cover → partition, storagePos → rowBalance, factorAction → T3 → T4, T5, T6.
first_unjustified_step: mapping any compiled scheduler or dry-state policy to these inputs.
Extreme step and sliver checks in falsify/controls.py exercise model inputs only.
-/

@[expose] public section
noncomputable section

namespace FloodLeanLtsDrdConservation

private theorem periodPos (l : ℕ) : 0 < period l :=
  pow_pos (by decide : 0 < (2 : ℕ)) _

private theorem periodSplit {l t : ℕ} (h : l ≤ t) :
    period t = period l * period (t - l) := by
  unfold period
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem blocks {R : Type} [AddCommMonoid R] (s n : ℕ) (f : ℕ → R) :
    (∑ m ∈ Finset.range (s * n), f m) =
      ∑ b ∈ Finset.range n, ∑ k ∈ Finset.range s, f (s * b + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Alignment lets a fine cell sample its face just once in each cell interval. -/
private theorem bookedExact {l r top : ℕ} (lr : l ≤ r) (rt : r ≤ top)
    (dt : ℝ) (q : ℕ → ℝ) : booked top dt l r q = integral top dt r q := by
  unfold booked integral
  rw [periodSplit (lr.trans rt), blocks, blocks (period l) (period (top - l))
    (fun m => dt * held r q m)]
  apply Finset.sum_congr rfl
  intro b _
  have pos := periodPos l
  have fixed (k : ℕ) (hk : k ∈ Finset.range (period l)) :
      held r q (period l * b + k) = q (b / period (r - l)) := by
    unfold held
    rw [periodSplit lr, ← Nat.div_div_eq_div_mul, Nat.mul_add_div pos,
      Nat.div_eq_of_lt (Finset.mem_range.mp hk), add_zero]
  have total : (∑ k ∈ Finset.range (period l), dt * held r q (period l * b + k)) =
      (period l : ℝ) * (dt * q (b / period (r - l))) := by
    calc
      _ = ∑ _k ∈ Finset.range (period l), dt * q (b / period (r - l)) :=
        Finset.sum_congr rfl fun k hk => congrArg (dt * ·) (fixed k hk)
      _ = _ := by simp [nsmul_eq_mul]
  rw [total, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
  · rw [pulse, fixed 0 (Finset.mem_range.mpr pos), Nat.mul_add_mod, Nat.zero_mod,
      ite_eq_left rfl, mul_assoc]
  · intro k hk ne
    rw [pulse, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hk), ite_eq_right ne]

private theorem eventCount {l top : ℕ} (h : l ≤ top) :
    updates top l = 2 ^ (top - l) := by
  unfold updates
  rw [periodSplit h, blocks]
  have one (b : ℕ) : (∑ k ∈ Finset.range (period l),
      if (period l * b + k) % period l = 0 then 1 else 0) = (1 : ℕ) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (periodPos l))]
    · simp
    · intro k hk ne
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hk), ite_eq_right ne]
  simp only [one]
  simp [period]

theorem lts_substep_mass_telescoping {C F : Type} [Fintype C] [Fintype F] [DecidableEq C]
    (g : Mesh C F) (cell : C → ℕ) (face : F → ℕ) (top : ℕ)
    (dt : ℝ) (q : F → ℕ → ℝ) :
    Admissible g cell face top → 0 < dt →
    (∀ c, 0 < (period (cell c) : ℝ) * dt) ∧
    (∀ f, booked top dt (cell (g.left f)) (face f) (q f) = integral top dt (face f) (q f) ∧
          booked top dt (cell (g.right f)) (face f) (q f) = integral top dt (face f) (q f)) ∧
    (∀ c, macroChange g cell face top dt q c =
      ∑ f, ((if g.right f = c then (1 : ℝ) else 0) - (if g.left f = c then 1 else 0)) *
        integral top dt (face f) (q f)) ∧
    (∑ c, macroChange g cell face top dt q c) = 0 ∧
    ((∀ f m, m < period top → held (face f) (q f) m = 0) →
      (∀ m, m < period top → ∀ c, stepChange g cell face dt q m c = 0) ∧
      ∀ c, macroChange g cell face top dt q c = 0) := by
  intro h hdt
  have edge (f : F) := And.intro
    (bookedExact (h.2 f).1 (h.2 f).2.2 dt (q f))
    (bookedExact (h.2 f).2.1 (h.2 f).2.2 dt (q f))
  have localSum (c : C) : macroChange g cell face top dt q c =
      ∑ f, ((if g.right f = c then (1 : ℝ) else 0) - (if g.left f = c then 1 else 0)) *
        integral top dt (face f) (q f) := by
    unfold macroChange stepChange
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.mul_sum]
    by_cases left : g.left f = c
    · subst c
      exact congrArg (_ * ·) (edge f).1
    by_cases right : g.right f = c
    · subst c
      exact congrArg (_ * ·) (edge f).2
    simp [left, right]
  refine ⟨fun c => mul_pos (Nat.cast_pos.mpr (periodPos (cell c))) hdt, edge, localSum, ?_, ?_⟩
  · simp_rw [localSum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro f _
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  · intro zero
    have rest (m : ℕ) (hm : m < period top) (c : C) :
        stepChange g cell face dt q m c = 0 := by
      unfold stepChange
      apply Finset.sum_eq_zero
      intro f _
      simp [pulse, zero f m hm]
    exact ⟨rest, fun c => Finset.sum_eq_zero fun m hm => rest m (Finset.mem_range.mp hm) c⟩

theorem lts_halo_admissibility_and_work_bound {C F : Type} [Fintype C] [Fintype F]
    [DecidableEq C] (g : Mesh C F) (raw : C → ℕ) (top : ℕ) :
    BoundedLevels raw top →
    let cell := haloCell g raw
    Admissible g cell (haloFace g raw) top ∧
    (∀ c, cell c ≤ raw c) ∧
    (∀ c, updates top (cell c) = 2 ^ (top - cell c)) ∧
    work top cell = (∑ c, 2 ^ (top - cell c)) ∧
    (∑ c, 2 ^ (top - cell c)) ≤ Fintype.card C * 2 ^ top ∧
    ((∃ c, 1 ≤ cell c) → work top cell < Fintype.card C * 2 ^ top) := by
  intro h cell
  have below (c : C) (f : F) (hf : f ∈ incident g c) : cell c ≤ haloFace g raw f := by
    change haloCell g raw c ≤ _
    rw [haloCell, dite_eq_left (show (incident g c).Nonempty from ⟨f, hf⟩)]
    exact Finset.inf'_le _ hf
  have drop (c : C) : cell c ≤ raw c := by
    by_cases hc : (incident g c).Nonempty
    · obtain ⟨f, hf⟩ := hc
      apply (below c f hf).trans
      rcases (Finset.mem_filter.mp hf).2 with left | right
      · rw [← left]
        exact min_le_left _ _
      · rw [← right]
        exact min_le_right _ _
    · change haloCell g raw c ≤ _
      rw [haloCell, dite_eq_right hc]
  have cap (c : C) := (drop c).trans (h c)
  have counts (c : C) := eventCount (cap c)
  have exactWork : work top cell = ∑ c, 2 ^ (top - cell c) :=
    Finset.sum_congr rfl fun c _ => counts c
  have le (c : C) (_ : c ∈ Finset.univ) : 2 ^ (top - cell c) ≤ (2 : ℕ) ^ top :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have allTicks : (∑ _c : C, (2 : ℕ) ^ top) = Fintype.card C * 2 ^ top := by simp
  refine ⟨⟨cap, ?_⟩, drop, counts, exactWork, (Finset.sum_le_sum le).trans_eq allTicks, ?_⟩
  · intro f
    exact ⟨below _ f (by simp [incident]), below _ f (by simp [incident]),
      (min_le_left _ _).trans (h (g.left f))⟩
  · rintro ⟨c, hc⟩
    rw [exactWork, ← allTicks]
    apply Finset.sum_lt_sum le
    refine ⟨c, Finset.mem_univ c, Nat.pow_lt_pow_right (by decide) ?_⟩
    have := cap c
    omega

section

variable {C : Type} [Fintype C] {S : C → ℝ} {M : C → C → Bool}

private theorem overlapPos (h : Cover S M) (i : C) : 1 ≤ overlap M i := by
  let f (j : C) : ℕ := if M i j then 1 else 0
  have le := Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
  have fi : f i = 1 := by simp [f, h.2]
  rw [fi] at le
  exact le

private theorem countPos (h : Cover S M) (i : C) : 0 < (overlap M i : ℝ) :=
  Nat.cast_pos.mpr (overlapPos h i)

private theorem weightNN (M : C → C → Bool) (i j : C) : 0 ≤ P M i j := by
  unfold P
  split <;> positivity

private theorem partition (h : Cover S M) (i : C) : (∑ j, P M i j) = 1 := by
  calc
    _ = (∑ j, ((if M i j then 1 else 0 : ℕ) : ℝ)) * (overlap M i : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      cases e : M i j <;> simp [P, e]
    _ = 1 := by
      rw [← Nat.cast_sum]
      exact mul_inv_cancel₀ (countPos h i).ne'

private theorem storageSum (S : C → ℝ) (M : C → C → Bool) (j : C) :
    (∑ i, S i * P M i j) = mergedStorage S M j := by
  unfold mergedStorage
  apply Finset.sum_congr rfl
  intro i _
  cases e : M i j <;> simp [P, e, div_eq_mul_inv]

private theorem storagePos (h : Cover S M) (j : C) : 0 < mergedStorage S M j := by
  rw [← storageSum]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (h.1 i).le (weightNN M i j))
  refine ⟨j, Finset.mem_univ _, mul_pos (h.1 j) ?_⟩
  simpa only [P, h.2 j, ite_true] using inv_pos.mpr (countPos h j)

private theorem symmetricA (S : C → ℝ) (M : C → C → Bool) (i k : C) :
    A S M i k = A S M k i := by
  unfold A
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem factorAction (S : C → ℝ) (M : C → C → Bool) (v : C → ℝ) (i : C) :
    applyA S M v i = ∑ j, P M i j * (mergedStorage S M j)⁻¹ * transposeP M v j := by
  simp only [applyA, A, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [transposeP, Finset.mul_sum, mul_assoc]

private theorem rowBalance (h : Cover S M) (i : C) : (∑ k, A S M i k * S k) = 1 := by
  change applyA S M S i = 1
  rw [factorAction, ← partition h i]
  apply Finset.sum_congr rfl
  intro j _
  have col : transposeP M S j = mergedStorage S M j := by
    simpa only [transposeP, mul_comm] using storageSum S M j
  rw [col, mul_assoc, inv_mul_cancel₀ (storagePos h j).ne', mul_one]

private theorem conserve (h : Cover S M) (v : C → ℝ) :
    (∑ i, S i * applyA S M v i) = ∑ i, v i := by
  simp only [applyA, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (∑ i, A S M k i * S i) * v k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [symmetricA S M i k]
      ring
    _ = v k := by rw [rowBalance h, one_mul]

private theorem srdAction (S : C → ℝ) (M : C → C → Bool) (u : C → ℝ) (i : C) :
    srd S M u i = applyA S M (fun k => S k * u k) i := by
  rw [factorAction, srd]
  apply Finset.sum_congr rfl
  intro j _
  change P M i j * (mergedVolume S M u j / mergedStorage S M j) =
    P M i j * (mergedStorage S M j)⁻¹ * mergedVolume S M u j
  rw [div_eq_mul_inv]
  ring

omit [Fintype C] in
private theorem inputVolume (h : ∀ i, 0 < S i) (U dV : C → ℝ) (k : C) :
    S k * provisional S U dV k = S k * U k + dV k := by
  rw [provisional, mul_add, mul_div_cancel₀ _ (h k).ne']

private theorem drdMass (h : Cover S M) (U dV : C → ℝ) :
    massChange S U (drd S M U dV) = ∑ i, dV i := by
  simp only [massChange, drd, add_sub_cancel_left]
  exact conserve h dV

private theorem quadratic (S : C → ℝ) (M : C → C → Bool) (v : C → ℝ) :
    (∑ i, ∑ k, v i * A S M i k * v k) =
      ∑ j, (mergedStorage S M j)⁻¹ * (transposeP M v j) ^ 2 := by
  calc
    _ = ∑ i, v i * applyA S M v i := by
      simp only [applyA, Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp only [factorAction, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (∑ i, P M i j * v i) * ((mergedStorage S M j)⁻¹ * transposeP M v j) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by unfold transposeP; ring

end

theorem drd_srd_mass_conservation_and_operator_psd {C : Type} [Fintype C]
    (S : C → ℝ) (M : C → C → Bool) (dV : C → ℝ) :
    Cover S M →
    (∀ i, 1 ≤ overlap M i) ∧ (∀ j, 0 < mergedStorage S M j) ∧
    (∀ i j, 0 ≤ P M i j) ∧ (∀ i, (∑ j, P M i j) = 1) ∧
    (∀ j, (∑ i, S i * P M i j) = mergedStorage S M j) ∧
    (∑ i, S i * applyA S M dV i) = (∑ i, dV i) ∧
    (∀ uHat, (∑ i, S i * srd S M uHat i) = ∑ i, S i * uHat i) ∧
    (∀ U, massChange S U (drd S M U dV) = ∑ i, dV i) ∧
    (∀ U, massChange S U (srd S M (provisional S U dV)) = ∑ i, dV i) ∧
    (∀ i k, A S M i k = A S M k i) ∧
    ∀ v : C → ℝ,
      (∑ i, ∑ k, v i * A S M i k * v k) =
        (∑ j, (mergedStorage S M j)⁻¹ * (transposeP M v j) ^ 2) ∧
      0 ≤ ∑ i, ∑ k, v i * A S M i k * v k := by
  intro h
  have state (u : C → ℝ) : (∑ i, S i * srd S M u i) = ∑ i, S i * u i := by
    simp only [srdAction]
    exact conserve h _
  refine ⟨overlapPos h, storagePos h, weightNN M, partition h, storageSum S M,
    conserve h dV, state, fun U => drdMass h U dV, ?_, symmetricA S M, ?_⟩
  · intro U
    simp only [massChange, mul_sub, Finset.sum_sub_distrib, state, inputVolume h.1,
      Finset.sum_add_distrib, add_sub_cancel_left]
  · intro v
    refine ⟨quadratic S M v, ?_⟩
    rw [quadratic]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_pos.mpr (storagePos h j)).le (sq_nonneg _)

section

variable {C : Type} [Fintype C] {S : C → ℝ} {M : C → C → Bool}

private theorem opposite (S : C → ℝ) (M : C → C → Bool) (U : C → ℝ) (i k : C) :
    exchange S M U i k = -exchange S M U k i := by
  unfold exchange
  rw [symmetricA S M i k]
  ring

private theorem decompose (h : Cover S M) (U dV : C → ℝ) (i : C) :
    srd S M (provisional S U dV) i =
      drd S M U dV i + (S i)⁻¹ * ∑ k, exchange S M U i k := by
  have old : U i = ∑ k, A S M i k * S k * U i := by
    rw [← Finset.sum_mul, rowBalance h, one_mul]
  rw [srdAction, drd, old]
  simp only [applyA, inputVolume h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have pos := (h.1 i).ne'
  unfold exchange
  field_simp
  ring

private theorem weightedZero (S : C → ℝ) (M : C → C → Bool) (U : C → ℝ)
    (s : C → C → ℝ) (symm : ∀ i k, s i k = s k i) :
    (∑ i, ∑ k, s i k * exchange S M U i k) = 0 := by
  have flip : (∑ i, ∑ k, s i k * exchange S M U i k) =
      -(∑ i, ∑ k, s i k * exchange S M U i k) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [symm k i, opposite S M U k i, mul_neg]
  linarith

private theorem blendMass (U dV : C → ℝ) (s : C → C → ℝ) (h : PairData S M s) :
    massChange S U (pairBlend S M U dV s) = ∑ i, dV i := by
  calc
    _ = massChange S U (drd S M U dV) + ∑ i, ∑ k, s i k * exchange S M U i k := by
      unfold massChange
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pairBlend, add_sub_right_comm, mul_add, ← mul_assoc, mul_inv_cancel₀ (h.1.1 i).ne',
        one_mul]
    _ = _ := by rw [weightedZero S M U s h.2, drdMass h.1, add_zero]

end

theorem srd_equals_drd_plus_antisymmetric_exchange_and_blend :
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (M : C → C → Bool) (U dV : C → ℝ) (s : C → C → ℝ),
      PairData S M s →
      let R := srd S M (provisional S U dV)
      let D := drd S M U dV
      (∀ i k, exchange S M U i k = -exchange S M U k i) ∧
      (∀ i, R i = D i + (S i)⁻¹ * ∑ k, exchange S M U i k) ∧
      massChange S U (pairBlend S M U dV s) = (∑ i, dV i) ∧
      pairBlend S M U dV (fun _ _ => 0) = D ∧
      pairBlend S M U dV (fun _ _ => 1) = R ∧
      (∀ (t : ℝ) i, pairBlend S M U dV (fun _ _ => t) i = (1 - t) * D i + t * R i)) ∧
    (let a := pair 1 1
     let u := pair 1 3
     let d := pair 2 0
     let α := pair 1 0
     Cover a together ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ α false ≠ α true ∧
       massChange a u (cellBlend a together u d α) = 3 ∧
       massChange a u (cellBlend a together u d α) ≠ ∑ i, d i) := by
  constructor
  · intro C inst S M U dV s h R D
    refine ⟨opposite S M U, decompose h.1 U dV, blendMass U dV s h, ?_, ?_, ?_⟩
    · funext i
      simp [pairBlend, D]
    · funext i
      simp only [pairBlend, one_mul]
      exact (decompose h.1 U dV i).symm
    · intro t i
      dsimp only [D, R]
      rw [pairBlend, ← Finset.mul_sum, decompose h.1]
      ring
  · norm_num [Cover, pair, together, Bool.forall_bool, massChange, cellBlend, drd, applyA,
      srd, provisional, mergedVolume, A, P, mergedStorage, overlap, Fintype.sum_bool]

theorem drd_lake_at_rest_vs_srd_disturbance :
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (M : C → C → Bool) (U dV : C → ℝ),
      AtRest S M dV →
      (∀ i, drd S M U dV i = U i) ∧
      (∀ η : ℝ, (∀ i, U i = η) → ∀ i, srd S M (provisional S U dV) i = η)) ∧
    (let a := pair 1 1
     let d := fun _ : Bool => (0 : ℝ)
     AtRest a together d ∧ bed false < shoreStage false ∧
       shoreStage false < shoreStage true ∧ shoreStage true = bed true ∧
       srd a together (provisional a shoreStage d) false = 2 ∧
       srd a together (provisional a shoreStage d) false ≠ shoreStage false ∧
       srd a together (provisional a shoreStage d) true = 2 ∧
       srd a together (provisional a shoreStage d) true < bed true ∧
       ∀ i, drd a together shoreStage d i = shoreStage i) := by
  constructor
  · intro C inst S M U dV h
    have fixed (i : C) : drd S M U dV i = U i := by
      simp [drd, applyA, h.2]
    refine ⟨fixed, ?_⟩
    intro η flat i
    rw [decompose h.1, fixed]
    simp [exchange, flat]
  · norm_num [AtRest, Cover, pair, together, shoreStage, bed, Bool.forall_bool, drd,
      applyA, srd, provisional, mergedVolume, P, mergedStorage, overlap, Fintype.sum_bool]

theorem srd_merged_volume_positivity_and_drd_nonpositivity_witness :
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (M : C → C → Bool) (uHat : C → ℝ),
      MergedNonneg S M uHat →
      (∀ i, 0 ≤ srd S M uHat i)) ∧
    (let a := pair (1 / 4) 1
     let u := pair 1 3
     let d := pair 0 (-2)
     let e := pair (-2) 0
     (∀ i, 0 ≤ u i) ∧
       MergedNonneg a together (provisional a u d) ∧
       (∀ i, 0 ≤ provisional a u d i) ∧
       drd a together u d false = -3 / 5 ∧ drd a together u d false < 0 ∧
       MergedNonneg a together (provisional a u e) ∧
       provisional a u e false < 0 ∧
       (∀ i, srd a together (provisional a u e) i = 1)) := by
  constructor
  · intro C inst S M uHat h i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (weightNN M i j)
      (div_nonneg (h.2 j) (storagePos h.1 j).le)
  · norm_num [MergedNonneg, Cover, pair, together, Bool.forall_bool, drd, applyA,
      srd, provisional, mergedVolume, A, P, mergedStorage, overlap, Fintype.sum_bool]

end FloodLeanLtsDrdConservation
