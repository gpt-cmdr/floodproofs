import FloodProofsTerrioCodec.Proof.Tree

/-! Proof plan — `Counts`: the invariant of the length counts
Strategy: One step of `compute_length_counts` turns a codeword of `d` bits into two of `d + 1`
(`splitAt`). That keeps the Kraft sum and adds one codeword. `Counts` also says, until a node at
depth `M` or more was seen, that `c d` counts the free places at depth `d`: so the codeword to split
exists (`Counts.pos`). After that, the Kraft sum alone shows that one is left
(`Counts.exists_open`).
Definitions: `splitAt` · `Counts`
Lemmas: `sum_split` · `kraft_split` · `total_split` · `Counts.init` · `Counts.exists_open` ·
`Counts.step` · `Counts.pos` (all 7 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that the extracted loop keeps the invariant is `Proof/LenCounts.lean`.
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### Length counts -/

/-- One codeword of length `d` becomes two of length `d + 1`. -/
def splitAt (c : Nat → Nat) (d : Nat) : Nat → Nat := fun l =>
  if l = d then c d - 1 else if l = d + 1 then c (d + 1) + 2 else c l

/-- Splitting changes one term by `-a` and the next by `+b`. -/
theorem sum_split {M d : Nat} (c w : Nat → Nat) (hd : 1 ≤ d) (hdM : d < M) (hc : 0 < c d) :
    ∑ l ∈ Finset.Icc 1 M, splitAt c d l * w l + w d =
      ∑ l ∈ Finset.Icc 1 M, c l * w l + 2 * w (d + 1) := by
  have h1 : ∀ l, splitAt c d l * w l + (if l = d then w d else 0) =
      c l * w l + (if l = d + 1 then 2 * w (d + 1) else 0) := by
    intro l
    unfold splitAt
    by_cases h : l = d
    · subst h
      obtain ⟨m, hm⟩ : ∃ m, c l = m + 1 := ⟨c l - 1, by omega⟩
      simp [hm, Nat.succ_mul]
    · by_cases h' : l = d + 1
      · subst h'
        simp [Nat.add_mul]
      · simp [h, h']
  have h2 := Finset.sum_congr (rfl : Finset.Icc 1 M = Finset.Icc 1 M) (fun l _ => h1 l)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Icc.2 ⟨hd, by omega⟩), ite_eq_left (Finset.mem_Icc.2 ⟨by omega, by omega⟩)] at h2
  exact h2

theorem kraft_split {M d : Nat} (c : Nat → Nat) (hd : 1 ≤ d) (hdM : d < M) (hc : 0 < c d) :
    kraft M (splitAt c d) = kraft M c := by
  have h := sum_split c (fun l => 2 ^ (M - l)) hd hdM hc
  rw [show M - d = M - (d + 1) + 1 by omega, pow_succ] at h
  unfold kraft
  omega

theorem total_split {M d : Nat} (c : Nat → Nat) (hd : 1 ≤ d) (hdM : d < M) (hc : 0 < c d) :
    total M (splitAt c d) = total M c + 1 := by
  have h := sum_split c (fun _ => 1) hd hdM hc
  simp only [Nat.mul_one] at h
  unfold total
  omega

/-- The counts after nodes `j..root` have been split, clamping at `M`. -/
structure Counts (par : Nat → Nat) (root M j : Nat) (c : Nat → Nat) : Prop where
  zero : c 0 = 0
  high : ∀ l, M < l → c l = 0
  kraft : kraft M c = 2 ^ M
  total : total M c = root - j + 2
  open_ : (∃ m, j ≤ m ∧ m ≤ root ∧ M ≤ depth par root m) ∨
    ∀ d, 0 < d → c d + nodesAt par root j d = 2 * nodesAt par root j (d - 1)

variable {par : Nat → Nat} {root M : Nat}

/-- The counts the function starts with: two codewords of one bit. -/
theorem Counts.init (hM : 1 ≤ M) (c : Nat → Nat) (h1 : c 1 = 2) (h : ∀ l, l ≠ 1 → c l = 0) :
    Counts par root M root c := by
  have hsum : ∀ w : Nat → Nat, ∑ l ∈ Finset.Icc 1 M, c l * w l = 2 * w 1 := by
    intro w
    rw [Finset.sum_eq_single 1, h1]
    · intro b _ hb; rw [h b hb, Nat.zero_mul]
    · intro hb; exact absurd (Finset.mem_Icc.2 ⟨le_refl _, hM⟩) hb
  refine ⟨h 0 (by omega), fun l hl => h l (by omega), ?_, ?_, Or.inr fun d hd => ?_⟩
  · rw [FloodProofsTerrioCodec.kraft, hsum, ← pow_succ', show M - 1 + 1 = M by omega]
  · have := hsum (fun _ => 1)
    simp only [Nat.mul_one] at this
    rw [FloodProofsTerrioCodec.total, this]; omega
  · rw [nodesAt_root, nodesAt_root, ite_eq_right (by omega)]
    by_cases hd1 : d = 1
    · subst hd1; rw [h1]; rfl
    · rw [h d hd1, ite_eq_right (by omega)]

/-- Below `M` some codeword is left to split as long as there are fewer than `2^M`. -/
theorem Counts.exists_open {j : Nat} {c : Nat → Nat} (h : Counts par root M j c) (hj : 0 < j)
    (hjr : j ≤ root) (hroot : root + 2 ≤ 2 ^ M) : ∃ l, 1 ≤ l ∧ l < M ∧ c l ≠ 0 := by
  by_contra hcon
  have h0 : ∀ l, 1 ≤ l → l < M → c l = 0 := fun l h1 h2 => by
    by_contra h3; exact hcon ⟨l, h1, h2, h3⟩
  have hsum : ∀ w : Nat → Nat, ∑ l ∈ Finset.Icc 1 M, c l * w l = c M * w M := by
    intro w
    apply Finset.sum_eq_single M
    · intro b hb hb'
      rw [Finset.mem_Icc] at hb
      rw [h0 b hb.1 (by omega), Nat.zero_mul]
    · intro hb
      rw [Finset.mem_Icc] at hb
      rw [show M = 0 by omega, h.zero, Nat.zero_mul]
  have h1 := h.kraft
  have h2 := h.total
  have h3 := hsum (fun _ => 1)
  rw [FloodProofsTerrioCodec.kraft, hsum, Nat.sub_self, pow_zero, Nat.mul_one] at h1
  simp only [Nat.mul_one] at h3
  rw [FloodProofsTerrioCodec.total, h3] at h2
  omega

/-- One step of the loop. -/
theorem Counts.step (ht : TreeFn par root) {j d : Nat} {c : Nat → Nat}
    (h : Counts par root M j c) (hj : 0 < j) (hjr : j ≤ root) (hd1 : 1 ≤ d) (hdM : d < M)
    (hc : c d ≠ 0) (hlow : depth par root (j - 1) < M → d = depth par root (j - 1)) :
    Counts par root M (j - 1) (splitAt c d) := by
  refine ⟨?_, fun l hl => ?_, ?_, ?_, ?_⟩
  · rw [splitAt, ite_eq_right (by omega), ite_eq_right (by omega), h.zero]
  · rw [splitAt, ite_eq_right (by omega), ite_eq_right (by omega), h.high l hl]
  · rw [kraft_split c hd1 hdM (by omega), h.kraft]
  · rw [total_split c hd1 hdM (by omega), h.total]; omega
  · by_cases hdep : depth par root (j - 1) < M
    · right
      have hslots := h.open_.resolve_left (by
        rintro ⟨m, hm1, hm2, hm3⟩
        have := depth_anti ht root (j - 1) m (by omega) (by omega) hm2
        omega)
      intro e he
      rw [nodesAt_step (by omega) hj, nodesAt_step (by omega) hj, ← hlow hdep]
      have h1 := hslots e he
      have h2 := hslots d hd1
      unfold splitAt
      by_cases h3 : e = d
      · subst h3
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega)]; omega
      · by_cases h4 : e = d + 1
        · subst h4
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_left (by omega)]
          rw [Nat.add_sub_cancel] at h1 ⊢
          omega
        · rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right (fun h => h3 h.symm),
            ite_eq_right (by omega)]
          omega
    · exact Or.inl ⟨j - 1, le_refl _, by omega, not_lt.1 hdep⟩

/-- As long as no node is too deep, the level of the next node has a codeword to split. -/
theorem Counts.pos (ht : TreeFn par root) {j : Nat} {c : Nat → Nat}
    (h : Counts par root M j c) (hj : 0 < j) (hjr : j ≤ root)
    (hd : depth par root (j - 1) < M) :
    1 ≤ depth par root (j - 1) ∧ c (depth par root (j - 1)) ≠ 0 := by
  have hd1 : 1 ≤ depth par root (j - 1) := by rw [depth_lt ht (by omega)]; omega
  refine ⟨hd1, ?_⟩
  have hslots := h.open_.resolve_left (by
    rintro ⟨m, hm1, hm2, hm3⟩
    have := depth_anti ht root (j - 1) m (by omega) (by omega) hm2
    omega)
  have h1 := hslots _ hd1
  have h2 := nodesAt_le ht (j := j - 1) (d := depth par root (j - 1)) hd1
  rw [nodesAt_step (by omega) hj, ite_eq_left rfl, show j - 1 + 1 = j by omega] at h2
  omega

end FloodProofsTerrioCodec
