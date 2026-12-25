import FloodProofsTerrioCodec.Proof.BuildTree

/-! Proof plan — `LengthPos`: which position gets which length
Strategy: `gen_codewords` hands out the lengths `M, M - 1, .., 1` along the positions, `c l`
positions to length `l`. `posStart l` is where length `l` starts, `lenOf p` the length of position
`p`; exactly `c l` positions get length `l` (`lenOf_card`).
Definitions: `posStart` · `lenOf`
Lemmas: `posStart_max` · `posStart_pred` · `posStart_zero` · `posStart_anti` · `lenOf_eq` ·
`exists_level` · `lenOf_range` · `lenOf_iff` · `lenOf_card` (all 9 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that the extracted loops do this is `Proof/GenLengths.lean`.
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### Which position of the sorted array gets which length -/

variable {c : Nat → Nat} {M : Nat}

/-- The number of codewords longer than `l` bits: the position at which those of `l` bits start. -/
def posStart (c : Nat → Nat) (M l : Nat) : Nat := ∑ k ∈ Finset.Ioc l M, c k

theorem posStart_max : posStart c M M = 0 := by simp [posStart]

theorem posStart_pred {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    posStart c M (l - 1) = posStart c M l + c l := by
  have : Finset.Ioc (l - 1) M = insert l (Finset.Ioc l M) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [posStart, this, Finset.sum_insert (by simp), posStart, Nat.add_comm]

theorem posStart_zero : posStart c M 0 = total M c := by
  rw [posStart, total]
  congr 1

theorem posStart_anti {l l' : Nat} (h : l ≤ l') : posStart c M l' ≤ posStart c M l :=
  Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc h (le_refl _))

/-- The length that position `p` gets. -/
def lenOf (c : Nat → Nat) (M p : Nat) : Nat :=
  ((Finset.Icc 1 M).filter (fun l => p < posStart c M (l - 1))).card

theorem lenOf_eq {l p : Nat} (h1 : 1 ≤ l) (h2 : l ≤ M) (h3 : posStart c M l ≤ p)
    (h4 : p < posStart c M (l - 1)) : lenOf c M p = l := by
  have : (Finset.Icc 1 M).filter (fun k => p < posStart c M (k - 1)) = Finset.Icc 1 l := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hk⟩
      refine ⟨hk1, ?_⟩
      by_contra hkl
      have := posStart_anti (c := c) (M := M) (show l ≤ k - 1 by omega)
      omega
    · rintro ⟨hk1, hk2⟩
      have := posStart_anti (c := c) (M := M) (show k - 1 ≤ l - 1 by omega)
      exact ⟨⟨hk1, by omega⟩, by omega⟩
  rw [lenOf, this, Nat.card_Icc]; omega

theorem exists_level (p : Nat) : ∀ l, l ≤ M → p < posStart c M l →
    ∃ k, l < k ∧ k ≤ M ∧ posStart c M k ≤ p ∧ p < posStart c M (k - 1) := by
  intro l hl
  induction hd : M - l generalizing l with
  | zero =>
    intro h
    obtain rfl : l = M := by omega
    rw [posStart_max] at h; omega
  | succ d ih =>
    intro h
    by_cases h' : p < posStart c M (l + 1)
    · obtain ⟨k, h1, h2⟩ := ih (l + 1) (by omega) (by omega) h'
      exact ⟨k, by omega, h2⟩
    · exact ⟨l + 1, by omega, by omega, by omega, by simpa using h⟩

theorem lenOf_range {p : Nat} (h : p < total M c) : 1 ≤ lenOf c M p ∧ lenOf c M p ≤ M := by
  rw [← posStart_zero] at h
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_level p 0 (Nat.zero_le _) h
  rw [lenOf_eq (by omega) h2 h3 h4]
  omega

theorem lenOf_iff {l p : Nat} (h1 : 1 ≤ l) (h2 : l ≤ M) (hp : p < total M c) :
    lenOf c M p = l ↔ posStart c M l ≤ p ∧ p < posStart c M (l - 1) := by
  constructor
  · intro h
    rw [← posStart_zero] at hp
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_level p 0 (Nat.zero_le _) hp
    rw [lenOf_eq (by omega) hk2 hk3 hk4] at h
    subst h
    exact ⟨hk3, hk4⟩
  · exact fun h => lenOf_eq h1 h2 h.1 h.2

/-- `c l` positions get length `l`. -/
theorem lenOf_card {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    ((Finset.range (total M c)).filter (fun p => lenOf c M p = l)).card = c l := by
  have hp := posStart_pred (c := c) h1 h2
  have h0 := posStart_anti (c := c) (M := M) (Nat.zero_le (l - 1))
  rw [posStart_zero] at h0
  have : (Finset.range (total M c)).filter (fun p => lenOf c M p = l) =
      Finset.Ico (posStart c M l) (posStart c M (l - 1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h3, h4⟩
      exact (lenOf_iff h1 h2 h3).1 h4
    · intro h
      exact ⟨by omega, lenOf_eq h1 h2 h.1 h.2⟩
  rw [this, Nat.card_Ico]; omega

end FloodProofsTerrioCodec
