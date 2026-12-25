import FloodProofsTerrioCodec.Proof.LengthPos

/-! Proof plan — `FirstCode`: the first code of each length
Strategy: `firstCode` is step 2 of RFC 1951, section 3.2.2. In units of `2 ^ -M` the codes of up to
`l` bits take up exactly their part of the Kraft sum (`firstCode_kraft`). So the codes of `l` bits
stay below `2 ^ l`, and a longer code starts after all shorter ones (`firstCode_later`).
Lemmas: `firstCode_succ` · `firstCode_congr` · `firstCode_kraft` · `firstCode_le` ·
`firstCode_later` (all 5 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that `firstCode` is the RFC's recurrence is for a reader to judge, helped by
`check` in `rust_src/src/huffman/tests.rs`, which runs the RFC's loop.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-! ### The smallest code of each length -/

variable {c c' : Nat → Nat} {M : Nat}

theorem firstCode_succ {l : Nat} (h : 1 ≤ l) :
    firstCode c (l + 1) = 2 * (firstCode c l + c l) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rfl

theorem firstCode_congr : ∀ l, (∀ k, 1 ≤ k → k < l → c k = c' k) → firstCode c l = firstCode c' l
  | 0, _ => rfl
  | 1, _ => rfl
  | l + 2, h => by
    rw [firstCode_succ (l := l + 1) (Nat.le_add_left 1 l),
      firstCode_succ (l := l + 1) (Nat.le_add_left 1 l),
      firstCode_congr (l + 1) fun k h1 h2 => h k h1 (by omega), h (l + 1) (by omega) (by omega)]

/-- The codes of `1 ..= l` bits take up the fraction `(firstCode l + c l) / 2 ^ l` of the code
space. -/
theorem firstCode_kraft : ∀ l, 1 ≤ l → l ≤ M →
    (firstCode c l + c l) * 2 ^ (M - l) = ∑ k ∈ Finset.Icc 1 l, c k * 2 ^ (M - k) := by
  intro l h1
  induction l, h1 using Nat.le_induction with
  | base => intro _; simp [firstCode]
  | succ l h1 ih =>
    intro h2
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ l + 1), Finset.sum_insert (by simp),
      ← ih (by omega), firstCode_succ h1, show M - l = M - (l + 1) + 1 by omega, pow_succ]
    ring

/-- With a Kraft sum of at most 1, the codes of `l` bits fit in `l` bits. -/
theorem firstCode_le (hk : kraft M c ≤ 2 ^ M) {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ M) :
    firstCode c l + c l ≤ 2 ^ l := by
  have h3 : ∑ k ∈ Finset.Icc 1 l, c k * 2 ^ (M - k) ≤ kraft M c :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (le_refl _) h2)
  rw [← firstCode_kraft l h1 h2] at h3
  have h4 : 2 ^ M = 2 ^ l * 2 ^ (M - l) := by rw [← pow_add]; congr 1; omega
  exact Nat.le_of_mul_le_mul_right (by rw [← h4]; omega) (Nat.two_pow_pos (M - l))

/-- The code space of `l` bits is used up before a longer code starts. -/
theorem firstCode_later {l d : Nat} (h1 : 1 ≤ l) :
    (firstCode c l + c l) * 2 ^ (d + 1) ≤ firstCode c (l + d + 1) := by
  induction d with
  | zero => rw [Nat.add_zero, firstCode_succ h1]; omega
  | succ d ih =>
    rw [show l + (d + 1) + 1 = (l + d + 1) + 1 by omega, firstCode_succ (by omega), pow_succ,
      ← Nat.mul_assoc]
    omega

end FloodProofsTerrioCodec
