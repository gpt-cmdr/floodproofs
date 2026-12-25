import FloodProofsTerrioCodec.Proof.Blocks

/-! Proof plan — `Sort`: the insertion sort, H1
Strategy: `shift_right` moves a free place left through the sorted prefix. `ShiftInv`: without that
place the prefix is sorted, everything right of it is greater than the key, and the key in that
place gives a permutation of the start. Two ascending permutations of one list of `u32` are equal
(`ascending_unique`), so the sort equals the model of `sort_unstable`.
Definitions: `SortedTo` · `ShiftInv`
Lemmas: `ShiftInv.step` · `ShiftInv.done` · `shift_right_spec` · `insertion_sort_u32_spec` ·
`sort_le_u32` · `ascending_unique` · `SortedTo.pairwise` · `insertion_sort_eq_model` (all 8 proved;
0 open)
first_unjustified_step: for `insertion_sort_eq_model`: that the model of `sort_unstable` in
`Extracted/FunsExternal.lean` is what `core` computes on `u32` (compared by
`insertion_sort_equals_sort_unstable`, not proved). The specification of the insertion sort does not
use the model.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-- Entries `0..n` are in ascending order. -/
def SortedTo (n : Nat) (l : List U32) : Prop :=
  ∀ p q, p < q → q < n → (l[p]!).val ≤ (l[q]!).val

/-- The state of `shift_right`: slot `j` is free, the entries right of it are greater than the
key, and filling the slot with the key gives a permutation of the original list. -/
structure ShiftInv (l0 : List U32) (i : Nat) (key : U32) (l : List U32) (j : Nat) : Prop where
  le : j ≤ i
  len : l.length = l0.length
  perm : (l.set j key).Perm l0
  sorted : ∀ p q, p < q → q ≤ i → p ≠ j → q ≠ j → (l[p]!).val ≤ (l[q]!).val
  above : ∀ q, j < q → q ≤ i → key.val < (l[q]!).val

theorem ShiftInv.step {l0 l : List U32} {i j : Nat} {key : U32} (h : ShiftInv l0 i key l j)
    (hi : i < l0.length) (hj : 0 < j) (hk : key.val < (l[j - 1]!).val) :
    ShiftInv l0 i key (l.set j l[j - 1]!) (j - 1) := by
  obtain ⟨hle, hlen, hperm, hs, ha⟩ := h
  have hjl : j < l.length := by omega
  have get : ∀ x, x ≠ j → (l.set j l[j - 1]!)[x]! = l[x]! := fun x hx =>
    getElem!_set_ne' _ _ _ _ (fun h => hx h.symm)
  have getj : (l.set j l[j - 1]!)[j]! = l[j - 1]! := getElem!_set_eq' _ _ _ hjl
  refine ⟨by omega, by simp [hlen], ?_, fun p q hpq hq hp hq' => ?_, fun q hq hq' => ?_⟩
  · refine List.Perm.trans ?_ hperm
    have h1 : j < (l.set j key).length := by simpa using hjl
    have h2 : j - 1 < (l.set j key).length := by simp; omega
    have := List.set_set_perm h1 h2
    rw [List.set_set, List.getElem_set_self, List.getElem_set_ne (by omega),
      List.Inhabited_getElem_eq_getElem! l _ (by omega)] at this
    exact this
  · by_cases h1 : p = j
    · subst h1
      rw [getj, get q (by omega)]
      exact hs _ _ (by omega) hq (by omega) (by omega)
    · rw [get p h1]
      by_cases h2 : q = j
      · subst h2
        rw [getj]
        exact hs _ _ (by omega) (by omega) (by omega) (by omega)
      · rw [get q h2]
        exact hs p q hpq hq h1 h2
  · by_cases h2 : q = j
    · subst h2; rwa [getj]
    · rw [get q h2]; exact ha q (by omega) hq'

theorem ShiftInv.done {l0 l : List U32} {i j : Nat} {key : U32} (h : ShiftInv l0 i key l j)
    (hi : i < l0.length) (hk : 0 < j → (l[j - 1]!).val ≤ key.val) :
    SortedTo (i + 1) (l.set j key) := by
  obtain ⟨hle, hlen, _, hs, ha⟩ := h
  have hjl : j < l.length := by omega
  have get : ∀ x, x ≠ j → (l.set j key)[x]! = l[x]! := fun x hx =>
    getElem!_set_ne' _ _ _ _ (fun h => hx h.symm)
  have getj : (l.set j key)[j]! = key := getElem!_set_eq' _ _ _ hjl
  intro p q hpq hq
  by_cases h1 : p = j
  · subst h1
    rw [getj, get q (by omega)]
    exact le_of_lt (ha q hpq (by omega))
  · rw [get p h1]
    by_cases h2 : q = j
    · subst h2
      rw [getj]
      have h3 := hk (by omega)
      by_cases h4 : p = q - 1
      · rw [h4]; exact h3
      · exact le_trans (hs p (q - 1) (by omega) (by omega) h1 (by omega)) h3
    · rw [get q h2]
      exact hs p q hpq (by omega) h1 h2

theorem shift_right_spec (s : Slice U32) (i : Usize) (key : U32) (hi : i.val < s.val.length)
    (hkey : s.val[i.val]! = key) (hs : SortedTo i.val s.val) :
    shift_right s i key ⦃ j s' => j.val < s.val.length ∧ s'.val.length = s.val.length ∧
      (s'.val.set j.val key).Perm s.val ∧ SortedTo (i.val + 1) (s'.val.set j.val key) ⦄ := by
  unfold shift_right shift_right_loop
  apply loop.spec_decr_nat (measure := fun p => p.2.val)
    (inv := fun p => ShiftInv s.val i.val key p.1.val p.2.val)
  · rintro ⟨l, j⟩ h
    simp only at h
    have hle := h.le
    have hlen := h.len
    simp only [shift_right_loop.body]
    split
    · rename_i hj
      have hj' : 0 < j.val := by scalar_tac
      step as ⟨k, hk⟩
      step as ⟨x, hx⟩
      have hx' : x = l.val[j.val - 1]! := by
        rw [hx, List.Inhabited_getElem_eq_getElem! _ _ (by omega), hk]
      split
      · rename_i hgt
        have hgt' : key.val < x.val := by scalar_tac
        step as ⟨y, hy⟩
        step as ⟨l', hl'⟩
        have hy' : y = l.val[j.val - 1]! := by
          rw [hy, List.Inhabited_getElem_eq_getElem! _ _ (by omega), hk]
        refine ⟨?_, by omega⟩
        rw [hl', Slice.set_val_eq, hy', hk]
        exact h.step hi hj' (hx' ▸ hgt')
      · rename_i hgt
        have hgt' : x.val ≤ key.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨by omega, hlen, h.perm, h.done hi fun _ => hx' ▸ hgt'⟩
    · rename_i hj
      have hj' : j.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by omega, hlen, h.perm, h.done hi fun h0 => absurd h0 (by omega)⟩
  · refine ⟨le_refl _, rfl, ?_, fun p q hpq hq hp hq' => ?_, fun q hq hq' => ?_⟩
    · rw [← hkey, ← List.Inhabited_getElem_eq_getElem! _ _ hi, List.set_getElem_self]
    · simp only at hq'
      exact hs p q hpq (by omega)
    · simp only at hq
      omega

/-- H1 -/
theorem insertion_sort_u32_spec (s : Slice U32) :
    insertion_sort_u32 s ⦃ r => r.val.Perm s.val ∧ SortedTo r.val.length r.val ⦄ := by
  unfold insertion_sort_u32 insertion_sort_u32_loop
  apply loop.spec_decr_nat (measure := fun p => s.val.length - p.2.val)
    (inv := fun p => p.1.val.Perm s.val ∧ 1 ≤ p.2.val ∧ SortedTo p.2.val p.1.val)
  · rintro ⟨l, i⟩ ⟨hperm, hi1, hs⟩
    simp only at hperm hi1 hs
    have hlen : l.val.length = s.val.length := hperm.length_eq
    have hmax := s.property
    simp only [insertion_sort_u32_loop.body]
    split
    · rename_i hi
      have hi' : i.val < l.val.length := by scalar_tac
      step as ⟨key, hkey⟩
      apply WP.spec_bind (shift_right_spec l i key hi'
        (by rw [hkey, List.Inhabited_getElem_eq_getElem! _ _ hi']) hs)
      rintro ⟨j, l1⟩ ⟨hj, hl1, hp1, hs1⟩
      step as ⟨l2, hl2⟩
      step as ⟨i', hi''⟩
      rw [hl2, Slice.set_val_eq, hi'']
      exact ⟨hp1.trans hperm, by omega, hs1, by omega⟩
    · rename_i hi
      have hi' : l.val.length ≤ i.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hperm, fun p q hpq hq => hs p q hpq (by omega)⟩
  · exact ⟨List.Perm.refl _, by simp, fun p q hpq hq => by simp at hq; omega⟩

/-! ### The model of `sort_unstable` -/

theorem sort_le_u32 (a b : U32) :
    core.slice.Slice.sort_unstable.le core.cmp.OrdU32 a b = decide (a.val ≤ b.val) := by
  have h : (core.cmp.OrdU32.cmp a b).match = .ok (compare a.val b.val) := by
    simp [liftFun2, core.cmp.impls.OrdU32.cmp]
  simp only [core.slice.Slice.sort_unstable.le, h]
  by_cases hab : a.val ≤ b.val
  · rw [decide_eq_true hab]
    split
    · rename_i hgt
      have := Nat.compare_eq_gt.1 (MatchResult.ok.inj hgt)
      omega
    · rfl
  · rw [decide_eq_false hab, Nat.compare_eq_gt.2 (by omega)]

/-- An ascending permutation of a list of `u32`s is unique. -/
theorem ascending_unique {l l' : List U32} (hp : l.Perm l')
    (h : l.Pairwise (fun a b => a.val ≤ b.val)) (h' : l'.Pairwise (fun a b => a.val ≤ b.val)) :
    l = l' := by
  have : Std.Antisymm (fun a b : U32 => a.val ≤ b.val) :=
    ⟨fun a b h1 h2 => UScalar.eq_of_val_eq (le_antisymm h1 h2)⟩
  exact List.Perm.eq_of_pairwise' h h' hp

theorem SortedTo.pairwise {l : List U32} (h : SortedTo l.length l) :
    l.Pairwise (fun a b => a.val ≤ b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.Inhabited_getElem_eq_getElem! _ _ hi, List.Inhabited_getElem_eq_getElem! _ _ hj]
  exact h i j hij hj

theorem insertion_sort_eq_model (s : Slice U32) :
    insertion_sort_u32 s = core.slice.Slice.sort_unstable core.cmp.OrdU32 s := by
  obtain ⟨r, hr, hp, hs⟩ := spec_exists_ok (insertion_sort_u32_spec s)
  rw [hr, core.slice.Slice.sort_unstable]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  have : Std.Total (fun a b : U32 => core.slice.Slice.sort_unstable.le core.cmp.OrdU32 a b = true) :=
    ⟨fun a b => by simp only [sort_le_u32, decide_eq_true_eq]; exact le_total _ _⟩
  have : IsTrans U32 (fun a b : U32 => core.slice.Slice.sort_unstable.le core.cmp.OrdU32 a b = true) :=
    ⟨fun a b c => by simp only [sort_le_u32, decide_eq_true_eq]; exact le_trans⟩
  apply ascending_unique (hp.trans (List.perm_insertionSort _ _).symm) hs.pairwise
  have := List.pairwise_insertionSort
    (fun a b : U32 => core.slice.Slice.sort_unstable.le core.cmp.OrdU32 a b = true) s.val
  exact this.imp fun h => by simpa only [sort_le_u32, decide_eq_true_eq] using h

end FloodProofsTerrioCodec
