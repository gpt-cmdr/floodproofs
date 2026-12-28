import FloodProofsTerrioCodec.Proof.SortSymbols

/-! Proof plan — `SymMap`: which symbol stands where
Strategy: After the sort, position `p` holds the symbol `symAt a p`. `SymMap`: this is a bijection
from the positions below `n` to the symbols that occur. It follows from the entries being a
permutation, and so does the sum of their frequencies.
Definitions: `SymMap`
Lemmas: `map_take_eq` · `mem_usedList` · `entries_syms` · `entries_tops` · `symMap_of_perm` ·
`sum_map_range` · `sum_map_usedList` · `usedList_length` · `tops_of_perm` (all 9 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Huffman.lean`; that the extracted `sort_symbols` permutes the entries is
`Proof/SortSymbols.lean`.
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### From positions in the sorted array to symbols -/

/-- `σ` numbers the symbols below `N` that satisfy `used`: position `p < n` holds symbol `σ p`. -/
structure SymMap (σ : Nat → Nat) (n N : Nat) (used : Nat → Prop) : Prop where
  lt : ∀ p, p < n → σ p < N ∧ used (σ p)
  inj : ∀ p q, p < n → q < n → σ p = σ q → p = q
  surj : ∀ s, s < N → used s → ∃ p, p < n ∧ σ p = s

theorem map_take_eq {α β : Type} [Inhabited α] (l : List α) (g : α → β) (n : Nat) (h : n ≤ l.length) :
    (l.take n).map g = (List.range n).map (fun p => g (l[p]!)) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    rw [List.Inhabited_getElem_eq_getElem! _ _ (by omega)]

variable {f : Nat → Nat} {N n : Nat} {a : List U32}

theorem mem_usedList {s : Nat} : s ∈ usedList f N ↔ s < N ∧ f s ≠ 0 := by
  simp [usedList]

theorem entries_syms (hN : N ≤ 1024) : (entries f N).map (· % 1024) = usedList f N := by
  rw [entries, List.map_map]
  conv_rhs => rw [← List.map_id (usedList f N)]
  apply List.map_congr_left
  intro s hs
  have := (mem_usedList.1 hs).1
  simp only [Function.comp, id]
  omega

theorem entries_tops (hN : N ≤ 1024) : (entries f N).map (· / 1024) = (usedList f N).map f := by
  rw [entries, List.map_map]
  apply List.map_congr_left
  intro s hs
  have := (mem_usedList.1 hs).1
  simp only [Function.comp]
  omega

theorem symMap_of_perm (hN : N ≤ 1024) (hn : n ≤ a.length)
    (h : ((a.take n).map (fun x => x.val)).Perm (entries f N)) :
    SymMap (symAt a) n N (fun s => f s ≠ 0) := by
  rw [map_take_eq _ _ _ hn] at h
  have h1 := h.map (· % 1024)
  rw [entries_syms hN, List.map_map] at h1
  have h2 : ∀ s, s ∈ (List.range n).map (symAt a) ↔ s ∈ usedList f N := fun s => h1.mem_iff
  have h3 : ((List.range n).map (symAt a)).Nodup :=
    (h1.nodup_iff).2 (List.nodup_range.filter _)
  refine ⟨fun p hp => mem_usedList.1 ((h2 _).1 (List.mem_map_of_mem (List.mem_range.2 hp))),
    fun p q hp hq hpq => List.inj_on_of_nodup_map h3 (List.mem_range.2 hp) (List.mem_range.2 hq) hpq,
    fun s hs hu => ?_⟩
  obtain ⟨p, hp, hps⟩ := List.mem_map.1 ((h2 s).2 (mem_usedList.2 ⟨hs, hu⟩))
  exact ⟨p, List.mem_range.1 hp, hps⟩

theorem sum_map_range (g : Nat → Nat) (n : Nat) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_map_usedList (N : Nat) : ((usedList f N).map f).sum = ∑ s ∈ Finset.range N, f s := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [usedList_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    by_cases h : f n = 0 <;> simp [h]

theorem usedList_length (N : Nat) :
    (usedList f N).length = ((Finset.range N).filter (fun s => f s ≠ 0)).card := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [usedList_succ, List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : f n = 0
    · simp [h]
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]; rfl

theorem tops_of_perm (hN : N ≤ 1024) (hn : n ≤ a.length)
    (h : ((a.take n).map (fun x => x.val)).Perm (entries f N)) :
    ∑ k ∈ Finset.range n, topAt a k = ∑ s ∈ Finset.range N, f s := by
  rw [map_take_eq _ _ _ hn] at h
  have h1 := h.map (· / 1024)
  rw [entries_tops hN, List.map_map] at h1
  rw [← sum_map_usedList (f := f) N, ← h1.sum_eq, ← sum_map_range]
  rfl

end FloodProofsTerrioCodec
