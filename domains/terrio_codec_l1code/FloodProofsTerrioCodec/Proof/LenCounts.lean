import FloodProofsTerrioCodec.Proof.Bits
import FloodProofsTerrioCodec.Proof.Counts
import FloodProofsTerrioCodec.Proof.Loops

/-! Proof plan — `LenCounts`: `compute_length_counts`, H2b
Strategy: The loop goes from the root's index down to 0. Entries from node `j` on hold depths
(`DepthsStored`), the counts satisfy `Counts`. `deepest_open_level` stops because the level it looks
for exists. No count overflows, because none exceeds the number of leaves.
Definitions: `DepthsStored`
Lemmas: `deepest_open_level_spec` · `cnt_splitAt` · `DepthsStored.step` · `Counts.le_total` ·
`compute_length_counts_loop_spec` · `compute_length_counts_spec` (all 6 proved; 0 open)
first_unjustified_step: that the lowered `compute_length_counts`, whose inner loop is the function
`deepest_open_level`, does what terrio's text does (compared by `check` in
`rust_src/src/huffman/tests.rs`, not proved).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

theorem deepest_open_level_spec (lc : Array U32 16#usize) (M : U32) (hM : M.val ≤ 15)
    (h : ∃ l, 1 ≤ l ∧ l < M.val ∧ cnt lc l ≠ 0) (h0 : cnt lc 0 = 0) :
    deepest_open_level lc M ⦃ d => 1 ≤ d.val ∧ d.val < M.val ∧ cnt lc d.val ≠ 0 ⦄ := by
  unfold deepest_open_level deepest_open_level_loop
  apply loop.spec_decr_nat (measure := fun d => d.val)
    (inv := fun d => d.val ≤ M.val ∧ ∃ l, 1 ≤ l ∧ l < d.val ∧ cnt lc l ≠ 0)
  · rintro d ⟨hd, l, hl1, hld, hl⟩
    simp only [deepest_open_level_loop.body, lift, bind_ok]
    step as ⟨d1, hd1⟩
    step as ⟨x, hx⟩
    have hx' : x.val = cnt lc d1.val := by
      rw [cnt, hx, List.Inhabited_getElem_eq_getElem! _ _ (by simp; omega)]
      simp
    split
    · rename_i hne
      simp only [WP.spec_ok]
      have h1 : cnt lc d1.val ≠ 0 := by
        rw [← hx']; intro h
        exact bne_iff_ne.1 hne (UScalar.eq_of_val_eq h)
      refine ⟨?_, by omega, h1⟩
      by_contra h2
      rw [show d1.val = 0 by omega] at h1
      exact h1 h0
    · rename_i hne
      simp only [WP.spec_ok]
      have h1 : cnt lc d1.val = 0 := by
        rw [← hx']
        by_contra h
        exact hne (bne_iff_ne.2 fun h' => h (by rw [h']; rfl))
      refine ⟨by omega, ⟨l, hl1, ?_, hl⟩, by omega⟩
      by_contra h2
      rw [show l = d1.val by omega] at hl
      exact hl h1
  · exact ⟨le_refl _, h⟩

theorem cnt_splitAt (lc : Array U32 16#usize) (d d' : Usize) (x y : U32) (hd : d.val + 1 < 16)
    (hd' : d'.val = d.val + 1) (hx : x.val = cnt lc d.val - 1) (hy : y.val = cnt lc (d.val + 1) + 2) :
    cnt ((lc.set d x).set d' y) = splitAt (cnt lc) d.val := by
  funext l
  have hlen : lc.val.length = 16 := by simp
  unfold cnt splitAt
  simp only [Array.set_val_eq, hd']
  by_cases h1 : l = d.val
  · rw [ite_eq_left h1, getElem!_set_ne' _ _ _ _ (by omega), h1,
      getElem!_set_eq' _ _ _ (by omega), hx]
    rfl
  · rw [ite_eq_right h1]
    by_cases h2 : l = d.val + 1
    · rw [ite_eq_left h2, h2, getElem!_set_eq' _ _ _ (by simp; omega), hy]; rfl
    · rw [ite_eq_right h2, getElem!_set_ne' _ _ _ _ (by omega), getElem!_set_ne' _ _ _ _ (by omega)]

/-- The entries of the tree after the depths of nodes `j..=root` are stored. -/
structure DepthsStored (a0 : List U32) (root j : Nat) (a : List U32) : Prop where
  len : a.length = a0.length
  todo : ∀ k, k < j → a[k]! = a0[k]!
  done : ∀ k, j ≤ k → k ≤ root → topAt a k = depth (topAt a0) root k
  sym : ∀ k, symAt a k = symAt a0 k

theorem DepthsStored.step {a0 a : List U32} {root j : Nat} (h : DepthsStored a0 root (j + 1) a)
    (hj : j < a0.length) (v : U32) (hv : v.val = depth (topAt a0) root j * 1024 + (a0[j]!).val % 1024) :
    DepthsStored a0 root j (a.set j v) := by
  have hlen := h.len
  have hs : ∀ k, k ≠ j → (a.set j v)[k]! = a[k]! := fun k hk =>
    getElem!_set_ne' _ _ _ _ (fun h' => hk h'.symm)
  have hj' : (a.set j v)[j]! = v := getElem!_set_eq' _ _ _ (by omega)
  refine ⟨by simp [hlen], fun k hk => ?_, fun k hk hkr => ?_, fun k => ?_⟩
  · rw [hs k (by omega)]; exact h.todo k (by omega)
  · by_cases hkj : k = j
    · subst hkj; rw [topAt, hj', hv]; omega
    · rw [topAt, hs k hkj]; exact h.done k (by omega) hkr
  · by_cases hkj : k = j
    · subst hkj; rw [symAt, hj', hv, symAt]; omega
    · rw [symAt, hs k hkj]; exact h.sym k

theorem Counts.le_total {par : Nat → Nat} {root M j : Nat} {c : Nat → Nat}
    (h : Counts par root M j c) (l : Nat) : c l ≤ root - j + 2 := by
  by_cases h0 : l = 0
  · rw [h0, h.zero]; omega
  by_cases h1 : M < l
  · rw [h.high l h1]; omega
  rw [← h.total]
  exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

theorem compute_length_counts_loop_spec (a0 : List U32) (root : Nat) (M : U32)
    (ht : TreeFn (topAt a0) root) (hroot : root < a0.length) (hM : 1 ≤ M.val ∧ M.val ≤ 15)
    (hfit : root + 2 ≤ 2 ^ M.val) (a : Slice U32) (lc : Array U32 16#usize) (n : Usize)
    (hn : n.val = root) (ha : DepthsStored a0 root root a.val)
    (hc : Counts (topAt a0) root M.val root (cnt lc)) :
    compute_length_counts_loop 1023#u32 ⟨{ start := 0#usize, «end» := n }⟩ a lc M
    ⦃ a' lc' => DepthsStored a0 root 0 a'.val ∧ Counts (topAt a0) root M.val 0 (cnt lc') ⦄ := by
  have h15 : 2 ^ M.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hM.2
  unfold compute_length_counts_loop
  apply rev_range_loop (inv := fun j (p : Slice U32 × Array U32 16#usize) => j ≤ root ∧
    DepthsStored a0 root j p.1.val ∧ Counts (topAt a0) root M.val j (cnt p.2))
  · rintro j k ⟨a, lc⟩ hjk ⟨hjr, ha, hc⟩
    simp only at ha hc
    have hkr : k.val < root := by omega
    have hlen := ha.len
    have hup := ht.up k.val hkr
    have hdep := depth_lt ht hkr
    have hdle := depth_le ht root k.val (by omega) (by omega)
    simp only [compute_length_counts_loop.body, rev_next_succ hjk, bind_ok, uncurry_apply_pair,
      NUM_SYMBOL_BITS_eq, lift]
    step as ⟨x, hx⟩
    have hx' : x = a0[k.val]! := by
      rw [← ha.todo k.val (by omega), hx, List.Inhabited_getElem_eq_getElem! _ _ (by omega)]
    apply WP.spec_bind (u32_top x)
    intro i2 hi2
    have hi2' : i2.val = topAt a0 k.val := by rw [hi2, hx', topAt]
    step as ⟨y, hy⟩
    have hy' : y.val / 1024 = depth (topAt a0) root (topAt a0 k.val) := by
      rw [← ha.done _ (by omega) hup.2, topAt, hy, List.Inhabited_getElem_eq_getElem! _ _ (by
        rw [u32_to_usize]; omega), u32_to_usize, hi2']
    apply WP.spec_bind (u32_top y)
    intro pd hpd
    rw [hy'] at hpd
    step as ⟨d, hd⟩
    have hd' : d.val = depth (topAt a0) root k.val := by rw [hd, hpd, hdep]
    apply WP.spec_bind (u32_shl d (by omega))
    intro i5 hi5
    step as ⟨s, hs⟩
    have hs' : DepthsStored a0 root k.val s.val := by
      rw [hs, Slice.set_val_eq]
      apply (hjk ▸ ha).step (by omega)
      rw [u32_or' (by rw [u32_and_mask]; omega) (by omega), u32_and_mask, hi5, hd', hx']
    have hopen : (if d ≥ M then deepest_open_level lc M else ok d)
        ⦃ e => 1 ≤ e.val ∧ e.val < M.val ∧ cnt lc e.val ≠ 0 ∧
          (depth (topAt a0) root (j.val - 1) < M.val → e.val = depth (topAt a0) root (j.val - 1)) ⦄ := by
      rw [show j.val - 1 = k.val by omega]
      split
      · rename_i hge
        have hge' : M.val ≤ d.val := by scalar_tac
        apply WP.spec_mono (deepest_open_level_spec lc M hM.2
          (hc.exists_open (by omega) hjr hfit) hc.zero)
        rintro e ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3, fun h => absurd h (by omega)⟩
      · rename_i hge
        have hlt : d.val < M.val := by scalar_tac
        have := hc.pos ht (by omega) hjr (by rw [show j.val - 1 = k.val by omega]; omega)
        rw [show j.val - 1 = k.val by omega, ← hd'] at this
        simp only [WP.spec_ok]
        exact ⟨this.1, hlt, this.2, fun _ => hd'⟩
    apply WP.spec_bind hopen
    rintro e ⟨he1, heM, hce, hlow⟩
    have hcast := u32_to_usize e
    have hle := hc.le_total (e.val + 1)
    step as ⟨u, hu⟩
    have hu' : u.val = cnt lc e.val := by
      rw [cnt, hu, List.Inhabited_getElem_eq_getElem! _ _ (by simp; omega), hcast]
    step as ⟨u1, hu1⟩
    step as ⟨lc1, hlc1⟩
    step as ⟨e1, he1'⟩
    step as ⟨v, hv⟩
    rw [hcast] at he1'
    have hv' : v.val = cnt lc (e.val + 1) := by
      rw [hv, List.Inhabited_getElem_eq_getElem! _ _ (by simp; omega), he1', hlc1,
        Array.set_val_eq, getElem!_set_ne' _ _ _ _ (by omega), cnt]
    step as ⟨w, hw⟩
    step as ⟨lc2, hlc2⟩
    refine ⟨_, rfl, by omega, hs', ?_⟩
    simp only [hlc2, hlc1]
    rw [cnt_splitAt lc _ e1 u1 w (by omega) (by omega) (by rw [hcast, ← hu']; exact hu1)
      (by rw [hcast, ← hv', hw]), hcast]
    have := hc.step ht (by omega) hjr he1 heM hce hlow
    rwa [show j.val - 1 = k.val by omega] at this
  · rintro ⟨a, lc⟩ ⟨_, ha, hc⟩
    simp only [compute_length_counts_loop.body, rev_next_zero, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, ha, hc⟩
  · exact ⟨by omega, by rw [hn]; exact ha, by rw [hn]; exact hc⟩

theorem compute_length_counts_spec (a : Slice U32) (root : Usize) (lc : Array U32 16#usize)
    (M : U32) (ht : TreeFn (topAt a.val) root.val) (hroot : root.val < a.val.length)
    (hM : 1 ≤ M.val ∧ M.val ≤ 15) (hfit : root.val + 2 ≤ 2 ^ M.val) :
    compute_length_counts a root lc M
    ⦃ a' lc' => DepthsStored a.val root.val 0 a'.val ∧
      Counts (topAt a.val) root.val M.val 0 (cnt lc') ⦄ := by
  unfold compute_length_counts
  simp only [lift, bind_ok, SYMBOL_MASK_eq, Array.to_slice_mut]
  step as ⟨s1, hs1, hs1'⟩
  step as ⟨a1, ha1⟩
  step as ⟨x, hx⟩
  step as ⟨s2, hs2⟩
  step as ⟨it, hit⟩
  obtain ⟨it⟩ := it
  simp only at hit
  subst hit
  have h16 : lc.to_slice.length = 16 := by simp
  rw [h16] at hs1 hs1'
  have hv : a1.val = (List.replicate 16 0#u32).set 1 2#u32 := by
    rw [ha1, Array.set_val_eq, Array.from_slice_val _ _ hs1, hs1']; rfl
  apply compute_length_counts_loop_spec a.val root.val M ht hroot hM hfit s2 a1 root rfl
  · rw [hs2, Slice.set_val_eq]
    refine DepthsStored.step ⟨rfl, fun _ _ => rfl, fun k h1 h2 => absurd h1 (by omega),
      fun _ => rfl⟩ hroot _ ?_
    rw [u32_and_mask, depth_root, hx, List.Inhabited_getElem_eq_getElem! _ _ hroot]
    omega
  · apply Counts.init hM.1
    · rw [cnt, hv]; rfl
    · intro l hl
      rw [cnt, hv, getElem!_set_ne' _ _ _ _ (fun h => hl h.symm)]
      by_cases h : l < 16
      · rw [← List.Inhabited_getElem_eq_getElem! _ _ (by simpa using h), List.getElem_replicate]; rfl
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

end FloodProofsTerrioCodec
