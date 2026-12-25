import FloodProofsTerrioCodec.Proof.DecodeRows

/-! Proof plan — `Buffers`: from one row to the buffer
Strategy: `RowsDone n k R l l'`: the first `k` rows of `l` and `l'` are related by `R`, the bytes
after them are equal. The three loops over rows keep it for every `R` that the row function
establishes, and at `k = len / n` it is `OnRows`. With an empty row nothing happens, and
`OnRows.zero` applies.
Definitions: `RowsDone`
Lemmas: `RowsDone.zero` · `RowsDone.next` · `RowsDone.step` · `RowsDone.onRows` · `row_fits` ·
`OnRows.zero` · `apply_predictor_loop_spec` · `unpredict_loop0_spec` · `unpredict_loop1_spec` ·
`spp_le_row` · `RowDiff2.nil` · `RowDiff3.nil` · `apply_predictor2_spec` · `apply_predictor3_spec` ·
`unpredict_two` · `unpredict_three` · `unpredict2_spec` · `unpredict3_spec` (all 18 proved; 0 open)
first_unjustified_step: that the scratch row can be allocated (`Proof/Predictor.lean`), then that
the lowered `apply_predictor` and `unpredict`, which these theorems are about, do what terrio's text
does (compared by `cargo test`, not proved).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.tiff_predictor.lowered

namespace FloodProofsTerrioCodec

/-! ### Rows of a buffer -/

/-- The state of a loop over the rows of a buffer after `k` rows: the first `k` rows are related
to the original ones by `R`, the rest is untouched. -/
def RowsDone (n k : Nat) (R : List U8 → List U8 → Prop) (l l' : List U8) : Prop :=
  l'.length = l.length ∧
  (∀ c, c < k → (c + 1) * n ≤ l.length → R (block n l c) (block n l' c)) ∧
  ∀ j, k * n ≤ j → l'[j]? = l[j]?

theorem RowsDone.zero (n : Nat) (R : List U8 → List U8 → Prop) (l : List U8) :
    RowsDone n 0 R l l :=
  ⟨rfl, fun _ hc => absurd hc (by omega), fun _ _ => rfl⟩

/-- The row the loop is about to work on is still the original one. -/
theorem RowsDone.next {n k : Nat} {R : List U8 → List U8 → Prop} {l l' : List U8}
    (h : RowsDone n k R l l') : block n l' k = block n l k :=
  block_congr n _ _ k fun _ _ => h.2.2 _ (by omega)

theorem RowsDone.step {n k : Nat} {R : List U8 → List U8 → Prop} {l l' s : List U8}
    (h : RowsDone n k R l l') (hk : (k + 1) * n ≤ l.length) (hs : s.length = n)
    (hR : R (block n l k) s) : RowsDone n (k + 1) R l (l'.setSlice! (k * n) s) := by
  obtain ⟨hl, h1, h2⟩ := h
  refine ⟨by simp [hl], fun c hc hc' => ?_, fun j hj => ?_⟩
  · by_cases hck : c = k
    · subst hck
      rw [block_setSlice_same n _ _ _ _ rfl hs (by omega)]
      exact hR
    · rw [block_setSlice_ne n _ _ _ _ _ rfl hs hck]
      exact h1 c (by omega) hc'
  · rw [setSlice_getElem?_out n _ _ k _ _ rfl hs (Or.inr hj)]
    refine h2 j (le_trans (Nat.mul_le_mul_right n (Nat.le_succ k)) hj)

theorem RowsDone.onRows {n k : Nat} {R : List U8 → List U8 → Prop} {l l' : List U8}
    (h : RowsDone n k R l l') (hn : 0 < n) (hk : k = l.length / n) : OnRows n R l l' := by
  obtain ⟨hl, h1, h2⟩ := h
  refine ⟨hl, fun c hc => h1 c ?_ hc, ?_⟩
  · rw [hk]; exact (Nat.le_div_iff_mul_le hn).2 hc
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_drop, h2 _ (by rw [hk]; omega)]

theorem row_fits {n k len : Nat} (hk : k < len / n) : (k + 1) * n ≤ len :=
  le_trans (Nat.mul_le_mul_right n hk) (Nat.div_mul_le_self len n)

/-- `R` holds on every row of no bytes, so a buffer cut into empty rows is unchanged. -/
theorem OnRows.zero {R : List U8 → List U8 → Prop} (l : List U8) (h : R [] []) :
    OnRows 0 R l l :=
  ⟨rfl, fun c _ => by simpa [block] using h, rfl⟩

/-- The encoder's loop over the rows, for any row relation `encode_row` establishes. -/
theorem apply_predictor_loop_spec (R : List U8 → List U8 → Prop) (predictor : U16)
    (rs stride size n : Usize) (hn : 0 < n.val)
    (hrow : ∀ row src : Slice U8, row.val.length = n.val → src.val.length = n.val →
      encode_row row src predictor rs stride size ⦃ row' src' =>
        row'.val.length = n.val ∧ R row.val row'.val ∧ src'.val.length = n.val ⦄)
    (buf : Slice U8) (src : alloc.vec.Vec U8) (hsrc : src.val.length = n.val) (rows : Usize)
    (hrows : rows.val = buf.val.length / n.val) :
    apply_predictor_loop { start := 0#usize, «end» := rows } buf predictor rs stride size n src
    ⦃ buf' => OnRows n.val R buf.val buf'.val ⦄ := by
  have hmax := buf.property
  unfold apply_predictor_loop
  apply range_loop (inv := fun k (p : Slice U8 × alloc.vec.Vec U8) =>
    RowsDone n.val k R buf.val p.1.val ∧ k ≤ rows.val ∧ p.2.val.length = n.val)
  · rintro c c' ⟨b, src⟩ hc hc' ⟨hinv, hk, hsl⟩
    simp only at hinv hsl
    have hfit : (c.val + 1) * n.val ≤ buf.val.length := row_fits (hrows ▸ hc)
    have hmul : (c.val + 1) * n.val = c.val * n.val + n.val := Nat.succ_mul _ _
    have hbl := hinv.1
    simp only [apply_predictor_loop.body, next_lt hc hc', bind_ok, uncurry_apply_pair]
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    have hi2 : i2.val = (c.val + 1) * n.val := by rw [i2_post, i1_post]
    step as ⟨s, index_mut_back, s_post, s_post1, s_post2⟩
    rw [slice_eq_block n.val _ c.val _ _ i_post hi2, hinv.next] at s_post
    have hsn : s.val.length = n.val := by rw [s_post, block_length _ _ _ hfit]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (hrow s src.slice hsn hsl)
    rintro ⟨s2, s3⟩ ⟨h1, h2, h3⟩
    simp only [WP.spec_ok, uncurry_apply_pair]
    refine ⟨_, rfl, ?_, hc, h3⟩
    rw [s_post] at h2
    simp only [s_post2, Slice.setSlice!, Slice.from_val, i_post]
    exact hinv.step hfit h1 h2
  · rintro c ⟨b, src⟩ hc ⟨hinv, hk, hsl⟩
    simp only [apply_predictor_loop.body, next_ge hc, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨b, rfl, hinv.onRows hn (by omega)⟩
  · exact ⟨RowsDone.zero _ _ _, by simp, hsrc⟩

/-- The decoder's loop for predictor 2, for any row relation `decode_row2` establishes. -/
theorem unpredict_loop0_spec (R : List U8 → List U8 → Prop) (w spp size n : Usize)
    (hn : 0 < n.val)
    (hrow : ∀ row : Slice U8, row.val.length = n.val →
      decode_row2 row w spp size ⦃ row' => row'.val.length = n.val ∧ R row.val row'.val ⦄)
    (buf : Slice U8) (rows : Usize) (hrows : rows.val = buf.val.length / n.val) :
    unpredict_loop0 { start := 0#usize, «end» := rows } buf w spp size n
    ⦃ buf' => OnRows n.val R buf.val buf'.val ⦄ := by
  have hmax := buf.property
  unfold unpredict_loop0
  apply range_loop (inv := fun k (b : Slice U8) =>
    RowsDone n.val k R buf.val b.val ∧ k ≤ rows.val)
  · rintro c c' b hc hc' ⟨hinv, hk⟩
    have hfit : (c.val + 1) * n.val ≤ buf.val.length := row_fits (hrows ▸ hc)
    have hmul : (c.val + 1) * n.val = c.val * n.val + n.val := Nat.succ_mul _ _
    have hbl := hinv.1
    simp only [unpredict_loop0.body, next_lt hc hc', bind_ok, uncurry_apply_pair]
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    have hi2 : i2.val = (c.val + 1) * n.val := by rw [i2_post, i1_post]
    step as ⟨s, index_mut_back, s_post, s_post1, s_post2⟩
    rw [slice_eq_block n.val _ c.val _ _ i_post hi2, hinv.next] at s_post
    have hsn : s.val.length = n.val := by rw [s_post, block_length _ _ _ hfit]
    apply WP.spec_bind (hrow s hsn)
    rintro s2 ⟨h1, h2⟩
    simp only [WP.spec_ok]
    refine ⟨_, rfl, ?_, hc⟩
    rw [s_post] at h2
    simp only [s_post2, Slice.setSlice!, Slice.from_val, i_post]
    exact hinv.step hfit h1 h2
  · rintro c b hc ⟨hinv, hk⟩
    simp only [unpredict_loop0.body, next_ge hc, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨b, rfl, hinv.onRows hn (by omega)⟩
  · exact ⟨RowsDone.zero _ _ _, by simp⟩

/-- The decoder's loop for predictor 3, for any row relation `decode_row3` establishes. -/
theorem unpredict_loop1_spec (R : List U8 → List U8 → Prop) (wc spp size n : Usize)
    (hn : 0 < n.val)
    (hrow : ∀ row tmp : Slice U8, row.val.length = n.val → tmp.val.length = n.val →
      decode_row3 row tmp wc spp size n ⦃ row' tmp' =>
        row'.val.length = n.val ∧ R row.val row'.val ∧ tmp'.val.length = n.val ⦄)
    (buf : Slice U8) (tmp : alloc.vec.Vec U8) (htmp : tmp.val.length = n.val) (rows : Usize)
    (hrows : rows.val = buf.val.length / n.val) :
    unpredict_loop1 { start := 0#usize, «end» := rows } buf spp size n wc tmp
    ⦃ buf' => OnRows n.val R buf.val buf'.val ⦄ := by
  have hmax := buf.property
  unfold unpredict_loop1
  apply range_loop (inv := fun k (p : Slice U8 × alloc.vec.Vec U8) =>
    RowsDone n.val k R buf.val p.1.val ∧ k ≤ rows.val ∧ p.2.val.length = n.val)
  · rintro c c' ⟨b, src⟩ hc hc' ⟨hinv, hk, hsl⟩
    simp only at hinv hsl
    have hfit : (c.val + 1) * n.val ≤ buf.val.length := row_fits (hrows ▸ hc)
    have hmul : (c.val + 1) * n.val = c.val * n.val + n.val := Nat.succ_mul _ _
    have hbl := hinv.1
    simp only [unpredict_loop1.body, next_lt hc hc', bind_ok, uncurry_apply_pair]
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    have hi2 : i2.val = (c.val + 1) * n.val := by rw [i2_post, i1_post]
    step as ⟨s, index_mut_back, s_post, s_post1, s_post2⟩
    rw [slice_eq_block n.val _ c.val _ _ i_post hi2, hinv.next] at s_post
    have hsn : s.val.length = n.val := by rw [s_post, block_length _ _ _ hfit]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (hrow s src.slice hsn hsl)
    rintro ⟨s2, s3⟩ ⟨h1, h2, h3⟩
    simp only [WP.spec_ok, uncurry_apply_pair]
    refine ⟨_, rfl, ?_, hc, h3⟩
    rw [s_post] at h2
    simp only [s_post2, Slice.setSlice!, Slice.from_val, i_post]
    exact hinv.step hfit h1 h2
  · rintro c ⟨b, src⟩ hc ⟨hinv, hk, hsl⟩
    simp only [unpredict_loop1.body, next_ge hc, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨b, rfl, hinv.onRows hn (by omega)⟩
  · exact ⟨RowsDone.zero _ _ _, by simp, htmp⟩

theorem spp_le_row {w spp size : Nat} (h : 0 < w * spp * size) : spp ≤ w * spp * size := by
  have h1 : 0 < size := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have h2 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  exact le_trans (Nat.le_mul_of_pos_left _ h2) (Nat.le_mul_of_pos_right _ h1)

theorem RowDiff2.nil (N s : Nat) (hN : 0 < N) : RowDiff2 N s [] [] :=
  ⟨rfl, fun i hi => by simp at hi; omega⟩

theorem RowDiff3.nil (N rs s : Nat) : RowDiff3 N rs s [] [] :=
  ⟨rfl, fun j hj => absurd hj (by simp)⟩

/-- Predictor 2, encoder, on a whole buffer. -/
theorem apply_predictor2_spec {w spp size rs : Usize} (h : Predictor2Args w spp size rs)
    (buf : Slice U8) :
    apply_predictor buf 2#u16 rs spp size ⦃ buf' =>
      OnRows (rs.val * size.val) (RowDiff2 size.val spp.val) buf.val buf'.val ⦄ := by
  have hfits := h.fits
  have hmax := buf.property
  have hsz : 0 < size.val := by have := h.size_ok; omega
  rw [← h.row_samples] at hfits
  unfold apply_predictor
  step as ⟨n, hn⟩
  rw [← hn]
  simp only [show ¬ (2#u16 < 2#u16) by simp, ite_false]
  split
  · rename_i h0
    subst h0
    simp only [WP.spec_ok]
    exact OnRows.zero _ (RowDiff2.nil _ _ hsz)
  · rename_i h0
    have hn0 : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (UScalar.eq_of_val_eq h) h0
      · exact h
    step as ⟨src, hs, hsl⟩
    step as ⟨rows, hrows⟩
    apply apply_predictor_loop_spec _ 2#u16 rs spp size n hn0 ?_ buf src (by simp [hs]) rows
      (by rw [hrows]; simp)
    intro row s hr hsr
    apply WP.spec_mono (encode_row2_spec row s rs spp size h.size_ok (by omega) (by omega))
    rintro ⟨out, s'⟩ ⟨h1, h2⟩
    exact ⟨by rw [h1.1, hr], h1, by omega⟩

/-- Predictor 3, encoder, on a whole buffer. -/
theorem apply_predictor3_spec {w spp size rs : Usize} (h : Predictor3Args w spp size rs)
    (buf : Slice U8) :
    apply_predictor buf 3#u16 rs spp size ⦃ buf' =>
      OnRows (rs.val * size.val) (RowDiff3 size.val rs.val spp.val) buf.val buf'.val ⦄ := by
  have hfits := h.fits
  have hmax := buf.property
  have hsz : 0 < size.val := by have := h.size_ok; omega
  have hrs := h.row_samples
  rw [← hrs] at hfits
  unfold apply_predictor
  step as ⟨n, hn⟩
  rw [← hn]
  simp only [show ¬ (3#u16 < 2#u16) by simp, ite_false]
  split
  · rename_i h0
    subst h0
    simp only [WP.spec_ok]
    exact OnRows.zero _ (RowDiff3.nil _ _ _)
  · rename_i h0
    have hn0 : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (UScalar.eq_of_val_eq h) h0
      · exact h
    step as ⟨src, hs, hsl⟩
    step as ⟨rows, hrows⟩
    apply apply_predictor_loop_spec _ 3#u16 rs spp size n hn0 ?_ buf src (by simp [hs]) rows
      (by rw [hrows]; simp)
    intro row s hr hsr
    have hst : spp.val ≤ row.val.length := by
      rw [hr, hn, hrs]
      rw [hn, hrs] at hn0
      exact spp_le_row hn0
    apply WP.spec_mono (encode_row3_spec row s rs spp size h.size_ok (by omega) (by omega) hst)
    rintro ⟨out, s'⟩ ⟨h1, h2⟩
    exact ⟨by rw [h1.1, hr], h1, by omega⟩

theorem unpredict_two (data : Slice U8) (w spp size : Usize) :
    unpredict data w spp size 2#u16 = (do
      let i ← w * spp
      let row ← i * size
      if row = 0#usize then ok data
      else do
        let i2 ← Slice.len data / row
        unpredict_loop0 { start := 0#usize, «end» := i2 } data w spp size row) := rfl

theorem unpredict_three (data : Slice U8) (w spp size : Usize) :
    unpredict data w spp size 3#u16 = (do
      let i ← w * spp
      let row ← i * size
      if row = 0#usize then ok data
      else do
        let tmp ← alloc.vec.from_elem_global core.clone.CloneU8 0#u8 row
        let i2 ← Slice.len data / row
        unpredict_loop1 { start := 0#usize, «end» := i2 } data spp size row i tmp) := rfl

/-- Predictor 2, decoder, on a whole buffer. -/
theorem unpredict2_spec {w spp size rs : Usize} (h : Predictor2Args w spp size rs)
    (buf : Slice U8) :
    unpredict buf w spp size 2#u16 ⦃ buf' =>
      OnRows (rs.val * size.val) (fun r r' => RowDiff2 size.val spp.val r' r)
        buf.val buf'.val ⦄ := by
  have hfits := h.fits
  have hmax := buf.property
  have hsz : 0 < size.val := by have := h.size_ok; omega
  have hrs := h.row_samples
  have h1 : w.val * spp.val ≤ Usize.max :=
    le_trans (Nat.le_mul_of_pos_right _ hsz) hfits
  rw [unpredict_two]
  step as ⟨wc, hwc⟩
  rw [← hwc] at hfits
  step as ⟨n, hn⟩
  rw [hrs, ← hwc, ← hn]
  split
  · rename_i h0
    subst h0
    simp only [WP.spec_ok]
    exact OnRows.zero _ (RowDiff2.nil _ _ hsz)
  · rename_i h0
    have hn0 : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (UScalar.eq_of_val_eq h) h0
      · exact h
    step as ⟨rows, hrows⟩
    apply unpredict_loop0_spec _ w spp size n hn0 ?_ buf rows (by rw [hrows]; simp)
    intro row hr
    apply WP.spec_mono (decode_row2_spec row w spp size h.size_ok (by rw [hr, hn, hwc]))
    intro out hh
    exact ⟨by rw [← hh.1, hr], hh⟩

/-- Predictor 3, decoder, on a whole buffer. -/
theorem unpredict3_spec {w spp size rs : Usize} (h : Predictor3Args w spp size rs)
    (buf : Slice U8) :
    unpredict buf w spp size 3#u16 ⦃ buf' =>
      OnRows (rs.val * size.val) (fun r r' => RowDiff3 size.val rs.val spp.val r' r)
        buf.val buf'.val ⦄ := by
  have hfits := h.fits
  have hmax := buf.property
  have hsz : 0 < size.val := by have := h.size_ok; omega
  have hrs := h.row_samples
  have h1 : w.val * spp.val ≤ Usize.max :=
    le_trans (Nat.le_mul_of_pos_right _ hsz) hfits
  rw [unpredict_three]
  step as ⟨wc, hwc⟩
  rw [← hwc] at hfits
  step as ⟨n, hn⟩
  rw [hrs, ← hwc, ← hn]
  split
  · rename_i h0
    subst h0
    simp only [WP.spec_ok]
    exact OnRows.zero _ (RowDiff3.nil _ _ _)
  · rename_i h0
    have hn0 : 0 < n.val := by
      rcases Nat.eq_zero_or_pos n.val with h | h
      · exact absurd (UScalar.eq_of_val_eq h) h0
      · exact h
    have hspp : 0 < spp.val ∧ spp.val ≤ n.val := by
      rw [hn, hwc] at hn0 ⊢
      exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn0, spp_le_row hn0⟩
    step as ⟨tmp, ht, htl⟩
    step as ⟨rows, hrows⟩
    apply unpredict_loop1_spec _ wc spp size n hn0 ?_ buf tmp (by simp [ht]) rows
      (by rw [hrows]; simp)
    intro row t hr ht
    apply WP.spec_mono (decode_row3_spec row t wc spp size n h.size_ok hn hr ht hspp)
    rintro ⟨out, t'⟩ ⟨h1, h2⟩
    exact ⟨by rw [← h1.1, hr], h1, h2⟩

end FloodProofsTerrioCodec
