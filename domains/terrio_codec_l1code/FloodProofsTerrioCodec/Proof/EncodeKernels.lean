import FloodProofsTerrioCodec.Proof.Steps

/-! Proof plan — `EncodeKernels`: the encoder's inner loops
Strategy: The kernels for 1, 2, 4 and 8 bytes are copies of one Rust macro, so each group has one
proof, a tactic macro run four (`diff_row`) or three (`split_plane`) times. The invariant of
`range_loop`: the samples below `i` hold the result, the others what they held before.
Definitions: `DiffRow` · `SplitPlane`
Lemmas: `diff_row_u8_spec` · `diff_row_u16_spec` · `diff_row_u32_spec` · `diff_row_u64_spec` ·
`split_plane_u16_spec` · `split_plane_u32_spec` · `split_plane_u64_spec` · `diff_bytes_spec` (all 8
proved; 0 open)
first_unjustified_step: that Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate the
kernels of `rust_src/src/tiff_predictor/lowered.rs` faithfully (trusted, not kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.tiff_predictor.lowered

namespace FloodProofsTerrioCodec

/-! ### Predictor 2, encoder: the four `diff_row` kernels -/

/-- What the `diff_row` kernel for samples of `N` bytes computes. -/
def DiffRow (N : Nat) (f : Slice U8 → Slice U8 → Usize → Usize → Result (Slice U8)) : Prop :=
  ∀ (row src : Slice U8) (rs stride : Usize), row.val.length = rs.val * N →
    src.val.length = rs.val * N →
    f row src rs stride ⦃ out => out.val.length = rs.val * N ∧
      ∀ i, i < rs.val → leNat (block N out.val i) =
        if i < stride.val then leNat (block N row.val i)
        else (leNat (block N src.val i) + 256 ^ N - leNat (block N src.val (i - stride.val)))
          % 256 ^ N ⦄

set_option hygiene false in
/-- The four kernels are copies of one macro; so are their proofs. -/
macro "diff_row_tac " n:num body:ident : tactic => `(tactic| (
  apply range_loop (inv := fun k r => stride.val ≤ k ∧ r.val.length = rs.val * $n ∧
    ∀ i, i < rs.val → leNat (block $n r.val i) =
      if i < stride.val ∨ k ≤ i then leNat (block $n row.val i)
      else (leNat (block $n src.val i) + 256 ^ $n - leNat (block $n src.val (i - stride.val)))
          % 256 ^ $n)
  · rintro i i' r hi hi' ⟨hst, hlen, hinv⟩
    simp only [$body:ident, next_lt hi hi', bind_ok, uncurry_apply_pair]
    step*
    all_goals try scalar_tac
    refine ⟨_, rfl, by omega, by simp [s2_post2, hlen], fun j hj => ?_⟩
    have hlen4 : s4.val.length = $n := by simp [s4_post, s3_post]
    rw [s2_post2]
    simp only [Slice.setSlice!, Slice.from_val]
    by_cases hji : j = i.val
    · subst hji
      have hc : c.val = leNat (block $n src.val i.val) := by
        rw [c_post, r_post1 _ r_post, s_post, slice_eq_block $n _ _ _ _ i1_post (by omega)]
      have hp : p.val = leNat (block $n src.val (i.val - stride.val)) := by
        rw [p_post, r1_post1 _ r1_post, s1_post,
          slice_eq_block $n _ (i.val - stride.val) _ _ (by omega) (by omega)]
      rw [block_setSlice_same $n _ _ _ _ i1_post hlen4 (by omega), ite_eq_right (by omega), s4_post,
        s3_post, Array.val_to_slice, a2_post, i9_post, hc, hp]
    · rw [block_setSlice_ne $n _ _ _ _ _ i1_post hlen4 hji, hinv j hj]
      by_cases hc : j < stride.val ∨ i.val ≤ j
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
      · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · rintro i r hi ⟨hst, hlen, hinv⟩
    simp only [$body:ident, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨r, rfl, hlen, fun j hj => ?_⟩
    rw [hinv j hj]
    simp only [show ¬ (i.val ≤ j) by omega, or_false]
  · refine ⟨le_refl _, hr, fun i hi => ?_⟩
    simp only [lt_or_ge i stride.val, ite_true]))

theorem diff_row_u8_spec : DiffRow 1 diff_row_u8 := by
  intro row src rs stride hr hs
  unfold diff_row_u8 diff_row_u8_loop
  diff_row_tac 1 diff_row_u8_loop.body
theorem diff_row_u16_spec : DiffRow 2 diff_row_u16 := by
  intro row src rs stride hr hs
  unfold diff_row_u16 diff_row_u16_loop
  diff_row_tac 2 diff_row_u16_loop.body
theorem diff_row_u32_spec : DiffRow 4 diff_row_u32 := by
  intro row src rs stride hr hs
  unfold diff_row_u32 diff_row_u32_loop
  diff_row_tac 4 diff_row_u32_loop.body
theorem diff_row_u64_spec : DiffRow 8 diff_row_u64 := by
  intro row src rs stride hr hs
  unfold diff_row_u64 diff_row_u64_loop
  diff_row_tac 8 diff_row_u64_loop.body

/-! ### Predictor 3, encoder: the byte planes and their differences -/

/-- What the `split_plane` kernel for samples of `N` bytes computes: byte `b` of each sample. -/
def SplitPlane (N : Nat) (f : Slice U8 → Slice U8 → Usize → Usize → Result (Slice U8)) : Prop :=
  ∀ (plane row : Slice U8) (rs b : Usize), plane.val.length = rs.val →
    row.val.length = rs.val * N → b.val < N →
    f plane row rs b ⦃ out => out.val.length = rs.val ∧
      ∀ i, i < rs.val → out.val[i]! = row.val[i * N + b.val]! ⦄

set_option hygiene false in
/-- The three kernels are copies of one macro; so are their proofs. -/
macro "split_plane_tac " n:num body:ident : tactic => `(tactic| (
  apply range_loop (inv := fun k p => p.val.length = rs.val ∧
    ∀ i, i < k → i < rs.val → p.val[i]! = row.val[i * $n + b.val]!)
  · rintro i i' p hi hi' ⟨hlen, hinv⟩
    simp only [$body:ident, next_lt hi hi', bind_ok, uncurry_apply_pair]
    step*
    all_goals try scalar_tac
    refine ⟨_, rfl, by simp [s2_post, hlen], fun j hj hj' => ?_⟩
    simp only [s2_post, Slice.set_val_eq]
    by_cases hji : j = i.val
    · subst hji
      rw [getElem!_set_eq' _ _ _ (by omega)]
      apply UScalar.eq_of_val_eq
      rw [i6_post, UScalar.cast_val_eq, i5_post, s1_post, r_post1 _ r_post, s_post,
        slice_eq_block $n _ _ _ _ i1_post (by omega), i4_post, Nat.shiftRight_eq_div_pow, pow_mul]
      have := leNat_byte (block $n row.val i.val) b.val (by rw [block_length _ _ _ (by omega)]; exact hb)
      rw [block_getElem! _ _ _ _ hb] at this
      simpa using this
    · rw [getElem!_set_ne' _ _ _ _ (fun h => hji h.symm), hinv j (by omega) hj']
  · rintro i p hi ⟨hlen, hinv⟩
    simp only [$body:ident, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨p, rfl, hlen, fun j hj => hinv j (by omega) hj⟩
  · exact ⟨hp, fun i hi => absurd hi (by simp)⟩))

theorem split_plane_u16_spec : SplitPlane 2 split_plane_u16 := by
  intro plane row rs b hp hr hb
  unfold split_plane_u16 split_plane_u16_loop
  split_plane_tac 2 split_plane_u16_loop.body
theorem split_plane_u32_spec : SplitPlane 4 split_plane_u32 := by
  intro plane row rs b hp hr hb
  unfold split_plane_u32 split_plane_u32_loop
  split_plane_tac 4 split_plane_u32_loop.body
theorem split_plane_u64_spec : SplitPlane 8 split_plane_u64 := by
  intro plane row rs b hp hr hb
  unfold split_plane_u64 split_plane_u64_loop
  split_plane_tac 8 split_plane_u64_loop.body

theorem diff_bytes_spec (row src : Slice U8) (stride : Usize)
    (hs : src.val.length = row.val.length) (hst : stride.val ≤ row.val.length) :
    diff_bytes row src stride ⦃ out => out.val.length = row.val.length ∧
      ∀ j, j < row.val.length → (out.val[j]!).val =
        if j < stride.val then (src.val[j]!).val
        else ((src.val[j]!).val + 256 - (src.val[j - stride.val]!).val) % 256 ⦄ := by
  unfold diff_bytes
  step*
  have hat : «at» = stride := by
    apply UScalar.eq_of_val_eq
    rw [at_post, core.cmp.impls.OrdUsize.min_val]
    simpa using hst
  subst hat
  clear at_post
  have hlen1 : s1.val.length = «at».val := s1_post1
  unfold diff_bytes_loop
  apply range_loop (inv := fun k r => «at».val ≤ k ∧ r.val.length = row.val.length ∧
    ∀ j, j < k → j < row.val.length → (r.val[j]!).val =
      if j < «at».val then (src.val[j]!).val
      else ((src.val[j]!).val + 256 - (src.val[j - «at».val]!).val) % 256)
  · rintro i i' r hi hi' ⟨hai, hlen, hinv⟩
    have hi_ : i.val < row.val.length := by simpa using hi
    simp only [diff_bytes_loop.body, next_lt hi hi', bind_ok, uncurry_apply_pair]
    step*
    refine ⟨_, rfl, by omega, by simp [s_post, hlen], fun j hj hj' => ?_⟩
    simp only [s_post, Slice.set_val_eq]
    by_cases hji : j = i.val
    · subst hji
      rw [getElem!_set_eq' _ _ _ (by omega), ite_eq_right (by omega), i4_post, i1_post, i3_post,
        List.Inhabited_getElem_eq_getElem!, List.Inhabited_getElem_eq_getElem!, i2_post, pow_one]
      all_goals omega
    · rw [getElem!_set_ne' _ _ _ _ (fun h => hji h.symm), hinv j (by omega) hj']
  · rintro i r hi ⟨hai, hlen, hinv⟩
    have hi_ : row.val.length ≤ i.val := by simpa using hi
    simp only [diff_bytes_loop.body, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨r, rfl, hlen, fun j hj => hinv j (by omega) hj⟩
  · refine ⟨le_refl _, by simp [s_post2], fun j hj hj' => ?_⟩
    rw [ite_eq_left hj, s_post2, s2_post, List.getElem!_setSlice!_middle _ _ _ _ (by omega),
      s1_post, List.slice_zero_j, Nat.sub_zero, getElem!_take' _ _ _ hj]

end FloodProofsTerrioCodec
