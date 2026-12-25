import FloodProofsTerrioCodec.Proof.EncodeKernels

/-! Proof plan — `EncodeRows`: one row of the encoder
Strategy: The loop over the byte planes is `range_loop` over `split_plane`: byte `b` of each sample
goes to plane `N - 1 - b`. `RowDiff2.of_kernel` and `RowDiff3.of_kernel` turn what the kernels
compute into the relations of `Spec/Predictor.lean`; the two row theorems split on the sample size.
Definitions: `SplitPlanes`
Lemmas: `split_planes_u16_spec` · `split_planes_u32_spec` · `split_planes_u64_spec` ·
`RowDiff2.of_kernel` · `RowDiff3.of_kernel` · `size_cases` · `encode_row2_spec` · `encode_row3_spec`
(all 8 proved; 0 open)
first_unjustified_step: that Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate
`encode_row` of `rust_src/src/tiff_predictor/lowered.rs` faithfully (trusted, not kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.tiff_predictor.lowered

namespace FloodProofsTerrioCodec

/-- What the `split_planes` kernel for samples of `N` bytes computes: the regrouped row. -/
def SplitPlanes (N : Nat) (f : Slice U8 → Slice U8 → Usize → Result (Slice U8)) : Prop :=
  ∀ (src row : Slice U8) (rs : Usize), src.val.length = rs.val * N →
    row.val.length = rs.val * N →
    f src row rs ⦃ out => out.val.length = rs.val * N ∧
      ∀ j, j < rs.val * N → out.val[j]! = planeByte N rs.val row.val j ⦄

set_option hygiene false in
/-- The three kernels are copies of one macro; so are their proofs. -/
macro "split_planes_tac " n:num body:ident plane:ident : tactic => `(tactic| (
  have hmul : ∀ q, q ≤ $n → q * rs.val ≤ rs.val * $n := fun q hq => by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hq
  apply range_loop (inv := fun k s => s.val.length = rs.val * $n ∧
    ∀ b, b < k → b < $n → ∀ i, i < rs.val →
      (block rs.val s.val ($n - 1 - b))[i]! = row.val[i * $n + b]!)
  · rintro b b' s' hb hb' ⟨hlen, hinv⟩
    have hb_ : b.val < $n := by simpa using hb
    simp only [$body:ident, next_lt hb hb', bind_ok, uncurry_apply_pair]
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    have hi1 : i1.val = $n - 1 - b.val := by omega
    have hmax := src.property
    have hq := hmul (i1.val + 1) (by omega)
    have hq' : (i1.val + 1) * rs.val = i1.val * rs.val + rs.val := Nat.succ_mul _ _
    step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    have hi3 : i3.val * rs.val = (i1.val + 1) * rs.val := by
      rw [show i3.val = i1.val + 1 by omega]
    step as ⟨i4, i4_post⟩
    have hi4 : i4.val = (i1.val + 1) * rs.val := by rw [i4_post, hi3]
    step as ⟨s, index_mut_back, s_post, s_post1, s_post2⟩
    have hle : (i1.val + 1) * rs.val ≤ s'.val.length := by
      rw [hlen]; exact hmul _ (by omega)
    have hsl : s.val.length = rs.val := by
      rw [s_post, slice_eq_block rs.val _ i1.val _ _ i2_post hi4, block_length _ _ _ hle]
    apply WP.spec_bind ($plane:ident s row rs b hsl hr hb_)
    rintro s1 ⟨hs1, hs1v⟩
    simp only [WP.spec_ok]
    refine ⟨_, rfl, by simp [s_post2, hlen], fun c hc hc' i' hi' => ?_⟩
    rw [s_post2]
    simp only [Slice.setSlice!, Slice.from_val]
    by_cases hcb : c = b.val
    · subst hcb
      rw [← hi1, block_setSlice_same rs.val _ _ _ _ i2_post hs1 hle, hs1v i' hi']
    · rw [block_setSlice_ne rs.val _ _ i1.val _ _ i2_post hs1 (by omega), hinv c (by omega) hc' i' hi']
  · rintro b s' hb ⟨hlen, hinv⟩
    have hb_ : $n ≤ b.val := by simpa using hb
    simp only [$body:ident, next_ge hb, bind_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨s', rfl, hlen, fun j hj => ?_⟩
    have hrs : 0 < rs.val := by rcases Nat.eq_zero_or_pos rs.val with h | h <;> [(rw [h] at hj; omega); exact h]
    have hi : j % rs.val < rs.val := Nat.mod_lt _ hrs
    have hdm := Nat.div_add_mod j rs.val
    have hq : j / rs.val < $n := Nat.div_lt_of_lt_mul hj
    unfold planeByte
    generalize j / rs.val = q at *
    have := hinv ($n - 1 - q) (by omega) (by omega) (j % rs.val) hi
    rw [block_getElem! _ _ _ _ hi, show $n - 1 - ($n - 1 - q) = q by omega,
      Nat.mul_comm q, hdm] at this
    exact this
  · exact ⟨hs, fun b hb => absurd hb (by simp)⟩))

theorem split_planes_u16_spec : SplitPlanes 2 split_planes_u16 := by
  intro src row rs hs hr
  unfold split_planes_u16 split_planes_u16_loop
  split_planes_tac 2 split_planes_u16_loop.body split_plane_u16_spec
theorem split_planes_u32_spec : SplitPlanes 4 split_planes_u32 := by
  intro src row rs hs hr
  unfold split_planes_u32 split_planes_u32_loop
  split_planes_tac 4 split_planes_u32_loop.body split_plane_u32_spec
theorem split_planes_u64_spec : SplitPlanes 8 split_planes_u64 := by
  intro src row rs hs hr
  unfold split_planes_u64 split_planes_u64_loop
  split_planes_tac 8 split_planes_u64_loop.body split_plane_u64_spec

/-! ### One row -/

/-- The kernels' result in the words of the Spec, predictor 2. -/
theorem RowDiff2.of_kernel {N rs s : Nat} {row out src : List U8} (hN : 0 < N)
    (hr : row.length = rs * N) (ho : out.length = rs * N) (hs : src = row)
    (h : ∀ i, i < rs → leNat (block N out i) =
        if i < s then leNat (block N row i)
        else (leNat (block N src i) + 256 ^ N - leNat (block N src (i - s))) % 256 ^ N) :
    RowDiff2 N s row out := by
  subst hs
  refine ⟨by omega, fun i hi => h i ?_⟩
  rw [hr] at hi
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_of_mul_le_mul_right hi hN)

/-- `diff_bytes` on the regrouped row, predictor 3. -/
theorem RowDiff3.of_kernel {N rs s : Nat} {row out src : List U8}
    (hr : row.length = rs * N) (ho : out.length = rs * N)
    (hs : ∀ j, j < rs * N → src[j]! = planeByte N rs row j)
    (h : ∀ j, j < rs * N → (out[j]!).val =
        if j < s then (src[j]!).val else ((src[j]!).val + 256 - (src[j - s]!).val) % 256) :
    RowDiff3 N rs s row out := by
  refine ⟨by omega, fun j hj => ?_⟩
  rw [hr] at hj
  rw [h j hj, hs j hj, hs (j - s) (by omega)]

theorem size_cases {size : Usize}
    (h : size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8) :
    size = 1#usize ∨ size = 2#usize ∨ size = 4#usize ∨ size = 8#usize := by
  rcases h with h | h | h | h
  · exact Or.inl (UScalar.eq_of_val_eq h)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
  · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
  · exact Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h)))

theorem encode_row2_spec (row src : Slice U8) (rs stride size : Usize)
    (hsize : size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    (hr : row.val.length = rs.val * size.val) (hs : src.val.length = rs.val * size.val) :
    encode_row row src 2#u16 rs stride size ⦃ row' src' =>
      RowDiff2 size.val stride.val row.val row'.val ∧ src'.val.length = src.val.length ⦄ := by
  have key : ∀ (N : Nat) (f : Slice U8 → Slice U8 → Usize → Usize → Result (Slice U8)),
      DiffRow N f → size.val = N → 0 < N →
      (do let src1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 src row
          let row1 ← f row src1 rs stride
          ok (row1, src1)) ⦃ row' src' =>
      RowDiff2 size.val stride.val row.val row'.val ∧ src'.val.length = src.val.length ⦄ := by
    intro N f hf hN h0
    step as ⟨src1, h1⟩
    subst src1
    rw [hN] at hr hs
    apply WP.spec_bind (hf row row rs stride hr hr)
    rintro out ⟨ho, hv⟩
    simp only [WP.spec_ok]
    rw [hN]
    exact ⟨RowDiff2.of_kernel h0 hr ho rfl hv, by omega⟩
  unfold encode_row
  rcases size_cases hsize with rfl | rfl | rfl | rfl
  · simpa using key 1 _ diff_row_u8_spec (by simp) (by omega)
  · simpa using key 2 _ diff_row_u16_spec (by simp) (by omega)
  · simpa using key 4 _ diff_row_u32_spec (by simp) (by omega)
  · simpa using key 8 _ diff_row_u64_spec (by simp) (by omega)

theorem encode_row3_spec (row src : Slice U8) (rs stride size : Usize)
    (hsize : size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    (hr : row.val.length = rs.val * size.val) (hs : src.val.length = rs.val * size.val)
    (hst : stride.val ≤ row.val.length) :
    encode_row row src 3#u16 rs stride size ⦃ row' src' =>
      RowDiff3 size.val rs.val stride.val row.val row'.val ∧
        src'.val.length = src.val.length ⦄ := by
  have key : ∀ (N : Nat) (f : Slice U8 → Slice U8 → Usize → Result (Slice U8)),
      SplitPlanes N f → size.val = N →
      (do let src1 ← f src row rs
          let row1 ← diff_bytes row src1 stride
          ok (row1, src1)) ⦃ row' src' =>
      RowDiff3 size.val rs.val stride.val row.val row'.val ∧
        src'.val.length = src.val.length ⦄ := by
    intro N f hf hN
    rw [hN] at hr hs
    apply WP.spec_bind (hf src row rs hs hr)
    rintro src1 ⟨h1, h2⟩
    apply WP.spec_bind (diff_bytes_spec row src1 stride (by omega) hst)
    rintro out ⟨ho, hv⟩
    simp only [WP.spec_ok]
    rw [hN]
    exact ⟨RowDiff3.of_kernel hr (by omega) h2 (fun j hj => hv j (by omega)), by omega⟩
  unfold encode_row
  rcases size_cases (Or.inr hsize) with rfl | rfl | rfl | rfl
  · simp at hsize
  · simpa using key 2 _ split_planes_u16_spec (by simp)
  · simpa using key 4 _ split_planes_u32_spec (by simp)
  · simpa using key 8 _ split_planes_u64_spec (by simp)

end FloodProofsTerrioCodec
