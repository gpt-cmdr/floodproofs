import FloodProofsTerrioCodec.Spec.Predictor
import FloodProofsTerrioCodec.Proof.Predictor

/-! `Predictor` non-vacuity witnesses and concrete point checks.

* `predictor2Args_witness`, `predictor3Args_witness`, `floatRowArgs_witness`: the hypothesis
  bundles hold for realistic arguments (a 256-pixel row of three 8-byte samples; a row of two
  4-byte samples with work buffers that hold something else than the row).
* `*_point*`: concrete buffers pushed through the EXTRACTED functions. Each follows from the
  corresponding headline specification and the fact that it determines the output (the extracted
  loops are not evaluated by the kernel).
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

open terrio_codec.tiff_predictor.lowered

theorem predictor2Args_witness :
    ∃ w spp size rowSamples : Usize, Predictor2Args w spp size rowSamples ∧
      0 < w.val * spp.val * size.val ∧ 1 < spp.val :=
  ⟨256#usize, 3#usize, 8#usize, 768#usize,
    ⟨by simp, by simp, by simp; scalar_tac⟩, by simp, by simp⟩

theorem predictor3Args_witness :
    ∃ w spp size rowSamples : Usize, Predictor3Args w spp size rowSamples ∧
      0 < w.val * spp.val * size.val ∧ 1 < spp.val :=
  ⟨256#usize, 3#usize, 8#usize, 768#usize,
    ⟨by simp, by simp, by simp; scalar_tac⟩, by simp, by simp⟩

theorem floatRowArgs_witness :
    ∃ (r tmp tmp' : Slice U8) (wc size row : Usize), FloatRowArgs r tmp tmp' wc size row ∧
      0 < row.val ∧ tmp ≠ tmp' :=
  ⟨bytes8 63#u8 1#u8 64#u8 128#u8 0#u8 0#u8 0#u8 0#u8,
    bytes8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8,
    bytes8 1#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8 0#u8, 2#usize, 4#usize, 8#usize,
    ⟨by simp, by simp, by simp [bytes8], by simp [bytes8], by simp [bytes8]⟩, by simp,
    fun h => by simpa [bytes8] using congrArg (fun s : Slice U8 => s.val) h⟩

/-! ### The rows of the point checks -/

theorem row_two : RowDiff2 2 1 [1#u8, 0#u8, 0#u8, 1#u8] [1#u8, 0#u8, 255#u8, 0#u8] := by
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [block, leNat]

theorem row_three : RowDiff3 4 2 1
    [0#u8, 0#u8, 128#u8, 63#u8, 0#u8, 0#u8, 0#u8, 64#u8]
    [63#u8, 1#u8, 64#u8, 128#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals simp [planeByte]

/-- A buffer of one row and less than another. -/
theorem onRows_one {n : Nat} {R : List U8 → List U8 → Prop} {l l' t : List U8} (hn : t.length < n)
    (hl : l.length = n) (hl' : l'.length = n) (h : R l l') : OnRows n R (l ++ t) (l' ++ t) := by
  have hdiv : (l ++ t).length / n = 1 := by
    rw [List.length_append, hl, Nat.add_div_left _ (by omega), Nat.div_eq_of_lt hn]
  refine ⟨by simp [hl, hl'], fun c hc => ?_, ?_⟩
  · have hc0 : c = 0 := by
      by_contra hne
      have : 2 * n ≤ (c + 1) * n := Nat.mul_le_mul_right n (by omega)
      simp only [List.length_append, hl] at hc
      omega
    have e : ∀ m : List U8, m.length = n → block n (m ++ t) c = m := fun m hm => by
      simp [block, hc0, ← hm]
    rwa [e l hl, e l' hl']
  · rw [hdiv, Nat.one_mul, List.drop_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.drop_eq_nil_of_le (by omega)]

theorem args2 : Predictor2Args 2#usize 1#usize 2#usize 2#usize :=
  ⟨by simp, by simp, by simp; scalar_tac⟩

theorem args3 : Predictor3Args 2#usize 1#usize 4#usize 2#usize :=
  ⟨by simp, by simp, by simp; scalar_tac⟩

theorem predictor2_encode_point :
    apply_predictor (bytes4 1#u8 0#u8 0#u8 1#u8) 2#u16 2#usize 1#usize 2#usize
      = ok (bytes4 1#u8 0#u8 255#u8 0#u8) := by
  obtain ⟨enc, he, h⟩ := spec_exists_ok (predictor2_encode_spec args2 (bytes4 1#u8 0#u8 0#u8 1#u8))
  have hp : OnRows (2 * 1 * 2) (RowDiff2 2 1) (bytes4 1#u8 0#u8 0#u8 1#u8).val
      (bytes4 1#u8 0#u8 255#u8 0#u8).val := by
    simpa [bytes4] using onRows_one (n := 4) (t := []) (by simp) rfl rfl row_two
  rw [he, Slice.ext _ _ (OnRows.enc2 (w := 2) (spp := 1) (N := 2) h hp)]

theorem predictor2_encode_point_tail :
    apply_predictor (bytes5 1#u8 0#u8 0#u8 1#u8 7#u8) 2#u16 2#usize 1#usize 2#usize
      = ok (bytes5 1#u8 0#u8 255#u8 0#u8 7#u8) := by
  obtain ⟨enc, he, h⟩ := spec_exists_ok
    (predictor2_encode_spec args2 (bytes5 1#u8 0#u8 0#u8 1#u8 7#u8))
  have hp : OnRows (2 * 1 * 2) (RowDiff2 2 1) (bytes5 1#u8 0#u8 0#u8 1#u8 7#u8).val
      (bytes5 1#u8 0#u8 255#u8 0#u8 7#u8).val := by
    simpa [bytes5] using onRows_one (n := 4) (t := [7#u8]) (by simp) rfl rfl row_two
  rw [he, Slice.ext _ _ (OnRows.enc2 (w := 2) (spp := 1) (N := 2) h hp)]

theorem predictor2_decode_point :
    unpredict (bytes4 1#u8 0#u8 255#u8 0#u8) 2#usize 1#usize 2#usize 2#u16
      = ok (bytes4 1#u8 0#u8 0#u8 1#u8) := by
  have := predictor2_decode_encode args2 (bytes4 1#u8 0#u8 0#u8 1#u8)
  rwa [predictor2_encode_point, bind_ok] at this

theorem predictor3_encode_point :
    apply_predictor (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8)
      3#u16 2#usize 1#usize 4#usize
      = ok (bytes8 63#u8 1#u8 64#u8 128#u8 0#u8 0#u8 0#u8 0#u8) := by
  obtain ⟨enc, he, h⟩ := spec_exists_ok
    (predictor3_encode_spec args3 (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8))
  have hp : OnRows (2 * 1 * 4) (RowDiff3 4 (2 * 1) 1)
      (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8).val
      (bytes8 63#u8 1#u8 64#u8 128#u8 0#u8 0#u8 0#u8 0#u8).val := by
    simpa [bytes8] using onRows_one (n := 8) (t := []) (by simp) rfl rfl row_three
  rw [he, Slice.ext _ _ (OnRows.enc3 (w := 2) (spp := 1) (N := 4) h hp)]

theorem predictor3_decode_point :
    unpredict (bytes8 63#u8 1#u8 64#u8 128#u8 0#u8 0#u8 0#u8 0#u8)
      2#usize 1#usize 4#usize 3#u16
      = ok (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8) := by
  have := predictor3_decode_encode args3 (bytes8 0#u8 0#u8 128#u8 63#u8 0#u8 0#u8 0#u8 64#u8)
  rwa [predictor3_encode_point, bind_ok] at this

end FloodProofsTerrioCodec
