import FloodProofsTerrioCodec.Proof.Steps

/-! Proof plan — `DecodeKernels`: the inner loops of the predictor-2 decoder
Strategy: The decoder adds in place. The invariant: below `i` the input's samples are the
differences of the current row's, from `i` on the row is still the input. `add_sub_mod` turns the
sum modulo `256 ^ N` that the code computes into the difference that `RowDiff2` asks for.
Definitions: `AccRow`
Lemmas: `add_sub_mod` · `leNat_block_lt` · `acc_row_u8_spec` · `acc_row_u16_spec` ·
`acc_row_u32_spec` · `acc_row_u64_spec` (all 6 proved; 0 open)
first_unjustified_step: that Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate the
`acc_row` kernels of `rust_src/src/tiff_predictor/lowered.rs` faithfully (trusted, not
kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.tiff_predictor.lowered

namespace FloodProofsTerrioCodec

/-! ### Predictor 2, decoder: the four `acc_row` kernels -/

/-- What the `acc_row` kernel for samples of `N` bytes computes: the row whose differences it was
given. -/
def AccRow (N : Nat) (f : Slice U8 → Usize → Usize → Usize → Result (Slice U8)) : Prop :=
  ∀ (r : Slice U8) (w spp size : Usize), size.val = N → r.val.length = w.val * spp.val * N →
    f r w spp size ⦃ out => out.val.length = r.val.length ∧ ∀ i, i < w.val * spp.val →
      leNat (block N r.val i) =
        if i < spp.val then leNat (block N out.val i)
        else (leNat (block N out.val i) + 256 ^ N - leNat (block N out.val (i - spp.val)))
          % 256 ^ N ⦄

/-- Adding and then subtracting modulo `M` gives the number back. -/
theorem add_sub_mod {M x p y : Nat} (hx : x < M) (hp : p < M) (hy : y = (x + p) % M) :
    x = (y + M - p) % M := by
  subst hy
  by_cases h : x + p < M
  · rw [Nat.mod_eq_of_lt h, show x + p + M - p = x + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  · have h1 : (x + p) % M = x + p - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, show x + p - M + M - p = x by omega, Nat.mod_eq_of_lt hx]

theorem leNat_block_lt (N : Nat) (l : List U8) (i : Nat) : leNat (block N l i) < 256 ^ N :=
  lt_of_lt_of_le (leNat_lt _) (Nat.pow_le_pow_right (by norm_num) (by simp [block]))

set_option hygiene false in
/-- The four kernels are copies of one macro; so are their proofs. -/
macro "acc_row_tac " n:num body:ident : tactic => `(tactic| (
  apply range_loop (inv := fun k r' => spp.val ≤ k ∧ r'.val.length = r.val.length ∧
    ∀ j, j < n.val → leNat (block $n r.val j) =
      if j < spp.val ∨ k ≤ j then leNat (block $n r'.val j)
      else (leNat (block $n r'.val j) + 256 ^ $n - leNat (block $n r'.val (j - spp.val)))
          % 256 ^ $n)
  · rintro i i' r' hi hi' ⟨hst, hlen', hinv⟩
    have hspp : 0 < spp.val := by
      rcases Nat.eq_zero_or_pos spp.val with h | h
      · rw [h, Nat.mul_zero] at hn; omega
      · exact h
    simp only [$body:ident, next_lt hi hi', bind_ok, uncurry_apply_pair]
    step*
    all_goals try scalar_tac
    refine ⟨_, rfl, by omega, by simp [s2_post2, hlen'], fun j hj => ?_⟩
    have hlen4 : s4.val.length = $n := by simp [s4_post, s3_post]
    rw [s2_post2]
    simp only [Slice.setSlice!, Slice.from_val]
    have hsame := block_setSlice_same $n r'.val s4.val i.val _ a_post hlen4 (by omega)
    have hne := fun j => block_setSlice_ne $n r'.val s4.val i.val _ j a_post hlen4
    by_cases hji : j = i.val
    · subst hji
      have hc : cur.val = leNat (block $n r'.val i.val) := by
        rw [cur_post, r2_post1 _ r2_post, s1_post, slice_eq_block $n _ _ _ _ a_post (by omega)]
      have hp : prev.val = leNat (block $n r'.val (i.val - spp.val)) := by
        rw [prev_post, r1_post1 _ r1_post, s_post,
          slice_eq_block $n _ (i.val - spp.val) _ _ (by omega) (by omega)]
      have hri := hinv i.val hj
      rw [ite_eq_left (by omega)] at hri
      rw [ite_eq_right (by omega), hsame, hne _ (by omega), hri]
      refine add_sub_mod (leNat_block_lt _ _ _) (leNat_block_lt _ _ _) ?_
      rw [s4_post, s3_post, Array.val_to_slice, a3_post, i4_post, hc, hp]
    · rw [hne j hji, hinv j hj]
      by_cases hc : j < spp.val ∨ i.val ≤ j
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
      · rw [ite_eq_right hc, ite_eq_right (by omega), hne _ (by omega)]
  · rintro i r' hi ⟨hst, hlen', hinv⟩
    simp only [$body:ident, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨r', rfl, hlen', fun j hj => ?_⟩
    rw [hinv j hj]
    simp only [show ¬ (i.val ≤ j) by omega, or_false]
  · refine ⟨le_refl _, rfl, fun i hi => ?_⟩
    simp only [lt_or_ge i spp.val, ite_true]))

theorem acc_row_u8_spec : AccRow 1 acc_row_u8 := by
  intro r w spp size hsize hlen
  obtain rfl : size = 1#usize := UScalar.eq_of_val_eq hsize
  unfold acc_row_u8 acc_row_u8_loop
  step as ⟨n, hn⟩
  rw [← hn] at hlen ⊢
  acc_row_tac 1 acc_row_u8_loop.body
theorem acc_row_u16_spec : AccRow 2 acc_row_u16 := by
  intro r w spp size hsize hlen
  obtain rfl : size = 2#usize := UScalar.eq_of_val_eq hsize
  unfold acc_row_u16 acc_row_u16_loop
  step as ⟨n, hn⟩
  rw [← hn] at hlen ⊢
  acc_row_tac 2 acc_row_u16_loop.body
theorem acc_row_u32_spec : AccRow 4 acc_row_u32 := by
  intro r w spp size hsize hlen
  obtain rfl : size = 4#usize := UScalar.eq_of_val_eq hsize
  unfold acc_row_u32 acc_row_u32_loop
  step as ⟨n, hn⟩
  rw [← hn] at hlen ⊢
  acc_row_tac 4 acc_row_u32_loop.body
theorem acc_row_u64_spec : AccRow 8 acc_row_u64 := by
  intro r w spp size hsize hlen
  obtain rfl : size = 8#usize := UScalar.eq_of_val_eq hsize
  unfold acc_row_u64 acc_row_u64_loop
  step as ⟨n, hn⟩
  rw [← hn] at hlen ⊢
  acc_row_tac 8 acc_row_u64_loop.body

end FloodProofsTerrioCodec
