import FloodProofsTerrioCodec.Proof.DecodeKernels
import FloodProofsTerrioCodec.Proof.EncodeRows

/-! Proof plan — `DecodeRows`: one row of the decoder
Strategy: General path: `sum_row` leaves the sums along the row in `tmp`, `join_row` gathers each
sample's bytes from the planes. Split-chain path (`float_planes`): the sum up to byte `j` is
`psum (j + 1)` modulo 256; `plane_starts` gives each chain the sum before its plane and `add_column`
adds one byte to each. Both end in `RowDiff3` between output and input.
Definitions: `SumsOf` · `JoinRow` · `psum`
Lemmas: `sum_row_spec` · `plane_bytes_spec` · `getElem!_reverse'` · `U16_load_be_step` ·
`U32_load_be_step` · `U64_load_be_step` · `join_row_u16_spec` · `join_row_u32_spec` ·
`join_row_u64_spec` · `planeByte_of_blocks` · `idx_lt` · `psum_succ` · `psum_block` ·
`plane_sum_spec` · `plane_starts_spec` · `add_column_spec` · `float_planes_spec` ·
`decode_row2_spec` · `float_planes_row` · `float_row_fast_spec` · `float_row_sequential_spec` ·
`decode_row3_spec` (all 22 proved; 0 open)
first_unjustified_step: that Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate
`decode_row2` and `decode_row3` of `rust_src/src/tiff_predictor/lowered.rs` faithfully (trusted, not
kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.tiff_predictor.lowered

namespace FloodProofsTerrioCodec

/-! ### Predictor 3, decoder: the general path -/

/-- `t` holds the running sums of `r` at distance `s`: `r` is `t`'s differences. -/
def SumsOf (s : Nat) (r t : List U8) : Prop :=
  ∀ j, j < r.length → (r[j]!).val =
    if j < s then (t[j]!).val else ((t[j]!).val + 256 - (t[j - s]!).val) % 256

theorem sum_row_spec (tmp r : Slice U8) (spp row : Usize) (hr : r.val.length = row.val)
    (ht : tmp.val.length = row.val) (hs : spp.val = 1 ∨ (0 < spp.val ∧ spp.val ≤ row.val)) :
    sum_row tmp r spp row ⦃ t => t.val.length = row.val ∧ SumsOf spp.val r.val t.val ⦄ := by
  unfold sum_row
  split
  · rename_i h1
    subst h1
    unfold sum_row_loop0
    apply range_loop (inv := fun k (p : Slice U8 × U8) => p.1.val.length = row.val ∧
      (p.2.val = if k = 0 then 0 else (p.1.val[k - 1]!).val) ∧
      ∀ j, j < k → j < row.val → (r.val[j]!).val =
        if j < 1 then (p.1.val[j]!).val
        else ((p.1.val[j]!).val + 256 - (p.1.val[j - 1]!).val) % 256)
    · rintro i i' ⟨t, sum⟩ hi hi' ⟨hlen, hsum, hinv⟩
      simp only at hlen hsum hinv
      simp only [sum_row_loop0.body, next_lt hi hi', bind_ok, uncurry_apply_pair]
      step*
      refine ⟨_, rfl, by simp [s_post, hlen], ?_, fun j hj hj' => ?_⟩
      · simp only [s_post, Slice.set_val_eq, Nat.add_sub_cancel]
        rw [getElem!_set_eq' _ _ _ (by omega), ite_eq_right (by omega)]
      simp only [s_post, Slice.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [getElem!_set_eq' _ _ _ (by omega), ← List.Inhabited_getElem_eq_getElem! _ _ (by omega),
          ← i1_post]
        by_cases h0 : i.val = 0
        · rw [ite_eq_left h0] at hsum
          rw [ite_eq_left (by omega), sum1_post, hsum]
          have := U8_lt i1
          omega
        · rw [ite_eq_right h0] at hsum
          rw [ite_eq_right (by omega), getElem!_set_ne' _ _ _ _ (by omega), ← hsum]
          exact add_sub_mod (U8_lt _) (U8_lt _) (by rw [sum1_post, Nat.add_comm]; rfl)
      · rw [getElem!_set_ne' _ _ _ _ (fun h => hji h.symm), hinv j (by omega) hj']
        by_cases h0 : j < 1
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, getElem!_set_ne' _ _ _ _ (by omega)]
    · rintro i ⟨t, sum⟩ hi ⟨hlen, hsum, hinv⟩
      simp only [sum_row_loop0.body, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact ⟨t, rfl, hlen, fun j hj => hinv j (by omega) (by omega)⟩
    · exact ⟨ht, by simp, fun j hj => absurd hj (by simp)⟩
  · rename_i h1
    have hs' : 0 < spp.val ∧ spp.val ≤ row.val := by
      rcases hs with h | h
      · exact absurd (UScalar.eq_of_val_eq h) h1
      · exact h
    step*
    have hlen1 : s1.val.length = spp.val := s1_post1
    unfold sum_row_loop1
    apply range_loop (inv := fun k (t : Slice U8) => spp.val ≤ k ∧ t.val.length = row.val ∧
      ∀ j, j < k → j < row.val → (r.val[j]!).val =
        if j < spp.val then (t.val[j]!).val
        else ((t.val[j]!).val + 256 - (t.val[j - spp.val]!).val) % 256)
    · rintro i i' t hi hi' ⟨hk, hlen, hinv⟩
      simp only [sum_row_loop1.body, next_lt hi hi', bind_ok, uncurry_apply_pair]
      step*
      refine ⟨_, rfl, by omega, by simp [s_post, hlen], fun j hj hj' => ?_⟩
      simp only [s_post, Slice.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [getElem!_set_eq' _ _ _ (by omega), ← List.Inhabited_getElem_eq_getElem! _ _ (by omega),
          ← i1_post, ite_eq_right (by omega), getElem!_set_ne' _ _ _ _ (by omega)]
        refine add_sub_mod (U8_lt _) (U8_lt _) ?_
        rw [i4_post, i3_post, List.Inhabited_getElem_eq_getElem! _ _ (by omega), i2_post]
        rfl
      · rw [getElem!_set_ne' _ _ _ _ (fun h => hji h.symm), hinv j (by omega) hj']
        by_cases h0 : j < spp.val
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, getElem!_set_ne' _ _ _ _ (by omega)]
    · rintro i t hi ⟨hk, hlen, hinv⟩
      simp only [sum_row_loop1.body, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact ⟨t, rfl, hlen, fun j hj => hinv j (by omega) (by omega)⟩
    · refine ⟨le_refl _, by simp [s_post2, ht], fun j hj hj' => ?_⟩
      rw [ite_eq_left hj, s_post2, s2_post, List.getElem!_setSlice!_middle _ _ _ _ (by omega),
        s1_post, List.slice_zero_j, Nat.sub_zero, getElem!_take' _ _ _ hj]

theorem plane_bytes_spec (N : Usize) (tmp : Slice U8) (wc v : Usize)
    (ht : tmp.val.length = wc.val * N.val) (hv : v.val < wc.val) :
    plane_bytes N tmp wc v ⦃ be => ∀ b, b < N.val → be.val[b]! = tmp.val[b * wc.val + v.val]! ⦄ := by
  unfold plane_bytes plane_bytes_loop
  apply range_loop (inv := fun k (be : Array U8 N) =>
    ∀ b, b < k → b < N.val → be.val[b]! = tmp.val[b * wc.val + v.val]!)
  · rintro b b' be hb hb' hinv
    have hmul : b.val * wc.val + wc.val ≤ wc.val * N.val := by
      rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb
    simp only [plane_bytes_loop.body, next_lt hb hb', bind_ok, uncurry_apply_pair]
    step*
    refine ⟨_, rfl, fun c hc hc' => ?_⟩
    simp only [a_post, Array.set_val_eq]
    by_cases hcb : c = b.val
    · subst hcb
      rw [getElem!_set_eq' _ _ _ (by simpa using hb), i2_post,
        List.Inhabited_getElem_eq_getElem! _ _ (by omega), i1_post, i_post]
    · rw [getElem!_set_ne' _ _ _ _ (fun h => hcb h.symm), hinv c (by omega) hc']
  · rintro b be hb hinv
    simp only [plane_bytes_loop.body, next_ge hb, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨be, rfl, fun j hj => hinv j (by omega) hj⟩
  · exact fun b hb => absurd hb (by simp)

theorem getElem!_reverse' (l : List U8) (n c : Nat) (hl : l.length = n) (h : c < n) :
    l.reverse[c]! = l[n - 1 - c]! := by
  subst hl
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_reverse h]

@[step] theorem U16_load_be_step (a : Array U8 2#usize) :
    lift (core.num.U16.from_be_bytes a) ⦃ c => c.val = leNat a.val.reverse ⦄ := by
  simp only [lift, WP.spec_ok, U16_from_be]
@[step] theorem U32_load_be_step (a : Array U8 4#usize) :
    lift (core.num.U32.from_be_bytes a) ⦃ c => c.val = leNat a.val.reverse ⦄ := by
  simp only [lift, WP.spec_ok, U32_from_be]
@[step] theorem U64_load_be_step (a : Array U8 8#usize) :
    lift (core.num.U64.from_be_bytes a) ⦃ c => c.val = leNat a.val.reverse ⦄ := by
  simp only [lift, WP.spec_ok, U64_from_be]

/-- What the `join_row` kernel for samples of `N` bytes computes: the samples whose byte planes it
was given. -/
def JoinRow (N : Nat) (f : Slice U8 → Slice U8 → Usize → Result (Slice U8)) : Prop :=
  ∀ (r tmp : Slice U8) (wc : Usize), r.val.length = wc.val * N → tmp.val.length = wc.val * N →
    f r tmp wc ⦃ out => out.val.length = wc.val * N ∧
      ∀ v, v < wc.val → ∀ c, c < N → (block N out.val v)[c]! = tmp.val[(N - 1 - c) * wc.val + v]! ⦄

set_option hygiene false in
/-- The three kernels are copies of one macro; so are their proofs. -/
macro "join_row_tac " n:num body:ident : tactic => `(tactic| (
  apply range_loop (inv := fun k r => r.val.length = wc.val * $n ∧
    ∀ v, v < k → v < wc.val → ∀ c, c < $n →
      (block $n r.val v)[c]! = tmp.val[($n - 1 - c) * wc.val + v]!)
  · rintro v v' r hv hv' ⟨hlen, hinv⟩
    simp only [$body:ident, next_lt hv hv', bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (plane_bytes_spec _ tmp wc v (by simpa using ht) hv)
    intro a ha
    step*
    all_goals try (rw [s2_post]; scalar_tac)
    have hsv : s.val = a.val.reverse := leNat_inj _ _ (by simp) (by rw [s_post, i_post])
    have hlen3 : s3.val.length = $n := by simp [s3_post, s2_post]
    refine ⟨_, rfl, by simp [s1_post2, hlen], fun u hu hu' c hc => ?_⟩
    rw [s1_post2]
    simp only [Slice.setSlice!, Slice.from_val]
    by_cases huv : u = v.val
    · subst huv
      rw [block_setSlice_same $n _ _ _ _ i1_post hlen3 (by omega), s3_post, s2_post,
        Array.val_to_slice, hsv, getElem!_reverse' _ $n c (by simp) hc, ha _ (by simp <;> omega)]
    · rw [block_setSlice_ne $n _ _ _ _ _ i1_post hlen3 huv, hinv u (by omega) hu' c hc]
  · rintro v r hv ⟨hlen, hinv⟩
    simp only [$body:ident, next_ge hv, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨r, rfl, hlen, fun u hu => hinv u (by omega) hu⟩
  · exact ⟨hr, fun v hv => absurd hv (by simp)⟩))

theorem join_row_u16_spec : JoinRow 2 join_row_u16 := by
  intro r tmp wc hr ht
  unfold join_row_u16 join_row_u16_loop
  join_row_tac 2 join_row_u16_loop.body
theorem join_row_u32_spec : JoinRow 4 join_row_u32 := by
  intro r tmp wc hr ht
  unfold join_row_u32 join_row_u32_loop
  join_row_tac 4 join_row_u32_loop.body
theorem join_row_u64_spec : JoinRow 8 join_row_u64 := by
  intro r tmp wc hr ht
  unfold join_row_u64 join_row_u64_loop
  join_row_tac 8 join_row_u64_loop.body

/-- A row whose block `v` holds byte `v` of each plane, last plane first, regroups to the planes. -/
theorem planeByte_of_blocks {α : Type} {N wc : Nat} {out : List U8} (g : U8 → α) (f : Nat → α)
    (h : ∀ v, v < wc → ∀ c, c < N → g (block N out v)[c]! = f ((N - 1 - c) * wc + v))
    {j : Nat} (hj : j < wc * N) : g (planeByte N wc out j) = f j := by
  have hwc : 0 < wc := by
    rcases Nat.eq_zero_or_pos wc with h | h
    · rw [h] at hj; omega
    · exact h
  have hi : j % wc < wc := Nat.mod_lt _ hwc
  have hdm := Nat.div_add_mod j wc
  have hq : j / wc < N := Nat.div_lt_of_lt_mul hj
  unfold planeByte
  generalize j / wc = q at *
  have := h (j % wc) hi (N - 1 - q) (by omega)
  rw [block_getElem! _ _ _ _ (by omega), show N - 1 - (N - 1 - q) = q by omega,
    Nat.mul_comm q, hdm] at this
  exact this

/-! ### Predictor 3, decoder: the fast path for one sample a pixel -/

theorem idx_lt {b N v wc : Nat} (hb : b < N) (hv : v < wc) : b * wc + v < wc * N := by
  have := Nat.mul_le_mul_right wc (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul, Nat.mul_comm N] at this
  omega

/-- The sum of the first `k` bytes. -/
def psum (l : List U8) (k : Nat) : Nat := ((l.take k).map (·.val)).sum

theorem psum_succ (l : List U8) (k : Nat) (h : k < l.length) :
    psum l (k + 1) = psum l k + (l[k]!).val := by
  rw [psum, psum, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append,
    List.Inhabited_getElem_eq_getElem! _ _ h]
  simp

theorem psum_block (l : List U8) (n b : Nat) :
    psum l (b * n) + psum (block n l b) n = psum l ((b + 1) * n) := by
  rw [Nat.succ_mul, psum, psum, psum, block, List.take_take, Nat.min_self, List.take_add,
    List.map_append, List.sum_append]

theorem plane_sum_spec (plane : Slice U8) (before : U8) :
    plane_sum plane before
    ⦃ a => a.val = (before.val + psum plane.val plane.val.length) % 256 ⦄ := by
  unfold plane_sum plane_sum_loop
  apply range_loop (inv := fun k (a : U8) => k ≤ plane.val.length ∧
    a.val = (before.val + psum plane.val k) % 256)
  · rintro i i' a hi hi' ⟨hk, hinv⟩
    have hi_ : i.val < plane.val.length := by simpa using hi
    simp only [plane_sum_loop.body, next_lt hi hi', bind_ok, uncurry_apply_pair]
    step*
    refine ⟨_, rfl, by omega, ?_⟩
    rw [a1_post, hinv, i1_post, List.Inhabited_getElem_eq_getElem! _ _ hi_, psum_succ _ _ hi_]
    omega
  · rintro i a hi ⟨hk, hinv⟩
    have hi_ : plane.val.length ≤ i.val := by simpa using hi
    simp only [plane_sum_loop.body, next_ge hi, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨a, rfl, by rw [hinv, show i.val = plane.val.length by omega]⟩
  · refine ⟨by simp, ?_⟩
    have := U8_lt before
    simp only [psum]
    simp

theorem plane_starts_spec (N : Usize) (planes : Slice U8) (wc : Usize)
    (hp : planes.val.length = wc.val * N.val) :
    plane_starts N planes wc
    ⦃ sums => ∀ b, b < N.val → (sums.val[b]!).val = psum planes.val (b * wc.val) % 256 ⦄ := by
  have hmul : ∀ q, q ≤ N.val → q * wc.val ≤ wc.val * N.val := fun q hq => by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hq
  have hmax := planes.property
  unfold plane_starts plane_starts_loop
  apply range_loop (inv := fun k (p : Array U8 N × U8) =>
    p.2.val = psum planes.val (k * wc.val) % 256 ∧
    ∀ b, b < k → b < N.val → (p.1.val[b]!).val = psum planes.val (b * wc.val) % 256)
  · rintro b b' ⟨sums, before⟩ hb hb' ⟨hbef, hinv⟩
    simp only at hbef hinv
    have h1 := hmul b.val (by omega)
    have h2 := hmul (b.val + 1) hb
    simp only [plane_starts_loop.body, next_lt hb hb', bind_ok, uncurry_apply_pair]
    step*
    have hi2 : i2.val = (b.val + 1) * wc.val := by rw [i2_post, i1_post]
    have hs := slice_eq_block wc.val planes.val b.val _ _ i_post hi2
    apply WP.spec_bind (plane_sum_spec s before)
    intro before1 hb1
    simp only [WP.spec_ok]
    refine ⟨_, rfl, ?_, fun c hc hc' => ?_⟩
    · rw [hb1, s_post, hs, block_length _ _ _ (by omega), hbef, Nat.mod_add_mod, psum_block]
    · simp only [a_post, Array.set_val_eq]
      by_cases hcb : c = b.val
      · subst hcb
        rw [getElem!_set_eq' _ _ _ (by simpa using hb), hbef]
      · rw [getElem!_set_ne' _ _ _ _ (fun h => hcb h.symm), hinv c (by omega) hc']
  · rintro b ⟨sums, before⟩ hb ⟨hbef, hinv⟩
    simp only [plane_starts_loop.body, next_ge hb, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨sums, rfl, fun j hj => hinv j (by omega) hj⟩
  · exact ⟨by simp [psum], fun b hb => absurd hb (by simp)⟩

theorem add_column_spec {N : Usize} (sums : Array U8 N) (planes : Slice U8) (wc v : Usize)
    (hp : planes.val.length = wc.val * N.val) (hv : v.val < wc.val) :
    add_column sums planes wc v ⦃ sums' => ∀ b, b < N.val → (sums'.val[b]!).val =
      ((sums.val[b]!).val + (planes.val[b * wc.val + v.val]!).val) % 256 ⦄ := by
  unfold add_column add_column_loop
  apply range_loop (inv := fun k (s : Array U8 N) => ∀ b, b < N.val → (s.val[b]!).val =
    if b < k then ((sums.val[b]!).val + (planes.val[b * wc.val + v.val]!).val) % 256
    else (sums.val[b]!).val)
  · rintro b b' s hb hb' hinv
    have hmul : b.val * wc.val + wc.val ≤ wc.val * N.val := by
      rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb
    simp only [add_column_loop.body, next_lt hb hb', bind_ok, uncurry_apply_pair]
    step*
    refine ⟨_, rfl, fun c hc => ?_⟩
    simp only [a_post, Array.set_val_eq]
    by_cases hcb : c = b.val
    · subst hcb
      rw [getElem!_set_eq' _ _ _ (by simpa using hb), ite_eq_left (by omega), i4_post, i_post,
        i3_post, List.Inhabited_getElem_eq_getElem! _ _ (by simpa using hb),
        List.Inhabited_getElem_eq_getElem! _ _ (by omega), hinv _ hc, ite_eq_right (by omega),
        i2_post, i1_post]
      rfl
    · rw [getElem!_set_ne' _ _ _ _ (fun h => hcb h.symm), hinv c hc]
      by_cases h : c < b.val
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rintro b s hb hinv
    simp only [add_column_loop.body, next_ge hb, bind_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨s, rfl, fun j hj => ?_⟩
    rw [hinv j hj, ite_eq_left (by omega)]
  · exact fun b hb => by simp

theorem float_planes_spec (N : Usize) (planes out : Slice U8) (wc : Usize)
    (hp : planes.val.length = wc.val * N.val) (ho : out.val.length = wc.val * N.val) :
    float_planes N planes out wc ⦃ out' => out'.val.length = wc.val * N.val ∧
      ∀ v, v < wc.val → ∀ c, c < N.val → ((block N.val out'.val v)[c]!).val =
        psum planes.val ((N.val - 1 - c) * wc.val + v + 1) % 256 ⦄ := by
  unfold float_planes
  apply WP.spec_bind (plane_starts_spec N planes wc hp)
  intro sums hsums
  unfold float_planes_loop
  apply range_loop (inv := fun k (p : Slice U8 × Array U8 N) => p.1.val.length = wc.val * N.val ∧
    (∀ b, b < N.val → (p.2.val[b]!).val = psum planes.val (b * wc.val + k) % 256) ∧
    ∀ v, v < k → v < wc.val → ∀ c, c < N.val → ((block N.val p.1.val v)[c]!).val =
        psum planes.val ((N.val - 1 - c) * wc.val + v + 1) % 256)
  · rintro v v' ⟨o, sm⟩ hv hv' ⟨hlen, hsm, hinv⟩
    simp only at hlen hsm hinv
    simp only [float_planes_loop.body, next_lt hv hv', bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (add_column_spec sm planes wc v hp hv)
    intro sums1 hs1
    have hmul : v.val * N.val + N.val ≤ wc.val * N.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
    have hmul' : (v.val + 1) * N.val = v.val * N.val + N.val := Nat.succ_mul _ _
    have hmax := o.property
    step as ⟨i, i_post⟩
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    have hi2 : i2.val = (v.val + 1) * N.val := by rw [i2_post, i1_post]
    step as ⟨o1, index_mut_back, o1_post, o1_post1, o1_post2⟩
    step as ⟨s, s_post⟩
    have hsl : s.val = sums1.val := by rw [s_post, Array.val_to_slice]
    step as ⟨o2, o2_post⟩
    · rw [s_post]; scalar_tac
    simp only [lift, bind_ok, WP.spec_ok]
    have ho3 : (core.slice.Slice.reverse o2).val = sums1.val.reverse := by
      simp [core.slice.Slice.reverse, o2_post, hsl]
    generalize core.slice.Slice.reverse o2 = o3 at *
    have ho3l : o3.val.length = N.val := by simp [ho3]
    refine ⟨_, rfl, by simp [o1_post2, hlen], fun b hb => ?_, fun u hu hu' c hc => ?_⟩
    · rw [hs1 b hb, hsm b hb, Nat.mod_add_mod, ← Nat.add_assoc, psum_succ _ _ (by
        rw [hp]; exact idx_lt hb hv)]
    · simp only [o1_post2, Slice.setSlice!, Slice.from_val]
      by_cases huv : u = v.val
      · subst huv
        rw [block_setSlice_same N.val _ _ _ _ i_post ho3l (by omega), ho3,
          getElem!_reverse' _ N.val c (by simp) hc, hs1 _ (by omega), hsm _ (by omega),
          Nat.mod_add_mod, psum_succ _ _ (by
            rw [hp]; exact idx_lt (by omega) hv)]
      · rw [block_setSlice_ne N.val _ _ _ _ _ i_post ho3l huv, hinv u (by omega) hu' c hc]
  · rintro v ⟨o, sm⟩ hv ⟨hlen, hsm, hinv⟩
    simp only [float_planes_loop.body, next_ge hv, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨o, rfl, hlen, fun u hu => hinv u (by omega) hu⟩
  · exact ⟨ho, fun b hb => by rw [hsums b hb]; rfl, fun v hv => absurd hv (by simp)⟩

/-! ### Rows -/

theorem decode_row2_spec (r : Slice U8) (w spp size : Usize)
    (hsize : size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    (hr : r.val.length = w.val * spp.val * size.val) :
    decode_row2 r w spp size ⦃ out => RowDiff2 size.val spp.val out.val r.val ⦄ := by
  have key : ∀ (N : Nat) (f : Slice U8 → Usize → Usize → Usize → Result (Slice U8)),
      AccRow N f → size.val = N → 0 < N →
      f r w spp size ⦃ out => RowDiff2 size.val spp.val out.val r.val ⦄ := by
    intro N f hf hN h0
    rw [hN] at hr
    apply WP.spec_mono (hf r w spp size hN hr)
    rintro out ⟨ho, hv⟩
    rw [hN]
    refine ⟨ho.symm, fun i hi => hv i ?_⟩
    rw [ho, hr] at hi
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_of_mul_le_mul_right hi h0)
  unfold decode_row2
  rcases size_cases hsize with rfl | rfl | rfl | rfl
  · simpa using key 1 _ acc_row_u8_spec (by simp) (by omega)
  · simpa using key 2 _ acc_row_u16_spec (by simp) (by omega)
  · simpa using key 4 _ acc_row_u32_spec (by simp) (by omega)
  · simpa using key 8 _ acc_row_u64_spec (by simp) (by omega)

theorem float_planes_row (N : Usize) (r out : Slice U8) (wc : Usize)
    (hr : r.val.length = wc.val * N.val) (ho : out.val.length = wc.val * N.val) :
    float_planes N r out wc ⦃ out' => RowDiff3 N.val wc.val 1 out'.val r.val ⦄ := by
  apply WP.spec_mono (float_planes_spec N r out wc hr ho)
  rintro out' ⟨hl, hb⟩
  have hpb : ∀ j, j < wc.val * N.val →
      (planeByte N.val wc.val out'.val j).val = psum r.val (j + 1) % 256 := fun j hj =>
    planeByte_of_blocks (·.val) (fun k => psum r.val (k + 1) % 256) hb hj
  refine ⟨by omega, fun j hj => ?_⟩
  rw [hl] at hj
  have hrj := U8_lt (r.val[j]!)
  rw [hpb j hj, psum_succ _ _ (by omega)]
  by_cases h0 : j < 1
  · obtain rfl : j = 0 := by omega
    rw [ite_eq_left h0, show psum r.val 0 = 0 by simp [psum]]
    omega
  · rw [ite_eq_right h0, hpb (j - 1) (by omega), show j - 1 + 1 = j by omega]
    refine add_sub_mod hrj (Nat.mod_lt _ (by omega)) ?_
    rw [Nat.add_mod_mod, Nat.add_comm]

theorem float_row_fast_spec (r tmp : Slice U8) (wc size : Usize)
    (hsize : size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    (hr : r.val.length = wc.val * size.val) (ht : tmp.val.length = wc.val * size.val) :
    float_row_fast r tmp wc size ⦃ out tmp' =>
      RowDiff3 size.val wc.val 1 out.val r.val ∧ tmp'.val.length = wc.val * size.val ⦄ := by
  have key : (do let r1 ← float_planes size r r wc
                 ok (r1, r)) ⦃ out tmp' =>
      RowDiff3 size.val wc.val 1 out.val r.val ∧ tmp'.val.length = wc.val * size.val ⦄ := by
    apply WP.spec_bind (float_planes_row size r r wc hr hr)
    intro out h
    simp only [WP.spec_ok]
    exact ⟨h, hr⟩
  unfold float_row_fast
  step as ⟨tmp1, h1⟩
  subst tmp1
  rcases size_cases (Or.inr hsize) with rfl | rfl | rfl | rfl
  · simp at hsize
  all_goals simpa using key

theorem float_row_sequential_spec (r tmp : Slice U8) (wc spp size row : Usize)
    (hsize : size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    (hrow : row.val = wc.val * size.val) (hr : r.val.length = row.val)
    (ht : tmp.val.length = row.val) (hs : spp.val = 1 ∨ (0 < spp.val ∧ spp.val ≤ row.val)) :
    float_row_sequential r tmp wc spp size row ⦃ out tmp' =>
      RowDiff3 size.val wc.val spp.val out.val r.val ∧ tmp'.val.length = row.val ⦄ := by
  have key : ∀ (N : Nat) (f : Slice U8 → Slice U8 → Usize → Result (Slice U8)),
      JoinRow N f → size.val = N → ∀ tmp1 : Slice U8, tmp1.val.length = row.val →
      SumsOf spp.val r.val tmp1.val →
      (do let r1 ← f r tmp1 wc
          ok (r1, tmp1)) ⦃ out tmp' =>
      RowDiff3 size.val wc.val spp.val out.val r.val ∧ tmp'.val.length = row.val ⦄ := by
    intro N f hf hN tmp1 hl hsum
    rw [hN] at hrow
    apply WP.spec_bind (hf r tmp1 wc (by omega) (by omega))
    rintro out ⟨ho, hb⟩
    simp only [WP.spec_ok]
    have hpb : ∀ j, j < wc.val * N → planeByte N wc.val out.val j = tmp1.val[j]! := fun j hj =>
      planeByte_of_blocks id (fun k => tmp1.val[k]!) hb hj
    rw [hN]
    refine ⟨⟨by omega, fun j hj => ?_⟩, hl⟩
    rw [ho] at hj
    rw [hpb j hj, hsum j (by omega)]
    by_cases h0 : j < spp.val
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, hpb (j - spp.val) (by omega)]
  unfold float_row_sequential
  apply WP.spec_bind (sum_row_spec tmp r spp row hr ht hs)
  rintro tmp1 ⟨hl, hsum⟩
  rcases size_cases (Or.inr hsize) with rfl | rfl | rfl | rfl
  · simp at hsize
  · simpa using key 2 _ join_row_u16_spec (by simp) tmp1 hl hsum
  · simpa using key 4 _ join_row_u32_spec (by simp) tmp1 hl hsum
  · simpa using key 8 _ join_row_u64_spec (by simp) tmp1 hl hsum

theorem decode_row3_spec (r tmp : Slice U8) (wc spp size row : Usize)
    (hsize : size.val = 2 ∨ size.val = 4 ∨ size.val = 8)
    (hrow : row.val = wc.val * size.val) (hr : r.val.length = row.val)
    (ht : tmp.val.length = row.val) (hs : 0 < spp.val ∧ spp.val ≤ row.val) :
    decode_row3 r tmp wc spp size row ⦃ out tmp' =>
      RowDiff3 size.val wc.val spp.val out.val r.val ∧ tmp'.val.length = row.val ⦄ := by
  unfold decode_row3
  split
  · rename_i h1
    subst h1
    have h := float_row_fast_spec r tmp wc size hsize (by omega) (by omega)
    rw [← hrow] at h
    rcases size_cases (Or.inr hsize) with rfl | rfl | rfl | rfl
    · simp at hsize
    all_goals simpa using h
  · exact float_row_sequential_spec r tmp wc spp size row hsize hrow hr ht (Or.inr hs)

end FloodProofsTerrioCodec
