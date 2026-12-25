import FloodProofsTerrioCodec.Proof.GenCodes

/-! Proof plan — `GenCodewords`: `gen_codewords` as a whole
Strategy: Lengths, then first codes, then codes. `Filled.lenCount`: as many symbols get length `l`
as the counts say. That makes the Kraft sum of the lengths that of the counts (`kraftSum_eq`), and
the counts that `Canonical` takes from the lengths those the code used.
Lemmas: `Filled.range` · `Filled.lenCount` · `kraftSum_eq` · `kraft_congr` · `cnt_zeros` ·
`gen_codewords_spec` (all 6 proved; 0 open)
first_unjustified_step: as in `Proof/GenCodes.lean`: the model of `u32::reverse_bits`.
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-! ### What the lengths add up to -/

variable {c σ : Nat → Nat} {M t N : Nat} {used : Nat → Prop} {lens0 lens : List U8}

/-- Used symbols get between 1 and `M` bits, the others none. -/
theorem Filled.range (h : Filled σ (lenOf c M) lens0 t lens) (hs : SymMap σ t N used)
    (ht : total M c = t) (h0 : ∀ s, s < N → ¬ used s → (lens0[s]!).val = 0) {s : Nat} (hsN : s < N) :
    (used s → 1 ≤ (lens[s]!).val ∧ (lens[s]!).val ≤ M) ∧ (¬ used s → (lens[s]!).val = 0) := by
  constructor
  · intro hu
    obtain ⟨p, hp, rfl⟩ := hs.surj s hsN hu
    rw [h.done p hp]
    exact lenOf_range (by omega)
  · intro hu
    rw [h.rest s fun p hp hps => hu (hps ▸ (hs.lt p hp).2)]
    exact h0 s hsN hu

/-- As many symbols have `l` bits as the counts say. -/
theorem Filled.lenCount (h : Filled σ (lenOf c M) lens0 t lens) (hs : SymMap σ t N used)
    (ht : total M c = t) (h0 : ∀ s, s < N → ¬ used s → (lens0[s]!).val = 0) {l : Nat} (h1 : 1 ≤ l)
    (h2 : l ≤ M) : lenCount lens l N = c l := by
  rw [← lenOf_card (c := c) h1 h2, ht, FloodProofsTerrioCodec.lenCount]
  symm
  apply Finset.card_bij (fun p _ => σ p)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨(hs.lt p hp.1).1, by rw [h.done p hp.1]; exact hp.2⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter, Finset.mem_range] at hp hq
    exact hs.inj p q hp.1 hq.1 hpq
  · intro s hsl
    rw [Finset.mem_filter, Finset.mem_range] at hsl
    have hu : used s := by
      by_contra hu
      have := (h.range hs ht h0 hsl.1).2 hu
      omega
    obtain ⟨p, hp, rfl⟩ := hs.surj s hsl.1 hu
    refine ⟨p, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp, by rw [← h.done p hp]; exact hsl.2⟩

/-- The Kraft sum over the symbols is the one over the lengths. -/
theorem kraftSum_eq (hM : ∀ s, s < lens.length → (lens[s]!).val ≤ M) :
    kraftSum M lens = kraft M (fun l => FloodProofsTerrioCodec.lenCount lens l lens.length) := by
  unfold kraftSum kraft
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 M) (g := fun s => (lens[s]!).val)]
  · apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_Icc] at hl
    simp only [FloodProofsTerrioCodec.lenCount, Finset.filter_filter, Finset.card_eq_sum_ones,
      Finset.sum_mul]
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    · intro s hs
      rw [Finset.mem_filter] at hs
      rw [hs.2, Nat.one_mul]
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    rw [Finset.mem_Icc]
    exact ⟨by omega, hM s hs.1⟩

theorem kraft_congr {c c' : Nat → Nat} (h : ∀ l, 1 ≤ l → l ≤ M → c l = c' l) :
    kraft M c = kraft M c' :=
  Finset.sum_congr rfl fun l hl => by
    rw [Finset.mem_Icc] at hl; rw [h l hl.1 hl.2]

theorem cnt_zeros (l : Nat) : cnt (Array.repeat 16#usize 0#u32) l = 0 := by
  change ((List.replicate 16 0#u32)[l]!).val = 0
  by_cases h : l < 16
  · rw [← List.Inhabited_getElem_eq_getElem! _ _ (by simpa using h), List.getElem_replicate]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

/-- `gen_codewords`, given the counts of a complete code and the numbering of the used symbols. -/
theorem gen_codewords_spec (a : Slice U32) (lens : Slice U8) (lc : Array U32 16#usize) (M : U32)
    (hsym : SymMap (symAt a.val) t lens.val.length used) (hta : t ≤ a.val.length)
    (ha : a.val.length = lens.val.length) (hN : lens.val.length ≤ 1024)
    (hM : 1 ≤ M.val ∧ M.val ≤ 15) (hk : kraft M.val (cnt lc) = 2 ^ M.val)
    (ht : total M.val (cnt lc) = t)
    (h0 : ∀ s, s < lens.val.length → ¬ used s → (lens.val[s]!).val = 0) :
    gen_codewords a lens lc M
    ⦃ a' lens' => lens'.val.length = lens.val.length ∧ a'.val.length = lens.val.length ∧
      (∀ s, s < lens.val.length → (used s → 1 ≤ (lens'.val[s]!).val ∧ (lens'.val[s]!).val ≤ M.val) ∧
        (¬ used s → (lens'.val[s]!).val = 0)) ∧
      kraftSum M.val lens'.val = 2 ^ M.val ∧ Canonical lens'.val a'.val ⦄ := by
  unfold gen_codewords
  simp only [core.ops.range.RangeInclusive.new, bind_ok,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, lift]
  have hcast := u32_to_usize M
  apply WP.spec_bind (gen_lengths_spec a lens lc M hsym hta hM ht)
  intro lens1 hf
  have hlen := hf.len
  have hr := fun s hs => hf.range hsym ht h0 (s := s) hs
  have hle : ∀ s, s < lens1.val.length → (lens1.val[s]!).val ≤ M.val := fun s hs => by
    by_cases hu : used s
    · exact ((hr s (by omega)).1 hu).2
    · rw [(hr s (by omega)).2 hu]; exact Nat.zero_le _
  have hcount : ∀ l, 1 ≤ l → l ≤ M.val →
      cnt lc l = FloodProofsTerrioCodec.lenCount lens1.val l lens1.val.length := fun l h1 h2 => by
    rw [hlen, hf.lenCount hsym ht h0 h1 h2]
  apply WP.spec_bind (gen_first_codes_spec lc _ _ (by rw [hcast]; exact hM) (by rw [hcast, hk])
    cnt_zeros)
  intro next1 hnext
  rw [hcast] at hnext
  apply WP.spec_bind (gen_codes_spec (cnt lc) M.val hM.2 (le_of_eq hk) lens1 a next1 lens1.len
    (by simp) (by simp; omega) (by omega) hle hnext)
  rintro a1 ⟨h1, h2⟩
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨hlen, by omega, hr, ?_, fun s hs h => ?_⟩
  · rw [kraftSum_eq hle, ← kraft_congr hcount, hk]
  · have := h2 s hs h
    rwa [firstCode_congr _ fun k hk1 hk2 => hcount k hk1 (by have := hle s hs; omega)] at this

end FloodProofsTerrioCodec
