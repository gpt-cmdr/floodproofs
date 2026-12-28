import FloodProofsTerrioCodec.Proof.SymMap
import FloodProofsTerrioCodec.Proof.LengthPos

/-! Proof plan — `GenLengths`: `gen_codewords`, the lengths
Strategy: `Filled`: the symbols of the positions below `i` have their length, the others are
untouched. Different positions hold different symbols (`SymMap`), so no length is overwritten.
Definitions: `Filled`
Lemmas: `Filled.step` · `gen_inner_spec` · `gen_lengths_spec` (all 3 proved; 0 open)
first_unjustified_step: that Charon `0.1.338` and Aeneas `nightly-2026.12.10-0a8562f` translate
terrio's `gen_codewords`, which is extracted as it stands, faithfully (trusted, not kernel-checked).
-/

open Aeneas Aeneas.Std Result
open terrio_codec.huffman terrio_codec.huffman.lowered

namespace FloodProofsTerrioCodec

/-! ### The lengths, written in the order of the sorted array -/

/-- The symbols of the first `i` positions have the lengths `g` gives those positions; the other
symbols have the length they had. -/
structure Filled (σ g : Nat → Nat) (lens0 : List U8) (i : Nat) (lens : List U8) : Prop where
  len : lens.length = lens0.length
  done : ∀ p, p < i → (lens[σ p]!).val = g p
  rest : ∀ s, (∀ p, p < i → σ p ≠ s) → lens[s]! = lens0[s]!

theorem Filled.step {σ g : Nat → Nat} {lens0 lens : List U8} {i : Nat} (h : Filled σ g lens0 i lens)
    (hσ : σ i < lens0.length) (hinj : ∀ p, p < i → σ p ≠ σ i) (v : U8) (hv : v.val = g i) :
    Filled σ g lens0 (i + 1) (lens.set (σ i) v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], fun p hp => ?_, fun s hs => ?_⟩
  · by_cases hpi : p = i
    · subst hpi; rw [getElem!_set_eq' _ _ _ (by omega), hv]
    · rw [getElem!_set_ne' _ _ _ _ (fun h => hinj p (by omega) h.symm)]
      exact h2 p (by omega)
  · rw [getElem!_set_ne' _ _ _ _ (hs i (by omega))]
    exact h3 s fun p hp => hs p (by omega)

variable {g : Nat → Nat} {lens0 : List U8} {t N : Nat} {used : Nat → Prop}

theorem gen_inner_spec (a : Slice U32) (lens : Slice U8) (i : Usize) (len n : U32)
    (hsym : SymMap (symAt a.val) t lens0.length used) (hta : t ≤ a.val.length)
    (hlen : len.val < 256) (hin : i.val + n.val ≤ t) (hg : ∀ j, j < n.val → g (i.val + j) = len.val)
    (h : Filled (symAt a.val) g lens0 i.val lens.val) :
    gen_codewords_loop0_loop0 { start := 0#u32, «end» := n } a lens i len
    ⦃ r => r.2.val = i.val + n.val ∧ Filled (symAt a.val) g lens0 (i.val + n.val) r.1.val ⦄ := by
  unfold gen_codewords_loop0_loop0
  apply range_loop_u32 (inv := fun j (x : Slice U8 × Usize) => j ≤ n.val ∧ x.2.val = i.val + j ∧
    Filled (symAt a.val) g lens0 (i.val + j) x.1.val)
  · rintro j j' ⟨lens1, p⟩ hj hj' ⟨_, hp, hf⟩
    simp only at hp hf
    have hpt : p.val < t := by omega
    have hσ := (hsym.lt p.val hpt).1
    have hl := hf.len
    simp only [gen_codewords_loop0_loop0.body, next_lt_u32 hj hj', bind_ok, uncurry_apply_pair,
      SYMBOL_MASK_eq, lift]
    step as ⟨x, hx⟩
    have hx' : (UScalar.cast .Usize (x &&& 1023#u32)).val = symAt a.val p.val := by
      rw [u32_to_usize, u32_and_mask, getElem_eq_get! (by omega) hx, symAt]
    step as ⟨s, hs⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by omega, by simp only; omega, ?_⟩
    simp only
    rw [hs, Slice.set_val_eq, hx', ← Nat.add_assoc, ← hp]
    rw [← hp] at hf
    refine hf.step hσ (fun q hq hqp => ?_) _ ?_
    · have := hsym.inj q p.val (by omega) hpt hqp
      omega
    · rw [hp, hg j.val hj, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      exact hlen
  · rintro j ⟨lens1, p⟩ hj ⟨hj', hp, hf⟩
    simp only [gen_codewords_loop0_loop0.body, next_ge_u32 hj, bind_ok, uncurry_apply_pair,
      WP.spec_ok]
    obtain hjn : j.val = n.val := by omega
    rw [hjn] at hp hf
    exact ⟨_, rfl, hp, hf⟩
  · exact ⟨Nat.zero_le _, by simp, by simpa using h⟩

/-- The first loop of `gen_codewords`: position `p` of the sorted array gives its symbol the
length `lenOf p`. -/
theorem gen_lengths_spec (a : Slice U32) (lens : Slice U8) (lc : Array U32 16#usize) (M : U32)
    (hsym : SymMap (symAt a.val) t lens.val.length used) (hta : t ≤ a.val.length)
    (hM : 1 ≤ M.val ∧ M.val ≤ 15) (ht : total M.val (cnt lc) = t) :
    gen_codewords_loop0 ⟨⟨1#u32, M, false⟩⟩ a lens lc 0#usize
    ⦃ r => Filled (symAt a.val) (lenOf (cnt lc) M.val) lens.val t r.val ⦄ := by
  unfold gen_codewords_loop0
  apply rev_incl_loop (inv := fun k (x : Slice U8 × Usize) => k ≤ M.val ∧
    x.2.val = posStart (cnt lc) M.val k ∧
    Filled (symAt a.val) (lenOf (cnt lc) M.val) lens.val (posStart (cnt lc) M.val k) x.1.val)
  · rintro len it it' ⟨lens1, i⟩ hnext hlen ⟨hlM, hi, hf⟩
    simp only at hi hf
    have hpred := posStart_pred (c := cnt lc) hlen hlM
    have h0 := posStart_anti (c := cnt lc) (M := M.val) (Nat.zero_le (len.val - 1))
    rw [posStart_zero, ht] at h0
    have hcast := u32_to_usize len
    simp only [gen_codewords_loop0.body, hnext, bind_ok, uncurry_apply_pair, lift]
    step as ⟨n, hn⟩
    have hn' : n.val = cnt lc len.val := by
      rw [cnt, hn, List.Inhabited_getElem_eq_getElem! _ _ (by simp; omega), hcast]
    apply WP.spec_bind (gen_inner_spec (g := lenOf (cnt lc) M.val) a lens1 i len n hsym hta (by omega)
      (by omega) (fun j hj => lenOf_eq hlen hlM (by omega) (by omega)) (by rw [hi]; exact hf))
    rintro ⟨lens2, i2⟩ ⟨h1, h2⟩
    simp only at h1 h2
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, by omega, by simp only; omega, ?_⟩
    simp only
    rwa [hpred, ← hn', ← hi]
  · rintro it ⟨lens1, i⟩ hnext ⟨_, hi, hf⟩
    simp only [gen_codewords_loop0.body, hnext, bind_ok, uncurry_apply_pair, WP.spec_ok]
    rw [posStart_zero, ht] at hf
    exact ⟨_, rfl, hf⟩
  · exact hM.1
  · refine ⟨le_refl _, by simp [posStart_max], ?_⟩
    rw [posStart_max]
    exact ⟨rfl, fun p hp => absurd hp (by omega), fun _ _ => rfl⟩

end FloodProofsTerrioCodec
