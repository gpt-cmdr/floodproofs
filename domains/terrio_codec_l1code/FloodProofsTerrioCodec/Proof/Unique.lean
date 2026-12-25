import FloodProofsTerrioCodec.Proof.DecodeKernels

/-! Proof plan — `Unique`: a row determines its differences, and they determine the row
Strategy: Strong induction on the sample (predictor 2) or byte (predictor 3): with the pixel before
known, the difference gives the sample back, because subtraction modulo `M` is injective
(`sub_mod_inj`). `OnRows.right_unique` and `OnRows.left_unique` carry this to buffers.
Lemmas: `eq_of_blocks` · `sub_mod_inj` · `eq_of_samples` · `RowDiff2.enc_unique` ·
`RowDiff2.raw_unique` · `RowDiff3.enc_unique` · `eq_of_planes` · `RowDiff3.raw_unique` ·
`OnRows.flip` · `OnRows.right_unique` · `OnRows.left_unique` (all 11 proved; 0 open)
first_unjustified_step: none in this file, which is arithmetic about the definitions of
`Spec/Predictor.lean`; that those definitions say what TIFF predictors 2 and 3 are is for a reader
to judge, helped by `encoder_computes_the_tiff_differences` in
`rust_src/src/tiff_predictor/tests.rs`.
-/

open Aeneas Aeneas.Std Result

namespace FloodProofsTerrioCodec

/-! ### The row relations determine each side from the other -/

/-- Lists of the same length whose blocks agree are equal. -/
theorem eq_of_blocks {n : Nat} {l l' : List U8}
    (hb : ∀ c, (c + 1) * n ≤ l.length → block n l c = block n l' c)
    (hd : l'.drop (l.length / n * n) = l.drop (l.length / n * n)) : l = l' := by
  apply List.ext_getElem?
  intro j
  rcases Nat.lt_or_ge j (l.length / n * n) with h | h
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have hc : j / n < l.length / n := by
      exact (Nat.div_lt_iff_lt_mul hn).2 h
    have hfit : (j / n + 1) * n ≤ l.length :=
      le_trans (Nat.mul_le_mul_right n hc) (Nat.div_mul_le_self _ _)
    have hk : j % n < n := Nat.mod_lt _ hn
    have hdm : j / n * n + j % n = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j n
    have := congrArg (fun x => x[j % n]?) (hb _ hfit)
    simp only [block_getElem? _ _ _ _ hk, hdm] at this
    exact this
  · have := congrArg (fun x => x[j - l.length / n * n]?) hd
    simp only [List.getElem?_drop, show l.length / n * n + (j - l.length / n * n) = j by omega] at this
    exact this.symm

/-- `x - p` modulo `M` determines `x`. -/
theorem sub_mod_inj {M x y p : Nat} (hx : x < M) (hy : y < M) (hp : p < M)
    (h : (x + M - p) % M = (y + M - p) % M) : x = y := by
  by_cases h1 : x + M - p < M <;> by_cases h2 : y + M - p < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (a := y + M - p) (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- A row of `N`-byte samples whose length is a multiple of `N` is determined by its samples. -/
theorem eq_of_samples {N : Nat} {l l' : List U8} (hd : N ∣ l.length)
    (hlen : l'.length = l.length)
    (h : ∀ i, (i + 1) * N ≤ l.length → leNat (block N l i) = leNat (block N l' i)) : l = l' := by
  apply eq_of_blocks (n := N)
  · intro c hc
    exact leNat_inj _ _ (by rw [block_length _ _ _ hc, block_length _ _ _ (by omega)]) (h c hc)
  · rw [Nat.div_mul_cancel hd, List.drop_eq_nil_of_le (le_refl _),
      List.drop_eq_nil_of_le (by omega)]

theorem RowDiff2.enc_unique {N s : Nat} {raw enc enc' : List U8} (hd : N ∣ raw.length) (h : RowDiff2 N s raw enc) (h' : RowDiff2 N s raw enc') :
    enc = enc' := by
  apply eq_of_samples (N := N) (by rw [h.1]; exact hd) (by rw [h.1, h'.1])
  intro i hi
  rw [h.1] at hi
  rw [h.2 i hi, h'.2 i hi]

theorem RowDiff2.raw_unique {N s : Nat} {raw raw' enc : List U8} (hs : 0 < s) (hd : N ∣ enc.length) (h : RowDiff2 N s raw enc) (h' : RowDiff2 N s raw' enc) :
    raw = raw' := by
  have hl : raw'.length = raw.length := by rw [← h.1, ← h'.1]
  apply eq_of_samples (N := N) (by rw [← h.1]; exact hd) hl
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := h.2 i hi
    have h2 := h'.2 i (by omega)
    rw [h1] at h2
    by_cases his : i < s
    · rwa [ite_eq_left his, ite_eq_left his] at h2
    · rw [ite_eq_right his, ite_eq_right his,
        ih (i - s) (by omega) (le_trans (Nat.mul_le_mul_right N (by omega)) hi)] at h2
      exact sub_mod_inj (leNat_block_lt _ _ _) (leNat_block_lt _ _ _) (leNat_block_lt _ _ _) h2

theorem RowDiff3.enc_unique {N rs s : Nat} {raw enc enc' : List U8}
    (h : RowDiff3 N rs s raw enc) (h' : RowDiff3 N rs s raw enc') : enc = enc' := by
  refine List.ext_getElem (by rw [h.1, h'.1]) fun j hj hj' => ?_
  rw [List.Inhabited_getElem_eq_getElem! _ _ hj, List.Inhabited_getElem_eq_getElem! _ _ hj']
  apply UScalar.eq_of_val_eq
  rw [h.1] at hj
  rw [h.2 j hj, h'.2 j hj]

/-- A row is determined by its byte planes. -/
theorem eq_of_planes {N rs : Nat} {l l' : List U8} (hl : l.length = rs * N)
    (hl' : l'.length = rs * N) (h : ∀ j, j < rs * N → planeByte N rs l j = planeByte N rs l' j) :
    l = l' := by
  refine List.ext_getElem (by omega) fun k hk hk' => ?_
  rw [List.Inhabited_getElem_eq_getElem! _ _ hk, List.Inhabited_getElem_eq_getElem! _ _ hk']
  rw [hl] at hk
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have hv : k / N < rs := (Nat.div_lt_iff_lt_mul hN).2 hk
  have hc : k % N < N := Nat.mod_lt _ hN
  have hdm : k / N * N + k % N = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k N
  have hj : (N - 1 - k % N) * rs + k / N < rs * N := by
    have h1 : N - 1 - k % N + 1 ≤ N := by omega
    have := Nat.mul_le_mul_right rs h1
    rw [Nat.succ_mul, Nat.mul_comm N] at this
    omega
  have := h _ hj
  have hrs : 0 < rs := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  have h1 : ((N - 1 - k % N) * rs + k / N) % rs = k / N := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have h2 : ((N - 1 - k % N) * rs + k / N) / rs = N - 1 - k % N := by
    rw [Nat.mul_comm, Nat.mul_add_div hrs, Nat.div_eq_of_lt hv, Nat.add_zero]
  simp only [planeByte, h1, h2] at this
  rwa [show N - 1 - (N - 1 - k % N) = k % N by omega, hdm] at this

theorem RowDiff3.raw_unique {N rs s : Nat} {raw raw' enc : List U8} (hs : 0 < s)
    (hl : enc.length = rs * N) (h : RowDiff3 N rs s raw enc) (h' : RowDiff3 N rs s raw' enc) :
    raw = raw' := by
  have h1 := h.1
  have h2 := h'.1
  apply eq_of_planes (N := N) (rs := rs) (by omega) (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have e1 := h.2 j (by omega)
    have e2 := h'.2 j (by omega)
    rw [e1] at e2
    apply UScalar.eq_of_val_eq
    by_cases hjs : j < s
    · rwa [ite_eq_left hjs, ite_eq_left hjs] at e2
    · rw [ite_eq_right hjs, ite_eq_right hjs, ih (j - s) (by omega) (by omega)] at e2
      exact sub_mod_inj (U8_lt _) (U8_lt _) (U8_lt _) e2

/-! ### The same for a buffer -/

theorem OnRows.flip {n : Nat} {R : List U8 → List U8 → Prop} {l l' : List U8}
    (h : OnRows n (fun r r' => R r' r) l l') : OnRows n R l' l := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.symm, fun c hc => h2 c (by omega), by rw [h1, h3]⟩

theorem OnRows.right_unique {n : Nat} {R : List U8 → List U8 → Prop} {l l1 l2 : List U8}
    (hR : ∀ r r1 r2, r.length = n → R r r1 → R r r2 → r1 = r2)
    (h1 : OnRows n R l l1) (h2 : OnRows n R l l2) : l1 = l2 := by
  apply eq_of_blocks (n := n)
  · intro c hc
    rw [h1.1] at hc
    exact hR _ _ _ (block_length _ _ _ hc) (h1.2.1 c hc) (h2.2.1 c hc)
  · rw [h1.1, h1.2.2, h2.2.2]

theorem OnRows.left_unique {n : Nat} {R : List U8 → List U8 → Prop} {l l1 l2 : List U8}
    (hR : ∀ r r1 r2, r.length = n → R r1 r → R r2 r → r1 = r2)
    (h1 : OnRows n R l1 l) (h2 : OnRows n R l2 l) : l1 = l2 := by
  have e1 := h1.1
  have e2 := h2.1
  apply eq_of_blocks (n := n)
  · intro c hc
    exact hR _ _ _ (block_length _ _ _ (by omega)) (h1.2.1 c hc) (h2.2.1 c (by omega))
  · have := h2.2.2
    rw [← e2, e1] at this
    rw [← this, h1.2.2]

end FloodProofsTerrioCodec
