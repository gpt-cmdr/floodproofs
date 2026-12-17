module

public import FloodLeanRtzQuantizedSddKron.Spec.RtzQuantization
public import FloodLeanRtzQuantizedSddKron.Proof.RtzQuantization

/-! Non-vacuity witnesses for `RowNormSdd` and `FourierValid`, plus a computable `Q0.b`
RTZ checker (`rtzNum`, natural-number floor division) proved sound ONCE against the real
definition `rtz` and then discharged on concrete `Q0.8` / `Q0.16` / `Q0.24` values by `decide`. -/

@[expose] public section

noncomputable section

namespace FloodLeanRtzQuantizedSddKron.RtzQuantization

/-- Computable RTZ numerator `⌊2^b · p / q⌋` by natural-number division. -/
def rtzNum (b p q : ℕ) : ℕ := 2 ^ b * p / q

/-- Soundness of the computable checker: `rtz b (p / q) = rtzNum b p q / 2^b`. -/
theorem rtzNum_sound (b p q : ℕ) (hq : 0 < q) :
    rtz b ((p : ℝ) / q) = (rtzNum b p q : ℝ) / 2 ^ b := by
  unfold rtz rtzNum
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hdm := Nat.div_add_mod (2 ^ b * p) q
  have hmod := Nat.mod_lt (2 ^ b * p) hq
  set k := 2 ^ b * p / q
  set r := 2 ^ b * p % q
  have hdm' : (q : ℝ) * k + r = 2 ^ b * p := by exact_mod_cast hdm
  have hmod' : (r : ℝ) < q := by exact_mod_cast hmod
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hfl : ⌊(2 : ℝ) ^ b * ((p : ℝ) / q)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ hq', div_lt_iff₀ hq']
    constructor <;> linarith
  rw [hfl, Int.cast_natCast]

/-- `Q0.8` RTZ of `1279/1280` is `255/256` (checked by `decide` on the computable numerator). -/
theorem rtz_q08_witness : rtz 8 (((1279 : ℕ) : ℝ) / ((1280 : ℕ) : ℝ)) = ((255 : ℕ) : ℝ) / 2 ^ 8 := by
  rw [rtzNum_sound 8 1279 1280 (by norm_num), show rtzNum 8 1279 1280 = 255 by decide]

/-- `Q0.16` RTZ of `1279/1280` is `65484/65536`. -/
theorem rtz_q16_witness :
    rtz 16 (((1279 : ℕ) : ℝ) / ((1280 : ℕ) : ℝ)) = ((65484 : ℕ) : ℝ) / 2 ^ 16 := by
  rw [rtzNum_sound 16 1279 1280 (by norm_num), show rtzNum 16 1279 1280 = 65484 by decide]

/-- `Q0.24` RTZ of `1279/1280` is `16764108/16777216`. -/
theorem rtz_q24_witness :
    rtz 24 (((1279 : ℕ) : ℝ) / ((1280 : ℕ) : ℝ)) = ((16764108 : ℕ) : ℝ) / 2 ^ 24 := by
  rw [rtzNum_sound 24 1279 1280 (by norm_num), show rtzNum 24 1279 1280 = 16764108 by decide]

/-- W.RQ1 Non-vacuity witness for `RowNormSdd`: the strictly dominant `2 × 2` weights
`w = 1279/1280` (the RTN counterexample) stay `RowNormSdd` under RTZ at `Q0.8`, `Q0.16` and
`Q0.24`. -/
theorem rowNormSdd_witness :
    ∃ w : Fin 2 → Fin 2 → ℝ, RowNormSdd w ∧ RowNormSdd (quantRtz 8 w) ∧
      RowNormSdd (quantRtz 16 w) ∧ RowNormSdd (quantRtz 24 w) :=
  ⟨rtnBreakWeights, rtnBreak_rowNormSdd,
    rtz_preserves_rowNormSdd 8 _ rtnBreak_rowNormSdd,
    rtz_preserves_rowNormSdd 16 _ rtnBreak_rowNormSdd,
    rtz_preserves_rowNormSdd 24 _ rtnBreak_rowNormSdd⟩

/-- W.RQ5 Non-vacuity witness for `FourierValid`: two unit-storage cells joined by a unit
conductance (`Fo = 1`, inside the `Fo ≤ 20` hierarchy-bypass regime). -/
theorem fourierValid_witness :
    ∃ (D : Fin 2 → ℝ) (c : Fin 2 → Fin 2 → ℝ) (Fo : ℝ), FourierValid D c Fo ∧ Fo ≤ 20 := by
  refine ⟨fun _ => 1, fun _ _ => 1, 1,
    ⟨fun _ => one_pos, by intro i j; rfl, fun _ _ => zero_le_one, fun i => ?_⟩, by norm_num⟩
  unfold laplacian
  rw [ite_eq_left rfl]
  obtain ⟨h0, h1⟩ := offRowSum_fin2 (fun _ _ => (1 : ℝ))
  rcases fin2_cases i with rfl | rfl
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

end FloodLeanRtzQuantizedSddKron.RtzQuantization
