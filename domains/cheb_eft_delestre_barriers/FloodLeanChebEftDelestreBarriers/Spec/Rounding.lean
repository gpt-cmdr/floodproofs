module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.NormNum

/-!
# Rounding to nearest, compensated sums and an inflated upper bound

The compensated sum follows Ogita, Rump and Oishi (2005). Only the symmetric
error bound of one rounding function is assumed. No directed rounding mode
appears, the setting of Ozaki et al. (2007). The enclosure by a positive
comparison vector is related to Ogita, Oishi and Ushiro (2001).

The first clause of the second theorem states when all six rounded operations
of TwoSum recover the exact sum. The intermediate b' may itself be inexact. The
conditions concern one abstract rounding function. They are not derived for a
binary format, and Knuth's theorem for such formats is not claimed.

## Abstraction & Placeholder Ledger

| Item | Kind | Model source | Paired engine probe required for L2 |
|---|---|---|---|
| Relative bound u and absolute bound η for one real rounding function | abstract-input | Rounding | Sample the target format, including subnormal results |
| No overflow, infinities or invalid operations | skipped-branch | Rounding | Feed magnitudes near the overflow threshold |
| Exactness of three differences and of the final correction | abstract-input | first clause of the second theorem | Check the four conditions on random pairs in the target format |
| Correction term taken in exact arithmetic | abstract-input | err, compStep | Compare with the six rounded operations of twoSum in the target format |
| Residual supplied as a list of exact terms | abstract-input | compSum | Split each product with a fused multiply-add and check the exact sum |
| Error radius evaluated exactly, then inflated by two rounded operations | abstract-input | radius, inflate | Evaluate the whole radius in the target format and compare |
| Compiler reassociation of the correction | skipped-branch | twoSum | Compile with value-changing optimizations and check that the correction survives |
-/

@[expose] public section
noncomputable section

namespace FloodLeanChebEftDelestreBarriers

def Rounding (u η : ℝ) (fl : ℝ → ℝ) : Prop :=
  0 ≤ u ∧ u < 1 / 2 ∧ 0 ≤ η ∧ ∀ x, |fl x - x| ≤ u * |x| + η

/-- Knuth's correction for a sum s, with every operation exact. -/
def err (a b s : ℝ) : ℝ := (a - (s - (s - a))) + (b - (s - a))

/-- Knuth's TwoSum with all six operations rounded. If b' and
a' incur no rounding then a' = a and δa carries nothing. -/
def twoSum (fl : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let s := fl (a + b)
  let b' := fl (s - a)
  let a' := fl (s - b')
  let δb := fl (b - b')
  let δa := fl (a - a')
  (s, fl (δa + δb))

/-- The state holds the rounded running sum and the rounded sum of corrections. -/
def compStep (fl : ℝ → ℝ) (st : ℝ × ℝ) (p : ℝ) : ℝ × ℝ :=
  (fl (st.1 + p), fl (st.2 + err st.1 p (fl (st.1 + p))))

def compSum (fl : ℝ → ℝ) (l : List ℝ) : ℝ :=
  fl ((l.foldl (compStep fl) (0, 0)).1 + (l.foldl (compStep fl) (0, 0)).2)

def absSum (l : List ℝ) : ℝ := (l.map fun p => |p|).sum

/-- Error bound for plain recursive summation of n terms with absolute sum M. -/
def sumBound (u η : ℝ) (n : ℕ) (M : ℝ) : ℝ :=
  n * u * (1 + u) ^ n * (M + n * η) + n * η

/-- The summation bound applied to its own error. It is quadratic in u if η = 0. -/
def compBound (u η : ℝ) (l : List ℝ) : ℝ :=
  sumBound u η l.length (sumBound u η l.length (absSum l))

/-- An upper bound on the absolute exact sum, computed from the rounded one. -/
def radius (u η : ℝ) (fl : ℝ → ℝ) (l : List ℝ) : ℝ :=
  (|compSum fl l| + η) / (1 - u) + compBound u η l

/-- Round, scale, shift and round again. The scale and shift form one fused operation. -/
def inflate (fl : ℝ → ℝ) (κ τ x : ℝ) : ℝ := fl (κ * fl x + τ)

/-- Scale and shift large enough to absorb both roundings in inflate. -/
def Margin (u η κ τ : ℝ) : Prop :=
  1 ≤ (1 - u) ^ 2 * κ ∧ (1 - u) * κ * η + η ≤ (1 - u) * τ

end FloodLeanChebEftDelestreBarriers
