# Smoother, rounding, bed-step, sampling and volume statements

## Round 2 statement surface

Five proposed L1 exact-arithmetic results. The only local definitions are in
`FloodLeanChebEftDelestreBarriers/Spec/`, in `Operator.lean`, `Rounding.lean`,
`Reconstruction.lean`, `RareEvent.lean` and `Volume.lean`. The five input
examples are in `FloodLeanChebEftDelestreBarriers/Witness/Barriers.lean`.
Each block below is a declaration signature without a proof, in namespace
`FloodLeanChebEftDelestreBarriers`, after importing the five specification
modules, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` and
`Mathlib.Data.Fin.VecNotation`. The Lean and Mathlib pins are v4.36.0.

Sums over a type use its full finite enumeration. In two-cell examples `false`
indexes cell 0 and `true` indexes cell 1. The scalar s in T1 is half an
eigenvalue of the operator scaled by its diagonal.

## Limits of each statement

- T1 uses the fixed spectral bound 2. It gives a positive definite smoother and
  an energy bound with constant 2. It gives no convergence rate.
- T2 opens with exactness of the six-operation rounded TwoSum under four
  conditions on an arbitrary function fl. The intermediate b' = fl(s − a) may be
  inexact, so both parts of the correction can be active. This clause does not
  use the error bound. The last clause shows that the bound alone does not
  suffice, even for an odd idempotent fl and inputs that fl leaves unchanged.
  Knuth's theorem, which derives such conditions for binary formats, is not
  proved. The other clauses assume only |fl x − x| ≤ u|x| + η. There err is the
  exact correction, and the error radius is an exact expression that is then
  rounded twice.
- T3 compares momentum sources at rest velocity for one face of a first-order
  scheme. The velocity clause assumes quadratic drag in local equilibrium with
  the same coefficient for both sources.
- T4 covers variance for the unit-coefficient control variate under p and for
  importance sampling without a control variate. The combination of the two is
  shown to be unbiased only. The matched-mean criterion states exactly when the
  unit coefficient increases variance. An optimal coefficient is outside the statement. In
  the closed example a mixture proposal built from the shifted low-fidelity
  event also has larger variance than plain sampling.
- T5 covers one linear solve with frozen nonnegative rates in a closed domain.
  Rates may depend on direction. The two symmetric forms carry no bed-step term.

The positivity conditions on both depths in the still-water clause of T3 and on
the areas in the third clause of T5 fix the physical meaning. The algebra does
not need them. Finite index types are in `Type`, as in the other packs.

## T1

```lean
theorem lottes_fourth_kind_chebyshev_spd_and_gershgorin_bound :
    (∀ (k : ℕ) (φ : ℝ),
      (2 * (k : ℝ) + 1) * Real.sin φ * cheb (Real.sin φ ^ 2) k =
        Real.sin ((2 * (k : ℝ) + 1) * φ)) ∧
    (∀ (k : ℕ) (s : ℝ), 1 ≤ k → 0 < s → s ≤ 1 →
      |cheb s k| < 1 ∧ 0 < 1 - cheb s k ∧ 1 - cheb s k < 2) ∧
    (∀ {ι : Type} [Fintype ι] (S : ι → ℝ) (W : ι → ι → ℝ),
      Sddm S W →
      (∀ [DecidableEq ι] (i : ι),
        0 < diagA S W i ∧ applyA S W (Pi.single i 1) i = diagA S W i) ∧
      (∀ v : ι → ℝ, v ≠ 0 →
        0 < dot v (applyA S W v) ∧
        dot v (applyA S W v) < 2 * ∑ i, diagA S W i * v i ^ 2) ∧
      (∀ (k : ℕ) (s : ℝ) (x : ι → ℝ),
        (∀ i, applyA S W x i = 2 * s * diagA S W i * x i) →
        ∀ i, x i - smoother S W (applyA S W x) k i = cheb s k * x i) ∧
      (∀ (k : ℕ) (r t : ι → ℝ),
        dot t (smoother S W r k) = dot (smoother S W t k) r) ∧
      (∀ (k : ℕ) (r : ι → ℝ), 1 ≤ k → r ≠ 0 → 0 < dot r (smoother S W r k)) ∧
      (∀ (k : ℕ) (x : ι → ℝ), 1 ≤ k → x ≠ 0 →
        dot (applyA S W x) (smoother S W (applyA S W x) k) < 2 * dot x (applyA S W x)))
```

## T2

```lean
theorem eft_twosum_exact_and_portable_mmatrix_enclosure :
    (∀ (fl : ℝ → ℝ) (a b : ℝ),
      let s := fl (a + b)
      let b' := fl (s - a)
      fl (s - b') = s - b' → fl (b - b') = b - b' →
      fl (a - (s - b')) = a - (s - b') → fl (a + b - s) = a + b - s →
      twoSum fl a b = (s, a + b - s) ∧
        (twoSum fl a b).1 + (twoSum fl a b).2 = a + b) ∧
    (∀ (u η : ℝ) (fl : ℝ → ℝ), Rounding u η fl →
      (∀ a b : ℝ,
        fl (a + b) + err a b (fl (a + b)) = a + b ∧
        |err a b (fl (a + b))| ≤ u * |a + b| + η) ∧
      (∀ l : List ℝ,
        |compSum fl l - l.sum| ≤ u * |l.sum| + (1 + u) * compBound u η l + η ∧
        |l.sum| ≤ radius u η fl l) ∧
      (∀ κ τ x : ℝ, Margin u η κ τ → 0 ≤ x → x ≤ inflate fl κ τ x) ∧
      (∀ {ι : Type} [Fintype ι] (S : ι → ℝ) (W : ι → ι → ℝ)
          (b approx v : ι → ℝ) (ε κ τ : ℝ) (terms : ι → List ℝ),
        Sddm S W → Margin u η κ τ →
        (∀ i, (terms i).sum = b i - applyA S W approx i) →
        (∀ i, inflate fl κ τ (radius u η fl (terms i)) ≤ ε * applyA S W v i) →
        ∃ x : ι → ℝ, (∀ i, applyA S W x i = b i) ∧
          (∀ y : ι → ℝ, (∀ i, applyA S W y i = b i) → y = x) ∧
          ∀ i, |approx i - x i| ≤ ε * v i)) ∧
    (∀ {ι : Type} [Fintype ι] (S : ι → ℝ) (W : ι → ι → ℝ)
        (b approx ρ : ι → ℝ) (ε : ℝ),
      Sddm S W → (∀ i, |b i - applyA S W approx i| ≤ ρ i) → (∀ i, ρ i ≤ ε * S i) →
      ∃ x : ι → ℝ, (∀ i, applyA S W x i = b i) ∧
        (∀ y : ι → ℝ, (∀ i, applyA S W y i = b i) → y = x) ∧
        ∀ i, |approx i - x i| ≤ ε) ∧
    (∃ (fl : ℝ → ℝ) (a b : ℝ), Rounding (1 / 4) 0 fl ∧
      (∀ x, fl (-x) = -fl x) ∧ (∀ x, fl (fl x) = fl x) ∧
      fl 0 = 0 ∧ fl a = a ∧ fl b = b ∧
      (twoSum fl a b).1 + (twoSum fl a b).2 ≠ a + b)
```

## T3

```lean
theorem delestre_steep_slope_hydrostatic_stall_vs_tilted_drive :
    (∀ g dx zL hL zR hR : ℝ, SteepSheet g dx zL hL zR hR →
      recon zL hL (max zL zR) = hL ∧ recon zR hR (max zL zR) = 0 ∧
      hydroSource g dx zL hL zR hR = g * hL ^ 2 / (2 * dx)) ∧
    (∀ g dx zL zR h : ℝ, SteepSheet g dx zL h zR h →
      0 < hydroSource g dx zL h zR h ∧
      slopeSource g dx h (zL - zR) =
        2 * (zL - zR) / h * hydroSource g dx zL h zR h ∧
      (∀ K : ℝ, K * h < 2 * (zL - zR) →
        K * hydroSource g dx zL h zR h < slopeSource g dx h (zL - zR)) ∧
      (∀ c velH velS : ℝ, 0 < c → 0 ≤ velH → 0 ≤ velS →
        c * velH ^ 2 = hydroSource g dx zL h zR h →
        c * velS ^ 2 = slopeSource g dx h (zL - zR) →
        ∀ K : ℝ, 0 ≤ K → K ^ 2 * h ≤ 2 * (zL - zR) → K * velH ≤ velS) ∧
      tiltedSource g dx h zL h zR h = slopeSource g dx h (zL - zR)) ∧
    (∀ g dx zL zR h : ℝ, 0 < dx → 0 < h → 0 ≤ zL - zR → zL - zR ≤ h →
      hydroSource g dx zL h zR h =
        slopeSource g dx h (zL - zR) - g * (zL - zR) ^ 2 / (2 * dx)) ∧
    (∀ g dx hf zL hL zR hR : ℝ, 0 < dx → 0 < hL → 0 < hR → zL + hL = zR + hR →
      tiltedSource g dx hf zL hL zR hR = 0 ∧ hydroSource g dx zL hL zR hR = 0) ∧
    (∀ g dx hf zL zR h : ℝ, 0 < g → 0 < dx → 0 < hf → 0 < h → zR < zL →
      0 < tiltedSource g dx hf zL h zR h)
```

## T4

```lean
theorem cvis_rare_event_unbiased_and_linear_cv_collapse :
    (∀ {Ω : Type} [Fintype Ω] (p q Y X : Ω → ℝ), RareEvent p q Y X →
      mean q (weighted p q Y) = mean p Y ∧
      (∀ α : ℝ, mean q (weighted p q fun ω => Y ω - α * X ω) + α * mean p X = mean p Y) ∧
      0 ≤ variance q (weighted p q Y) ∧
      variance p Y - variance q (weighted p q Y) =
        ∑ ω, p ω * (1 - p ω / q ω) * Y ω ∧
      ((∀ ω, Y ω = 1 → p ω ≤ q ω) →
        variance q (weighted p q Y) ≤ variance p Y ∧
        ((∃ ω, Y ω = 1 ∧ p ω < q ω) → variance q (weighted p q Y) < variance p Y)) ∧
      (mean p X = mean p Y →
        (variance p Y < variance p (fun ω => Y ω - X ω) ↔
          2 * mean p (fun ω => Y ω * X ω) < mean p Y * (1 + mean p Y))) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < mean p X →
        Law (mixture p X ε) ∧
        mean (mixture p X ε) (fun ω => weighted p (mixture p X ε) Y ω ^ 2) =
          mean p (fun ω => Y ω * X ω) / ((1 - ε) / mean p X + ε) +
          mean p (fun ω => Y ω * (1 - X ω)) / ε)) ∧
    (let p : Fin 4 → ℝ := ![1 / 400, 3 / 400, 3 / 400, 393 / 400]
     let q : Fin 4 → ℝ := fun _ => 1 / 4
     let Y := exceed (![3 / 2, 5 / 4, 3 / 4, 0] : Fin 4 → ℝ) 1
     let X := exceed (![5 / 4, 3 / 4, 3 / 2, 0] : Fin 4 → ℝ) 1
     RareEvent p q Y X ∧ mean p Y = 1 / 100 ∧ mean p X = 1 / 100 ∧
       variance p Y = 99 / 10000 ∧
       variance p (fun ω => Y ω - X ω) = 3 / 200 ∧
       variance p Y < variance p (fun ω => Y ω - X ω) ∧
       variance q (weighted p q Y) = 3 / 20000 ∧
       variance p Y < variance (mixture p X (1 / 2)) (weighted p (mixture p X (1 / 2)) Y))
```

## T5

```lean
theorem stelling_vce_single_solve_positivity_and_conservation :
    (∀ {C : Type} [Fintype C] (k : C → C → ℝ) (dt : ℝ) (Vold qin : C → ℝ),
      VolumeData k dt Vold qin →
      ∃ V : C → ℝ, Step k dt Vold qin V ∧
        (∀ V' : C → ℝ, Step k dt Vold qin V' → V' = V) ∧
        (∑ i, V i) = ∑ i, (Vold i + dt * qin i) ∧
        ∀ i, 0 ≤ V i) ∧
    (∀ {C : Type} [Fintype C] (c : C → C → ℝ) (V : C → ℝ), (∀ i j, c i j = c j i) →
      ∀ i, exchange c V i = ∑ j, c i j * (V i - V j)) ∧
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (w : C → C → ℝ) (V : C → ℝ),
      (∀ i, 0 < S i) → (∀ i j, w i j = w j i) →
      ∀ i, exchange (fun i j => w i j / S i) V i = ∑ j, w i j * (V i / S i - V j / S j)) ∧
    (let c : Bool → Bool → ℝ := fun i j => if i = j then 0 else 1
     let Vold : Bool → ℝ := fun i => if i then 0 else 1
     let V : Bool → ℝ := fun i => if i then 2 / 5 else 3 / 5
     VolumeData c 2 Vold (fun _ => 0) ∧ Step c 2 Vold (fun _ => 0) V ∧
       explicitStep c 2 Vold (fun _ => 0) false = -1)
```
