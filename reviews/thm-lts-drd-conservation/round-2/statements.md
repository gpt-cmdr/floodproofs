# Dyadic local time stepping and redistribution

## Round 2 statement surface

Six proposed L1 exact-arithmetic results. The only local definitions are in
`FloodLeanLtsDrdConservation/Spec/Lts.lean` and
`FloodLeanLtsDrdConservation/Spec/Redistribution.lean`.
The six independent input examples are in
`FloodLeanLtsDrdConservation/Witness/Conservation.lean`.
Each block is a declaration signature, without a proof body, in namespace
`FloodLeanLtsDrdConservation`, after importing both specification modules.
All sums over a type use its full finite enumeration. In two-cell examples
`false` indexes cell 0 and `true` indexes cell 1.

The proposed statements concern one exact discrete step. They make no claim about
a particular solver, floating-point arithmetic, stability, speedup or nonlinear
wetting and drying.

The Lean and Mathlib pins are v4.36.0. At Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.Basic.Real.Basic`
defines the real numbers. The deprecated `Mathlib.Data.Real.Basic` forwards to it.

T1 uses a positive base duration to state that every booked interval has
positive length. Its volume identities alone are linear in the duration.
In T4–T6 the outer conjunction separates a universally quantified result from
a closed example. The second projection gives the example directly, without
requiring any inputs or hypotheses from the universal part.

## T1

```lean
theorem lts_substep_mass_telescoping {C F : Type} [Fintype C] [Fintype F] [DecidableEq C]
    (g : Mesh C F) (cell : C → ℕ) (face : F → ℕ) (top : ℕ)
    (dt : ℝ) (q : F → ℕ → ℝ) :
    Admissible g cell face top → 0 < dt →
    (∀ c, 0 < (period (cell c) : ℝ) * dt) ∧
    (∀ f, booked top dt (cell (g.left f)) (face f) (q f) = integral top dt (face f) (q f) ∧
          booked top dt (cell (g.right f)) (face f) (q f) = integral top dt (face f) (q f)) ∧
    (∀ c, macroChange g cell face top dt q c =
      ∑ f, ((if g.right f = c then (1 : ℝ) else 0) - (if g.left f = c then 1 else 0)) *
        integral top dt (face f) (q f)) ∧
    (∑ c, macroChange g cell face top dt q c) = 0 ∧
    ((∀ f m, m < period top → held (face f) (q f) m = 0) →
      (∀ m, m < period top → ∀ c, stepChange g cell face dt q m c = 0) ∧
      ∀ c, macroChange g cell face top dt q c = 0)
```

## T2

```lean
theorem lts_halo_admissibility_and_work_bound {C F : Type} [Fintype C] [Fintype F]
    [DecidableEq C] (g : Mesh C F) (raw : C → ℕ) (top : ℕ) :
    BoundedLevels raw top →
    let cell := haloCell g raw
    Admissible g cell (haloFace g raw) top ∧
    (∀ c, cell c ≤ raw c) ∧
    (∀ c, updates top (cell c) = 2 ^ (top - cell c)) ∧
    work top cell = (∑ c, 2 ^ (top - cell c)) ∧
    (∑ c, 2 ^ (top - cell c)) ≤ Fintype.card C * 2 ^ top ∧
    ((∃ c, 1 ≤ cell c) → work top cell < Fintype.card C * 2 ^ top)
```

## T3

```lean
theorem drd_srd_mass_conservation_and_operator_psd {C : Type} [Fintype C]
    (S : C → ℝ) (M : C → C → Bool) (dV : C → ℝ) :
    Cover S M →
    (∀ i, 1 ≤ overlap M i) ∧ (∀ j, 0 < mergedStorage S M j) ∧
    (∀ i j, 0 ≤ P M i j) ∧ (∀ i, (∑ j, P M i j) = 1) ∧
    (∀ j, (∑ i, S i * P M i j) = mergedStorage S M j) ∧
    (∑ i, S i * applyA S M dV i) = (∑ i, dV i) ∧
    (∀ uHat, (∑ i, S i * srd S M uHat i) = ∑ i, S i * uHat i) ∧
    (∀ U, massChange S U (drd S M U dV) = ∑ i, dV i) ∧
    (∀ U, massChange S U (srd S M (provisional S U dV)) = ∑ i, dV i) ∧
    (∀ i k, A S M i k = A S M k i) ∧
    ∀ v : C → ℝ,
      (∑ i, ∑ k, v i * A S M i k * v k) =
        (∑ j, (mergedStorage S M j)⁻¹ * (transposeP M v j) ^ 2) ∧
      0 ≤ ∑ i, ∑ k, v i * A S M i k * v k
```

## T4

```lean
theorem srd_equals_drd_plus_antisymmetric_exchange_and_blend :
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (M : C → C → Bool) (U dV : C → ℝ) (s : C → C → ℝ),
      PairData S M s →
      let R := srd S M (provisional S U dV)
      let D := drd S M U dV
      (∀ i k, exchange S M U i k = -exchange S M U k i) ∧
      (∀ i, R i = D i + (S i)⁻¹ * ∑ k, exchange S M U i k) ∧
      massChange S U (pairBlend S M U dV s) = (∑ i, dV i) ∧
      pairBlend S M U dV (fun _ _ => 0) = D ∧
      pairBlend S M U dV (fun _ _ => 1) = R ∧
      (∀ (t : ℝ) i, pairBlend S M U dV (fun _ _ => t) i = (1 - t) * D i + t * R i)) ∧
    (let a := pair 1 1
     let u := pair 1 3
     let d := pair 2 0
     let α := pair 1 0
     Cover a together ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ α false ≠ α true ∧
       massChange a u (cellBlend a together u d α) = 3 ∧
       massChange a u (cellBlend a together u d α) ≠ ∑ i, d i)
```

## T5

```lean
theorem drd_lake_at_rest_vs_srd_disturbance :
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (M : C → C → Bool) (U dV : C → ℝ),
      AtRest S M dV →
      (∀ i, drd S M U dV i = U i) ∧
      (∀ η : ℝ, (∀ i, U i = η) → ∀ i, srd S M (provisional S U dV) i = η)) ∧
    (let a := pair 1 1
     let d := fun _ : Bool => (0 : ℝ)
     AtRest a together d ∧ bed false < shoreStage false ∧
       shoreStage false < shoreStage true ∧ shoreStage true = bed true ∧
       srd a together (provisional a shoreStage d) false = 2 ∧
       srd a together (provisional a shoreStage d) false ≠ shoreStage false ∧
       srd a together (provisional a shoreStage d) true = 2 ∧
       srd a together (provisional a shoreStage d) true < bed true ∧
       ∀ i, drd a together shoreStage d i = shoreStage i)
```

## T6

```lean
theorem srd_merged_volume_positivity_and_drd_nonpositivity_witness :
    (∀ {C : Type} [Fintype C] (S : C → ℝ) (M : C → C → Bool) (uHat : C → ℝ),
      MergedNonneg S M uHat →
      (∀ i, 0 ≤ srd S M uHat i)) ∧
    (let a := pair (1 / 4) 1
     let u := pair 1 3
     let d := pair 0 (-2)
     let e := pair (-2) 0
     (∀ i, 0 ≤ u i) ∧
       MergedNonneg a together (provisional a u d) ∧
       (∀ i, 0 ≤ provisional a u d i) ∧
       drd a together u d false = -3 / 5 ∧ drd a together u d false < 0 ∧
       MergedNonneg a together (provisional a u e) ∧
       provisional a u e false < 0 ∧
       (∀ i, srd a together (provisional a u e) i = 1))
```
