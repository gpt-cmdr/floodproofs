# Kron elimination, local time stepping and discrete solver models

## Round 2 statement surface

The six proposed L1 signatures below use namespace `FloodLeanKronLtsNepinGuarantees`.
Import all six modules from `FloodLeanKronLtsNepinGuarantees/Spec/`. The input examples are
in `FloodLeanKronLtsNepinGuarantees/Witness/Graphs.lean` and
`FloodLeanKronLtsNepinGuarantees/Witness/Models.lean`. The pinned Lean and Mathlib versions
are v4.36.0. No proof body is part of this statement surface.

These are exact finite-dimensional models. Engine correspondence, rounding,
guard tolerances, physical validation and performance lie outside their scope.
The closed examples are independent of the universally quantified results.
NEPIN stands for Nonlinear Elimination Preconditioned Inexact Newton. Here the
face result covers a scalar diagonal majorant. An implementation of a full
nonlinear solver requires separate evidence.

## T1

```lean
theorem iterated_kron_mmatrix_closure_and_linf_cert (a : Network) (ps : List ℕ) :
    a.KronData ps →
    let b := a.reduceNet ps
    b.SDDM ∧ a.SafePivots ps ∧ a.SparseSteps ps ∧ b.edges.card ≤ a.edges.card ∧
    b.total + a.loss ps = a.total ∧ 0 < a.loss ps ∧
    (∀ x, (∑ i ∈ a.nodes, a.flux x i) = 0 ∧ (∑ i ∈ b.nodes, b.flux x i) = 0) ∧
    (∀ x, (∀ i ∈ b.nodes, a.recover ps x i = x i) ∧
      a.balance (a.recover ps x) = b.balance x ∧
      (a.Solves (a.recover ps x) ↔ b.Solves x)) ∧
    (∀ x y ε, 0 ≤ ε → b.Close x y ε →
      a.Close (a.recover ps x) (a.recover ps y) ε ∧
      (0 < ε → ∀ i ∈ a.nodes, i ∉ b.nodes →
        |a.recover ps x i - a.recover ps y i| < ε))
```

## T2

```lean
theorem lts_donor_limiter_positivity_and_conservation :
    (∀ {C F : Type} [Fintype C] [Fintype F] [DecidableEq C] (g : Schedule C F),
      g.LtsData →
      let ticks := Finset.range (period g.top)
      (∀ m < period g.top, ∀ f,
        let c := g.donor f m
        let α := g.alpha (g.ledger m) f m
        0 ≤ α ∧ α ≤ 1 ∧ (g.demand c m ≤ g.volume c m → α = 1)) ∧
      (∀ m < period g.top, ∀ c,
        (∑ f, g.debit (g.ledger m) c f m) = min (g.demand c m) (g.volume c m) ∧
        (¬ g.due c m → g.volume c (m + 1) = g.volume c m)) ∧
      (∀ m ≤ period g.top, ∀ c, 0 ≤ g.volume c m ∧ ∀ f, 0 ≤ (g.ledger m).pending c f) ∧
      (∀ f,
        (∑ m ∈ ticks, g.request f m) = (∑ m ∈ ticks, g.dt * |g.held f m|) ∧
        (∑ m ∈ ticks, g.pulse (g.left f) f m) = (∑ m ∈ ticks, g.pulse (g.right f) f m) ∧
        (∀ c, (g.ledger (period g.top)).pending c f = 0) ∧
        (∑ m ∈ ticks, g.net (g.ledger m) (g.left f) f m) +
          (∑ m ∈ ticks, g.net (g.ledger m) (g.right f) f m) = 0) ∧
      (∑ c, g.macroChange c) = 0) ∧
    (let g := Schedule.mismatch
     g.Inputs ∧ g.cell (g.left ()) ≤ g.face () ∧ g.face () < g.cell (g.right ()) ∧
     (∀ c, g.cell c ≤ g.top) ∧ g.face () ≤ g.top ∧
     (∀ m < period g.top, g.alpha (g.ledger m) () m = 1) ∧
     g.naiveChange false = -4 ∧ g.naiveChange true = 2 ∧
     (∑ c, g.naiveChange c) = -2 ∧ (∑ c, g.macroChange c) = 0)
```

## T3

```lean
theorem staggered_forward_backward_wave_cfl_stability :
    (∀ {C F : Type} [Fintype C] [Fintype F] [DecidableEq C] (a : Wave C F),
      a.WaveData → ∀ z : State C F,
      a.energy (a.next z) = a.energy z ∧
      (∀ n, a.energy (a.orbit z n) = a.energy z) ∧
      ∀ r, a.CFL r →
        0 ≤ a.energy z ∧ (1 - r) * a.physical z ≤ a.energy z ∧
        a.energy z ≤ (1 + r) * a.physical z ∧
        (r < 1 → ∀ n, a.physical (a.orbit z n) ≤ a.energy z / (1 - r) ∧
          a.physical (a.orbit z n) ≤ (1 + r) / (1 - r) * a.physical z)) ∧
    (let a := Wave.edge 2
     let z : State Bool Unit := (fun i => if i then -1 else 1, fun _ => 2)
     a.WaveData ∧ a.CFL 1 ∧ 0 < a.physical z ∧ a.energy z = 0) ∧
    (let a := Wave.edge (9 / 4)
     let z := Wave.expanding
     a.WaveData ∧ (¬ ∃ r, a.CFL r) ∧ 4 < a.dt ^ 2 * (2 * a.g ()) ∧ z.1 false ≠ 0 ∧
     a.next z = scaleState (-2) z ∧ 1 < |(-2 : ℝ)| ∧
     (∀ n, a.orbit z n = scaleState ((-2) ^ n) z) ∧
     ∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, B < |(a.orbit z n).1 false|)
```

## T4

```lean
theorem nonconvex_face_area_picard_cycle_vs_majorant_contraction :
    ((Face.area 1 + Face.area 2) / 2 < Face.area ((1 + 2) / 2) ∧
      (∀ x, Face.InBand x → 0 ≤ Face.area x ∧ 0 < 1 + Face.area x ∧
        Face.InBand (Face.picard x)) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 5 / 3 → Face.area x = 3 / 2 * (x - 1) ∧ 1 < x * (3 / 2)) ∧
      Face.picard 1 = 2 ∧ Face.picard 2 = 1 ∧
      (∀ n, Face.iterate Face.picard 1 (n + 2) = Face.iterate Face.picard 1 n) ∧
      ¬ ∃ y, Face.Converges (Face.iterate Face.picard 1) y) ∧
    (Face.residual Face.capped (4 / 3) = 0 ∧ ∀ M, 3 ≤ M → Face.FaceData Face.capped M) ∧
    (∀ (p : Face.Law) (M : ℝ), Face.FaceData p M →
      let f := Face.damp p M
      let r := Face.rho p M
      0 < Face.diagonal p M ∧ 0 ≤ r ∧ r < 1 ∧
      (∀ x y, Face.band p x → Face.band p y →
        |f x - f y| ≤ r * |x - y| ∧ (x ≤ y → f x ≤ f y)) ∧
      ∃ u, Face.band p u ∧ Face.residual p u = 0 ∧ f u = u ∧
        ∀ x, Face.band p x →
          let z := Face.iterate f x
          Face.band p (f x) ∧ (f x = x ↔ x = u) ∧ (Face.residual p x = 0 ↔ x = u) ∧
          Face.Converges z u ∧ ∀ n, Face.band p (z n) ∧
            |z (n + 1) - u| ≤ r * |z n - u| ∧
            (x ≤ u → z n ≤ z (n + 1) ∧ z (n + 1) ≤ u) ∧
            (u ≤ x → u ≤ z (n + 1) ∧ z (n + 1) ≤ z n))
```

## T5

```lean
theorem warmup_prefix_fork_equivalence_and_history_necessity :
    (∀ {S H F : Type} (step : S × H → F → S × H) (x y : S × H)
        (f g : ℕ → F) (t : ℕ), ForkData x y f g t →
      (∀ n ≤ t, runFrom step f 0 x n = runFrom step g 0 y n) ∧
      (∀ k, runFrom step g t (runFrom step f 0 x t) k = runFrom step g 0 y (t + k))) ∧
    (let z := runFrom memoryStep forcing 0 (0, 0) 1
     ForkData ((0, 0) : ℝ × ℝ) (0, 0) forcing branchForcing 1 ∧
     forcing 1 ≠ branchForcing 1 ∧ z = (2, 2) ∧ z.2 ≠ 0 ∧
     runFrom memoryStep branchForcing 1 z 1 = runFrom memoryStep branchForcing 0 (0, 0) 2 ∧
     (runFrom memoryStep branchForcing 1 (z.1, 0) 1).1 = 5 ∧
     (runFrom memoryStep branchForcing 0 (0, 0) 2).1 = 7 ∧
     (runFrom memoryStep branchForcing 1 (z.1, 0) 1).1 ≠
       (runFrom memoryStep branchForcing 0 (0, 0) 2).1)
```

## T6

```lean
theorem diffusive_multirate_monotonicity_barrier :
    (∀ (d : Diffusion) (l r : ℝ), d.DiffData l r →
      let y := d.frozen l r
      d.dt * d.w / d.sR ≤ 1 ∧ 1 < d.duration * d.w / d.sL ∧
      y = (l - d.duration * d.w * (l - r) / d.sL, r + d.duration * d.w * (l - r) / d.sR) ∧
      y.1 < r ∧ r < y.2 ∧ y.1 < y.2 ∧
      d.sL * y.1 + d.sR * y.2 = d.sL * l + d.sR * r ∧
      (∃! z, d.implicitPair l r z) ∧
      (∀ z, d.implicitPair l r z → r < z.2 ∧ z.2 < z.1 ∧ z.1 < l ∧
        d.sL * z.1 + d.sR * z.2 = d.sL * l + d.sR * r)) ∧
    (let d := Diffusion.exampleEdge
     d.DiffData 1 0 ∧ d.duration * d.w / d.sL = 2 ∧ d.dt * d.w / d.sR = 1 / 4 ∧
     d.frozen 1 0 = (-1, 1) ∧ d.implicitPair 1 0 (1 / 2, 1 / 4))
```

## Interpretation and boundaries

1. Each unordered edge has one representative with increasing labels. The
   degree bound applies after all preceding fill. Each step creates at most
   one new edge and never raises the total edge count. The coefficient sum
   drops by the squared pivot storage divided by its diagonal at each step.
   Recovery preserves the storage-weighted balance including the load term.
   The error bound applies to any pair of core vectors, hence also to an
   exact solution and an approximation. For a positive error budget every
   eliminated row lies strictly inside the bound. Retained rows can attain it.
2. A level of l means 2^l base ticks per interval. Tick m ends at (m+1) dt.
   A signed face rate is held over each face block. Each donor requests
   volume only when its own cell interval closes, using that cell's duration.
   All faces drawing on the same donor share a factor computed from the
   settled stock before the update and the total requested outflow. The
   zero-demand branch returns one without division. A factor can change
   within a block. Accepted transfers are debited once. A receiver that
   is not due accumulates credits in a register until its interval ends.
   Clock admissibility gives the exact raw face integral before limiting.
   Register settlement then balances accepted transfers at synchronization.
   Independent endpoint sampling without registers loses two units in the
   mismatched example, even with unit factors. The registered scheme
   conserves the accepted transfers in that example.
3. The gradient takes left minus right. The flux update adds the gradient
   when the stage update subtracts its literal adjoint. Both signs negative
   would give a growing mode even for small steps. Active edge weights are
   positive. The row bound is sufficient for the two-sided energy estimate.
   The physical energy bound requires r < 1. At equality a nonzero null
   state is exhibited. Above the threshold the nonzero eigenvector with
   eigenvalue −2 certifies spectral radius at least two and unbounded growth.
4. The cycle uses unit storage and load two on [1,2]. Its capped conductance
   also satisfies the general hypotheses with cap one and Lipschitz constant
   3/2. The abstract law allows a nonnegative band [lo,hi], positive storage,
   a load bracketed by the endpoint responses, and a nonnegative bounded
   nondecreasing conductance with Lipschitz constant L. The diagonal is
   storage + cap + M, where M ≥ hi · L covers the dropped contribution.
   Existence, uniqueness and monotone convergence are conclusions on the band.
5. The prefix identity applies to any complete deterministic state. The
   example changes the forcing from one to three at the fork. Both resumed
   branches use that same new forcing. Resetting only the history gives five
   in place of seven. Every post-fork time is represented as t + k.
6. The two-cell comparison allows signed stages. Holding the initial rate
   fixed over the fine updates gives exactly one explicit step over the
   full duration. The fine bound concerns a local coefficient only. Both
   frozen and implicit updates preserve mass, yet only the latter keeps
   the strict ordering in this regime. The numerical example starts with
   nonnegative depths. No larger-network comparison is asserted.
