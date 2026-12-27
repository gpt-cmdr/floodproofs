# Independent Blind Back-Translation & Round 2 Disposition Verification — `domains/lts_drd_conservation`

> Statement review by Gemini 4 Neon in a fresh context. Local paths and the working label were removed for publication. This receipt concerns the statements and non-vacuity witnesses before proof construction.

**Verdict:** `APPROVE` (ready to materialize `Challenge/` and prove)
**Blockers:** `0`
**Majors:** `0`
**Minors:** `0`
**Round 1 Disposition:** All `4` Majors (`M1`–`M4`) and all `6` Minors (`m1`–`m6`) are cleanly and completely resolved with zero regressions.

**Files Audited (strictly read-only isolation; Phase 1 completed blind before reading Round 1 receipt in Phase 2):**
1. `FloodLeanLtsDrdConservation/Spec/Lts.lean`
2. `FloodLeanLtsDrdConservation/Spec/Redistribution.lean`
3. `FloodLeanLtsDrdConservation/Witness/Conservation.lean`
4. `statements.md`
5. (Phase 2 only) `../round-1/audit.md`

---

## 1. Phase 1 Independent Blind Verification (Soundness, Totality & Arithmetic)

### 1.1 Specification Modules (`Spec/Lts.lean` & `Spec/Redistribution.lean`)

- **Module visibility & hygiene:** Both modules use Lean 4 `module` with `@[expose] public section` and `noncomputable section` inside `namespace FloodLeanLtsDrdConservation`. No `private` declarations, no hidden axioms, and zero confidential/private-name leaks.
- **Totality (no `0/0`, `0⁻¹`, or `ℕ`-subtraction traps):**
  - `period level = 2 ^ level ≥ 1` for all `level : ℕ`, so `m / period r` and `m % period l` never divide by zero.
  - `Admissible` (`Lts.lean:45-47`) now includes `BoundedLevels cell top` (`∀ c, cell c ≤ top`), so every cell clock—including isolated cells—fits within the macrostep `2 ^ top`, eliminating any `ℕ` truncated-subtraction hazard on `top - cell c` for any `Admissible` schedule.
  - In `T2`, `BoundedLevels raw top` yields `haloCell g raw c ≤ raw c ≤ top` for every `c` (both incident and isolated), so `top - cell c` is exact with zero underflow.
  - In `Redistribution.lean`, `Cover S M` enforces `∀ i, 0 < S i` and `∀ i, M i i = true`, which guarantees `1 ≤ overlap M i` and `0 < mergedStorage S M j` for every `i, j : C`. Every division/inversion in `provisional`, `P`, `mergedStorage`, `A`, `srd`, and `pairBlend` has a strictly positive denominator.
- **Edge cases verified across `T1`–`T6`:** `C = Empty`, `F = Empty`, isolated cells, self-loops (`left f = right f` cancels via `1 - 1 = 0`), parallel/reversed faces, `top = 0`, `cell = face = top`, asymmetric `M`, unequal positive `S`, arbitrary real symmetric `s`, and `mergedVolume = 0`.

### 1.2 Explicit Verification of Key Revised Claims & Arithmetic

1. **`M4` — Revised `Admissible` bound (`Spec/Lts.lean:42-47`):**
   - `BoundedLevels raw top := ∀ c, raw c ≤ top`
   - `Admissible g cell face top := BoundedLevels cell top ∧ ∀ f, cell (g.left f) ≤ face f ∧ cell (g.right f) ≤ face f ∧ face f ≤ top`
   - **Soundness & provability:**
     - `T1`: Hypothesis strengthened harmlessly; `admissible_witness` satisfies `BoundedLevels cell 2` (`0 ≤ 2`, `1 ≤ 2`).
     - `T2`: Given `BoundedLevels raw top`, for every `c`, if `incident g c` is nonempty then `haloCell g raw c ≤ haloFace g raw f ≤ raw c ≤ top` (picking any incident `f`), and if `incident g c = ∅` then `haloCell g raw c = raw c ≤ top`. Thus `BoundedLevels (haloCell g raw) top` holds unconditionally, and for every `f`, `f ∈ incident g (g.left f)` and `f ∈ incident g (g.right f)` give `haloCell ≤ haloFace ≤ top`. Hence `Admissible g (haloCell g raw) (haloFace g raw) top` is provable.

2. **`M1` — Revised 3-cell `pairData_witness` arithmetic (`Witness/Conservation.lean:47-63`):**
   - Domain: `C = Fin 3`, `S i = 1`, `M i j = true`, `s i k = (i.val + k.val + 1) / 6`, `U i = i.val + 1 = (1, 2, 3)`, `dV i = i.val - 1 = (-1, 0, 1)`.
   - `PairData S M s`: `S i = 1 > 0`, `M i i = true`, and `s i k = (i + k + 1)/6 = (k + i + 1)/6 = s k i`.
   - Off-diagonal pair weights: `s 0 1 = 2/6 = 1/3`, `s 1 2 = 4/6 = 2/3`, so `s 0 1 ≠ s 1 2`.
   - Operator quantities: `overlap M i = 3`, `P M i j = 1/3`, `mergedStorage S M j = 3 · (1/3) = 1`, `A S M i k = ∑_{j=0}^2 (1/3) · 1⁻¹ · (1/3) = 1/3`.
   - Pairwise exchanges (`exchange i k = S_i S_k A_{ik} (U_k - U_i) = (U_k - U_i)/3`):
     - `exchange 0 1 = (2 - 1)/3 = 1/3 > 0`
     - `exchange 1 2 = (3 - 2)/3 = 1/3 > 0`
     - `exchange 1 0 = -1/3`, `exchange 1 1 = 0`.
   - `dV` signs: `dV 0 = -1 < 0`, `dV 2 = 1 > 0`, and `∑ k, dV k = 0`.
   - `DRD` at cell 1: `applyA dV 1 = (1/3)(-1 + 0 + 1) = 0`, so `drd S M U dV 1 = U 1 + 0 = 2`.
   - `SRD` at cell 1: `provisional = (0, 2, 4)`, `mergedVolume j = (1/3)(0 + 2 + 4) = 2` for all `j`, so `srd S M (provisional S U dV) 1 = 3 · (1/3) · (2/1) = 2`.
   - `pairBlend` at cell 1:
     $$\text{pairBlend}(1) = 2 + 1^{-1} \left(s_{10}\,\text{exchange}_{10} + s_{11}\,\text{exchange}_{11} + s_{12}\,\text{exchange}_{12}\right) = 2 + \left(\frac{1}{3}\cdot\left(-\frac{1}{3}\right) + \frac{1}{2}\cdot 0 + \frac{2}{3}\cdot\frac{1}{3}\right) = 2 + \frac{1}{9} = \frac{19}{9}.$$
   - **Result:** Exact. Because both global endpoints yield `2` at cell 1 while `pairBlend` yields `19/9 ≠ 2`, this genuinely separates non-uniform symmetric pairwise blending from any uniform scalar blend `(1 - t) D + t R`.

3. **`M2` — Revised 2-edge + isolated cell `boundedLevels_witness` (`Witness/Conservation.lean:25-37`):**
   - Domain: `C = Fin 4`, `F = Bool`, `raw = Fin.val = (0, 1, 2, 3)`, `top = 3`, `g.left = (false ↦ 0, true ↦ 1)`, `g.right = (false ↦ 1, true ↦ 2)` (chain `0 → 1 → 2` plus isolated cell `3`).
   - Face pass: `haloFace false = min 0 1 = 0`, `haloFace true = min 1 2 = 1`.
   - Incidence sets: `incident 0 = {false}`, `incident 1 = {false, true}`, `incident 2 = {true}`, `incident 3 = ∅`.
   - Cell pass: `haloCell 0 = 0`, `haloCell 1 = min 0 1 = 0`, `haloCell 2 = 1`, `haloCell 3 = raw 3 = 3`.
   - Every conjunct holds and is decidable (`unfold BoundedLevels; decide`): `BoundedLevels raw 3`, `g.right false = 1 = g.left true`, `haloFace false = 0 < 1 = haloFace true`, `haloCell (g.left true) = 0 < 1 = haloFace true`, `haloCell (g.left true) = 0 < 1 = haloCell (g.right true)`, `haloFace true = 1 = haloCell (g.right true)`, `1 ≤ haloCell 2`, `incident 3 = ∅`, `haloCell 3 = raw 3 = 3 = top`.

4. **`M3` — Explicit `massChange` conjuncts in `T3` (`statements.md:62-78`):**
   - `(∀ U, massChange S U (drd S M U dV) = ∑ i, dV i)` holds directly from `drd S M U dV i - U i = applyA S M dV i` and `(∑ i, S i * applyA S M dV i) = ∑ i, dV i`.
   - `(∀ U, massChange S U (srd S M (provisional S U dV)) = ∑ i, dV i)` holds from `∑ i, S i * srd S M uHat i = ∑ i, S i * uHat i` applied to `uHat = provisional S U dV`, using `S i > 0` (`Cover S M`) to simplify `S i * (U i + dV i / S i) - S i * U i = dV i`.

5. **Additional revised conjuncts & witnesses independently verified:**
   - **T1 (`statements.md:30-45`):** `∀ c, 0 < (period (cell c) : ℝ) * dt` holds since `period (cell c) = 2 ^ (cell c) ≥ 1` and `0 < dt`. Per-cell exactness `macroChange ... c = ∑ f, ((if g.right f = c then 1 else 0) - (if g.left f = c then 1 else 0)) * integral ...` holds because swapping `∑ m` and `∑ f` replaces `pulse` by `booked`, non-incident faces and self-loops have indicator coefficient `0`, and incident non-loop endpoints satisfy `booked = integral`.
   - **T4–T6 (`statements.md:82-143`):** Outer conjunction cleanly separates the polymorphic universal theorem from the closed `Bool` example; all concrete rational arithmetic matches:
     - `T4`: `cellBlend = (3, 4)`, `massChange = 3 ≠ 2 = ∑ d`.
     - `T5`: `srd ... false = 2 ≠ 1 = shoreStage false`, `srd ... true = 2 < 3 = bed true`, `drd = shoreStage`.
     - `T6`: `drd ... false = -3/5 < 0` despite `provisional a u d = (1, 1) ≥ 0`; `srd ... i = 1` despite `provisional a u e false = -7 < 0`.
   - **`atRest_witness` (`Witness/Conservation.lean:65-71`):** `S = pair 2 1`, asymmetric `M i j = !i || j` (`M false true = true`, `M true false = false`), `dV = 0`, `U = shoreStage = (1, 3)`. All conjuncts hold.
   - **`mergedNonneg_witness` (`Witness/Conservation.lean:73-82`):** `S = pair (1/4) 1`, asymmetric `M i j = i || !j` (`overlap = (1, 2)`, `P = [[1, 0], [1/2, 1/2]]`), `uHat = pair (-5) 3`. `mergedVolume false = 1·(-5/4) + (1/2)·3 = 1/4 ≥ 0`, `mergedVolume true = 0 + (1/2)·3 = 3/2 ≥ 0`. Exact.

---

## 2. Phase 2 Item-by-Item Disposition Table (Round 1 → Round 2)

| ID | Round 1 Severity | Round 1 Finding | Round 2 Resolution | Status |
|---|---|---|---|---|
| **M1** | Major | `pairData_witness` on `Bool` was degenerate (only 1 off-diagonal pair; diagonal `exchange i i = 0` made `pairBlend` indistinguishable from scalar blending). | Upgraded to `Fin 3` (`Witness/Conservation.lean:47-63`) with `s 0 1 = 1/3 ≠ 2/3 = s 1 2`, positive `exchange` on both pairs, `drd 1 = 2`, `srd 1 = 2`, and `pairBlend 1 = 19/9`. | **RESOLVED** |
| **M2** | Major | `boundedLevels_witness` used 1 edge (`F = Unit`), collapsing `haloCell = haloFace` on all incident cells. | Upgraded to 2-edge chain `0 → 1 → 2` + isolated cell `3` on `Fin 4` with `F = Bool` (`Witness/Conservation.lean:25-37`), witnessing `haloCell (g.left true) < haloFace true = haloCell (g.right true)`, `1 ≤ haloCell 2`, and `incident 3 = ∅` with `haloCell 3 = raw 3 = top`. | **RESOLVED** |
| **M3** | Major | `T3` omitted explicit `drd` and `massChange` conjuncts despite its name `drd_srd_mass_conservation_and_operator_psd`. | Added both `(∀ U, massChange S U (drd S M U dV) = ∑ i, dV i)` and `(∀ U, massChange S U (srd S M (provisional S U dV)) = ∑ i, dV i)` to `T3` (`statements.md:72-73`). | **RESOLVED** |
| **M4** | Major | `Admissible` left isolated cell levels unbounded by `top`. | Moved `BoundedLevels` above `Admissible` and strengthened `Admissible` to `BoundedLevels cell top ∧ ∀ f, ...` (`Spec/Lts.lean:42-47`), updating `admissible_witness` accordingly. | **RESOLVED** |
| **m1** | Minor | Unused `0 < dt` hypothesis and implicit per-cell macrostep identity in `T1`. | Added `(∀ c, 0 < (period (cell c) : ℝ) * dt)` and the explicit per-cell `macroChange` identity to `T1` (`statements.md:35, 38-40`), with preamble note on linearity in `dt`. | **RESOLVED** |
| **m2** | Minor | Ground `Bool` counterexamples were nested under universal `{C : Type}` hypotheses in `T4`–`T6`. | Restructured `T4`–`T6` (`statements.md:25-27, 82-143`) with an outer conjunction separating the polymorphic theorem from the closed `Bool` example. | **RESOLVED** |
| **m3** | Minor | `T5` omitted dry-cell stage-below-bed pathology (`srd ... true = 2 < bed true`). | Added both `srd a together (provisional a shoreStage d) true = 2` and `srd a together (provisional a shoreStage d) true < bed true` to `T5` (`statements.md:119-120`). | **RESOLVED** |
| **m4** | Minor | Non-standard `Mathlib.Basic.Real.Basic` import path needed toolchain-pin confirmation. | Documented in `statements.md:19-21` that Lean/Mathlib v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) defines reals in `Mathlib.Basic.Real.Basic` and deprecates `Mathlib.Data.Real.Basic`. | **RESOLVED** |
| **m5** | Minor | Unused `Finset.filter_*` simp lemmas in `cover_witness`; symmetric `together` in `atRest_witness` and `mergedNonneg_witness`. | Cleaned `cover_witness` (`Witness/Conservation.lean:39-45`) and upgraded both `atRest_witness` (`65-71`) and `mergedNonneg_witness` (`73-82`) to asymmetric `M` with unequal `S` and distinct positive merged volumes (`1/4` and `3/2`). | **RESOLVED** |
| **m6** | Minor | Unconstrained range of `s` in `PairData` lacked docstring clarification. | Added docstring on `PairData` (`Spec/Redistribution.lean:45-48`) clarifying that conservation requires symmetry alone and `[0, 1]` bounds are a separate interpolation choice. | **RESOLVED** |

---

## 3. New Findings & Trust-Boundary Audit

- **New Blockers:** None (`0`).
- **New Majors:** None (`0`).
- **New Minors:** None (`0`).
- **Regressions / Vacuity / Totality / Leaks:** None detected. `Witness/Conservation.lean` imports `Mathlib.Algebra.BigOperators.Fin` privately (appropriate since `Fin.sum_univ_three` is only used inside the proof term of `pairData_witness`, not in any public signature). All theorem signatures in `statements.md` align cleanly with `Spec/Lts.lean` and `Spec/Redistribution.lean`.

**Final Decision:** **`APPROVE`** — ready to materialize `Challenge/` and prove `T1`–`T6`.
