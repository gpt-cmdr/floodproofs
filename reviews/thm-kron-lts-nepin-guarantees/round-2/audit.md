# Independent Blind Back-Translation & Round 2 Disposition Verification — Draft PR G (`domains/kron_lts_nepin_guarantees`)

**Scope note.** Gemini 4 Neon reviewed the statements and witnesses before proof construction. The six specification files listed below form the trusted model definitions. Local file prefixes have been removed. The verdict applies to statement review only.

- **Auditor Role:** Independent, fresh-context formal-methods & numerical-analysis referee
- **Protocol:** Strict two-phase isolation — Phase 1 blind back-translation and independent verification of the 9 revised files completed in full *before* reading the Round 1 receipt (`../round-1/audit.md`) in Phase 2.
- **Files Audited (Read-Only):**
  1. `statements.md`
  2. `FloodLeanKronLtsNepinGuarantees/Spec/Diffusion.lean`
  3. `FloodLeanKronLtsNepinGuarantees/Spec/Face.lean`
  4. `FloodLeanKronLtsNepinGuarantees/Spec/Fork.lean`
  5. `FloodLeanKronLtsNepinGuarantees/Spec/Kron.lean`
  6. `FloodLeanKronLtsNepinGuarantees/Spec/Transfers.lean`
  7. `FloodLeanKronLtsNepinGuarantees/Spec/Waves.lean`
  8. `FloodLeanKronLtsNepinGuarantees/Witness/Graphs.lean`
  9. `FloodLeanKronLtsNepinGuarantees/Witness/Models.lean`
  10. *(Phase 2 only)* `../round-1/audit.md`

---

## Executive Verdict

**Verdict: `APPROVE`** — Ready to materialize `Challenge/` and proceed to formal proof engineering.

- **New Blockers:** **0**
- **New Majors:** **0**
- **New Minors:** **0**
- **Round 1 Disposition:** **10 / 10 RESOLVED** (`M1`–`M3` and `m1`–`m7` all cleanly addressed with zero regressions, zero vacuity traps, zero `0/0` or `0⁻¹` totality hazards, zero `ℕ` truncated-subtraction hazards, and zero clean-room leaks).

---

## 1. Round 1 Disposition Table (`M1`–`M3`, `m1`–`m7`)

| ID | Round 1 Finding | Round 2 Resolution Verified | Status |
|---|---|---|---|
| **M1** | Unused degree-$\le 2$ pivot restriction in `Network.Legal` (`T1`) | Added canonical unordered `Network.edges` (`e.1 < e.2 ∧ a.w e.1 e.2 ≠ 0`) and `Network.SparseSteps` (`(b.edges \ a.edges).card ≤ 1 ∧ b.edges.card ≤ a.edges.card`) in `Spec/Kron.lean:64-73`; added `a.SparseSteps ps ∧ b.edges.card ≤ a.edges.card` to `T1` (`statements.md:23`). Degree $\le 2$ is now sharply used. | **RESOLVED** |
| **M2** | Postulated `Affordable`, dead `alpha ∈ [0,1]` hypothesis, and full-face-block sub-tick overcharging (`T2`) | Redesigned `Spec/Transfers.lean` around `Ledger (stock, pending)`, end-of-interval `due`, cell-step `pulse`/`request`/`demand`, and constructive clipped donor limiter `factor V D := if 0 < D then min 1 (max 0 (V / D)) else 1`. `LtsData` is purely `Clocks ∧ Inputs` (zero dead hypotheses); `α ∈ [0,1]`, saturation `α = 1`, exact debit `min (demand c m) (volume c m)`, positivity of both `volume` and `pending`, raw face-integral identity, register settlement, and conservation are all derived conclusions. `Schedule.mismatch` contrasts unregistered `naiveChange` (`-4 + 2 = -2`, even with `α = 1`) against registered `macroChange` (`0`). | **RESOLVED** |
| **M3** | `T4` majorant contraction hardcoded to one 1D map; `Spec/Face.lean` ledger mislabeled concrete defs as `abstract-input` | Introduced abstract `Face.Law` (`lo, hi, s, q, A, cap, lip`), `band`, `residual`, `FaceData p M`, `diagonal`, `damp`, `rho`, and `Face.capped` in `Spec/Face.lean:28-64`. `T4` now proves: (1) concrete Picard 2-cycle, (2) bridge `residual capped (4/3) = 0 ∧ ∀ M ≥ 3, FaceData capped M`, and (3) universally quantified existence, uniqueness, band invariance, monotonicity, and `rho`-contraction over arbitrary `(p : Face.Law) (M : ℝ)` satisfying `FaceData p M`. Abstraction ledger updated accurately (`Spec/Face.lean:10-13`). | **RESOLVED** |
| **m1** | Redundant final conjunct in `T1`; strict contraction on eliminated rows unstated | Removed redundant specialized conjunct; upgraded `Close` clause to include strict eliminated-row contraction: `0 < ε → ∀ i ∈ a.nodes, i ∉ b.nodes → \|a.recover ps x i - a.recover ps y i\| < ε` (`statements.md:29-31`). | **RESOLVED** |
| **m2** | Uniform `s=w=b=1` and zero-flux vectors in `kron_witness` | Upgraded `pathFour` (`Witness/Graphs.lean:15-21`) to asymmetric storages `(2,1,1,3)`, distinct edge weights `(1,2,3)`, loads `(1,1,2,15)`, non-constant exact core `(1,4)`, opposite-sign perturbed core `(3/2, 7/2)`, nonzero fluxes (`-9/10`, `-3/5`), asymmetric fill (`1/2`, `3/10`), and exact vs perturbed eliminated-row values (`3` vs `11/4`). | **RESOLVED** |
| **m3** | Single-block constant-rate `lts_witness` | Upgraded `staggered` (`Witness/Graphs.lean:54-62`) to two face blocks (`face = 1 < 2 = top`), flow reversal (`q = 2` then `-1`), staggered cells (`cell false = 0 < 1 = cell true`), dry slow receiver accumulating pending credits (`2`), mid-block limiter activation (`α = 1` then `1/2`), settlement (`volume true 2 = 3`), and reverse flow (`volume false 4 = 2, volume true 4 = 1`). | **RESOLVED** |
| **m4** | `T3` companion upper bound, `¬ ∃ r, a.CFL r`, and 1-edge `wave_witness` | Added `a.energy z ≤ (1 + r) * a.physical z` and `a.physical (a.orbit z n) ≤ (1 + r) / (1 - r) * a.physical z` to `T3` Part 1; added `¬ ∃ r, a.CFL r` to `T3` Part 3 (`statements.md:62-70`). Upgraded `wave_witness` (`Witness/Models.lean:15-26`) to parallel edges (`Wave Bool Bool`) with unequal storages (`2 ≠ 4`) and conductances (`1/4 ≠ 3/4`). | **RESOLVED** |
| **m5** | `T5` Part 2 used identical forcing on both branches | Added `branchForcing` (`Spec/Fork.lean:40`, `2` then `3`) diverging from `forcing` (`2` then `1`) at `t = 1`. `T5` Part 2 now proves `ForkData (0,0) (0,0) forcing branchForcing 1`, `forcing 1 ≠ branchForcing 1`, full-state resumption matching `7`, and zeroed-history resumption giving `5 ≠ 7`. Scope clearly documented in `statements.md` Interpretation #5. | **RESOLVED** |
| **m6** | Unused `0 ≤ r`, unstated explicit collapse & implicit conservation in `T6` | Removed `0 ≤ r` from `DiffData` (`Spec/Diffusion.lean:38`, allowing signed stages); added explicit collapse `y = (l - duration * w * (l - r) / sL, r + duration * w * (l - r) / sR)` and implicit conservation `sL * z.1 + sR * z.2 = sL * l + sR * r` to `T6` (`statements.md:124-131`); 2-cell scope explicitly stated in Interpretation #6. | **RESOLVED** |
| **m7** | Clean-room confirmation of `nepin` acronym | Explicitly defined and bounded in `statements.md:14-16` ("NEPIN stands for Nonlinear Elimination Preconditioned Inexact Newton. Here the face result covers a scalar diagonal majorant. An implementation of a full nonlinear solver requires separate evidence."). Zero proprietary/client/unapproved names across all 9 files. | **RESOLVED** |

---

## 2. Independent Verification of the Major Upgraded Theorems (`T1`, `T2`, `T4`)

### 2.1 Upgraded `T1`: Edge-Count Non-Growth + Strict Eliminated-Row Contraction (`Spec/Kron.lean`)

1. **Per-step sparsity and edge-count non-growth (`SparseSteps` & `b.edges.card ≤ a.edges.card`):**
   - `a.edges` canonically represents each undirected active edge once via `e ∈ a.nodes ×ˢ a.nodes` with `e.1 < e.2 ∧ a.w e.1 e.2 ≠ 0`.
   - Under `a.SDDM` and `a.Legal (p :: ps)`, the active neighbor set $N_a(p) = \{j \in a.\text{nodes} \setminus \{p\} \mid a.w(p, j) \ne 0\}$ has cardinality $|N_a(p)| \le 2$, and since $a.w \ge 0$ and $a.\text{diag}(p) > 0$, fill $w_{ip} w_{pj} / d_p \ge 0$ never cancels any retained edge.
   - **Case $|N_a(p)| = 0$:** $b.\text{edges} = a.\text{edges}$; $|b.\text{edges} \setminus a.\text{edges}| = 0 \le 1$, $|b.\text{edges}| = |a.\text{edges}|$.
   - **Case $|N_a(p)| = 1$ ($N_a(p) = \{u\}$):** No retained pair $(i, j)$ has both $w_{ip} \ne 0$ and $w_{pj} \ne 0$; the edge $(\min(p,u), \max(p,u))$ is removed. $|b.\text{edges} \setminus a.\text{edges}| = 0 \le 1$, $|b.\text{edges}| = |a.\text{edges}| - 1 \le |a.\text{edges}|$.
   - **Case $|N_a(p)| = 2$ ($N_a(p) = \{u, v\}$ with $u < v$):** The two distinct edges $(\min(p,u), \max(p,u))$ and $(\min(p,v), \max(p,v))$ belong to $a.\text{edges} \setminus b.\text{edges}$, while $b.\text{edges} \setminus a.\text{edges} \subseteq \{(u, v)\}$ has cardinality $\le 1$. Thus $|b.\text{edges} \setminus a.\text{edges}| \le 1$ and $|b.\text{edges}| \le |a.\text{edges}| - 2 + 1 = |a.\text{edges}| - 1 \le |a.\text{edges}|$.
   - Induction along `ps` yields `a.SparseSteps ps` and `b.edges.card ≤ a.edges.card`.
   - **Edge cases verified:** `b.nodes = ∅` (complete elimination of all nodes, e.g. 1-node graph `{0}` with `ps = [0]`), isolated pivots, and `u = v` or `u ∉ a.nodes` in the existential witness of `Legal` all satisfy every conjunct.

2. **Strict eliminated-row $L_\infty$ contraction:**
   - Single step (`p :: ps'`): Let $x_1 = (a.\text{eliminate } p).\text{recover } ps' \, x$, $y_1 = (a.\text{eliminate } p).\text{recover } ps' \, y$, and $x_0 = a.\text{liftRow } p \, x_1$, $y_0 = a.\text{liftRow } p \, y_1$.
   - Assume $b.\text{Close } x \, y \, \varepsilon$ with $\varepsilon \ge 0$. By IH, $(a.\text{eliminate } p).\text{Close } x_1 \, y_1 \, \varepsilon$, and when $\varepsilon > 0$, $|x_1(i) - y_1(i)| < \varepsilon$ for all $i \in (a.\text{eliminate } p).\text{nodes} \setminus b.\text{nodes}$.
   - For $i = p$:
     $$|x_0(p) - y_0(p)| = \left|\frac{\sum_{j \in a.\text{nodes} \setminus \{p\}} w_{pj} (x_1(j) - y_1(j))}{d_p}\right| \le \frac{c_p}{d_p}\varepsilon.$$
     Since $s_p > 0$ and $c_p \ge 0$, $0 \le c_p / d_p < 1$, giving $|x_0(p) - y_0(p)| \le \varepsilon$ (for $\varepsilon \ge 0$) and strictly $|x_0(p) - y_0(p)| < \varepsilon$ (for $\varepsilon > 0$).
   - For $i \in a.\text{nodes} \setminus b.\text{nodes}$ with $i \ne p$: $i \in (a.\text{eliminate } p).\text{nodes} \setminus b.\text{nodes}$ and $a.\text{liftRow } p$ preserves $x_1(i), y_1(i)$ unchanged, so $|x_0(i) - y_0(i)| = |x_1(i) - y_1(i)| < \varepsilon$.
   - Duplicate pivots are impossible because `eliminate` erases `p` and `Legal` requires membership at each step.
   - All other `T1` clauses (`SDDM`, `SafePivots`, `b.total + a.loss ps = a.total`, `0 < a.loss ps`, zero flux sums, core-value preservation, unconditional `balance` equality, `Solves` equivalence) remain exact and verified.

### 2.2 Upgraded `T2`: Constructive Clipped Donor Limiter + Pending-Credit Clock + Mismatch Loss (`Spec/Transfers.lean`)

1. **Constructive limiter & totality (`factor`, `alpha`, `debit`):**
   - `factor V D := if 0 < D then min 1 (max 0 (V / D)) else 1` avoids `0/0` cleanly by branching on `0 < D`.
   - For every `m < period g.top` and `f` with donor `c = g.donor f m`:
     - If $D \le 0$: $\alpha = 1 \in [0, 1]$, and $D \le V \implies \alpha = 1$.
     - If $D > 0$: $\alpha = \min(1, \max(0, V/D)) \in [0, 1]$; if $D \le V$, then $V/D \ge 1 \implies \alpha = 1$.
   - Joint induction on `m` for positivity (`0 ≤ volume c m` and `0 ≤ (ledger m).pending c f`):
     - Base `m = 0`: `initial c ≥ 0` (from `Inputs`) and `pending = 0`.
     - Step `m → m + 1`: Since all outgoing faces of donor `c` share the same factor `factor V D` where $V = \text{volume } c \, m \ge 0$ and $D = \text{demand } c \, m \ge 0$:
       $$\sum_f \text{debit}(v, c, f, m) = \text{factor}(V, D) \cdot D = \min(D, V)$$
       (checking both $D = 0 \implies 0 = \min(0, V)$ since $V \ge 0$, and $D > 0 \implies \min(1, V/D) \cdot D = \min(D, V)$ since $V/D \ge 0$).
     - Thus $\text{volume } c \, (m + 1) = (V - \min(D, V)) + \sum_f \text{released}(v, c, f, m) \ge 0$, and `pending` stays $\ge 0$ since `incoming ≥ 0`.
   - Inactive-cell invariance (`¬ g.due c m → g.volume c (m + 1) = g.volume c m`): When `¬ g.due c m`, `released = 0` directly and any face with `donor f m = c` has `pulse c f m = 0`, hence `request = 0`, `debit = 0`, `net = 0`.

2. **Clock admissibility, raw integrals, register settlement & macro conservation:**
   - Under `Clocks`, $2^{\text{cell}(c)} \mid 2^{\text{face}(f)} \mid 2^{\text{top}}$ for both endpoints $c \in \{\text{left } f, \text{right } f\}$. Within each face block $k < 2^{\text{top}-\text{face}(f)}$, `held f m = q f k` is constant (so `donor f m` is constant over the block), and each endpoint cell $c$ has exactly $2^{\text{face}(f)-\text{cell}(c)}$ ticks where `(m + 1) % period (cell c) = 0`. Summing gives exact block and macro integrals:
     $$\sum_{m < 2^{\text{top}}} \text{request } f \, m = \sum_{m < 2^{\text{top}}} \Delta t \, |\text{held } f \, m|, \qquad \sum_{m < 2^{\text{top}}} \text{pulse}(\text{left } f, f, m) = \sum_{m < 2^{\text{top}}} \text{pulse}(\text{right } f, f, m).$$
   - Register settlement: At $m = 2^{\text{top}} - 1$ (valid since $2^{\text{top}} \ge 1$ even when $\text{top} = 0$), $m + 1 = 2^{\text{top}}$ is divisible by $2^{\text{cell}(c)}$ for every $c$, so `g.due c (period g.top - 1)` holds for all $c$, forcing `(g.ledger (period g.top)).pending c f = 0`.
   - Telescoping register identity: For every `m, c, f`, in both `due` and `¬ due` branches,
     $$\text{released}(v_m, c, f, m) = \text{incoming}(v_m, c, f, m) - \bigl(v_{m+1}.\text{pending}(c, f) - v_m.\text{pending}(c, f)\bigr).$$
     Summing over $m \in \text{Finset.range}(2^{\text{top}})$ cancels the boundary terms ($0 - 0$), giving $\sum_m \text{released} = \sum_m \text{incoming}$. Because `left f ≠ right f` (`Inputs`), for each tick $m$, $\{\text{donor } f \, m, \text{receiver } f \, m\} = \{\text{left } f, \text{right } f\}$, so
     $$\sum_m \text{net}(v_m, \text{left } f, f, m) + \sum_m \text{net}(v_m, \text{right } f, f, m) = \sum_m (\text{transfer } f \, m - \text{transfer } f \, m) = 0,$$
     and non-incident cells have identically zero `incoming`, `debit`, `pending`, `released`, and `net`, yielding $\sum_c \text{macroChange } c = 0$.

3. **Mismatch counterexample (`Schedule.mismatch`):**
   - Verified tick-by-tick: `cell false = 0 ≤ 0 = face () < 1 = cell true ≤ 1 = top`, `q = (3, 1)`, `initial = (4, 0)`.
   - `m = 0`: `pulse false = 3`, `pulse true = 0`; `demand false = 3 ≤ 4`, `α = 1`, `stock = (1, 0)`, `pending true = 3`.
   - `m = 1`: `pulse false = 1`, `pulse true = 2`; `demand false = 1 ≤ 1`, `α = 1`, `released true = 3 + 1 = 4`, `stock = (0, 4)`, `pending = 0`.
   - Thus `naiveChange false = -4`, `naiveChange true = 2`, `∑ naiveChange = -2`, while `∑ macroChange = -4 + 4 = 0`. Exact!

### 2.3 Upgraded `T4`: Abstract Monotone Lipschitz Existence, Uniqueness & Contraction (`Spec/Face.lean`)

1. **Well-posedness & totality (`FaceData p M`):**
   - From `0 ≤ p.lo < p.hi`, `band p p.lo` holds, so `0 ≤ p.A p.lo ≤ p.cap` (`0 ≤ p.cap`).
   - From `0 < p.hi`, `0 ≤ p.lip`, and `p.hi * p.lip ≤ M`, we have `0 ≤ M`.
   - Since `0 < p.s`, $D := \text{diagonal } p \, M = p.s + p.cap + M \ge p.s > 0$ (no division by zero in `damp` or `rho`), and $r := \text{rho } p \, M = 1 - p.s / D \in [0, 1)$ (including the degenerate linear case $p.\text{cap} = M = 0 \implies r = 0$, which satisfies every clause cleanly).

2. **Two-sided secant bounds, monotonicity & $r$-contraction on `band p`:**
   - For $p.\text{lo} \le x \le y \le p.\text{hi}$, using the exact algebraic split
     $$R(y) - R(x) = (p.s + p.A(x))(y - x) + (p.A(y) - p.A(x))\, y$$
     together with $0 \le p.A(x) \le p.\text{cap}$, $0 \le p.A(y) - p.A(x) \le p.\text{lip}\,(y - x)$, and $0 \le y \le p.\text{hi}$:
     $$p.s\,(y - x) \le R(y) - R(x) \le (p.s + p.\text{cap} + p.\text{hi}\cdot p.\text{lip})(y - x) \le D\,(y - x).$$
   - Dividing by $D > 0$ gives $0 \le f(y) - f(x) \le r(y - x)$, establishing both monotonicity (`x ≤ y → f x ≤ f y`) and `|f x - f y| ≤ r * |x - y|` on `band p`.

3. **Band invariance, existence, uniqueness & two-sided monotone convergence:**
   - Endpoint bracketing $R(p.\text{lo}) \le 0 \le R(p.\text{hi})$ gives $p.\text{lo} \le f(p.\text{lo}) \le f(x) \le f(p.\text{hi}) \le p.\text{hi}$ for all $x \in \text{band } p$.
   - Completeness of `[p.lo, p.hi]` (via Banach fixed-point theorem or supremum of the bounded increasing sequence `iterate f p.lo n`) yields $u \in \text{band } p$ with $f(u) = u \iff R(u) = 0$; $r < 1$ makes $u$ unique.
   - For any $x \in \text{band } p$, strict monotonicity of $R$ ($R(y) - R(x) \ge p.s(y - x)$) implies $x \le u \implies R(x) \le 0 \implies x \le f(x) \le f(u) = u$, and symmetrically $u \le x \implies u \le f(x) \le x$. Induction yields the monotone sandwich inequalities and $|z(n+1) - u| \le r |z(n) - u|$ (hence `Face.Converges z u`) for all $n$.
   - Edge cases verified: $p.\text{lo} = 0$, $p.\text{lip} = 0$, $r = 0$, root at an endpoint $u \in \{p.\text{lo}, p.\text{hi}\}$, and concrete bridge `Face.capped` with $M \ge 3$ and root $4/3$.

---

## 3. Regression Check on `T3`, `T5`, `T6`, Totality, Witnesses & Clean-Room Scope

- **`T3` (`Spec/Waves.lean`, `statements.md:57-70`):** Exact shadow-energy conservation, sharp AM-GM coercivity `(1 - r) P ≤ E ≤ (1 + r) P`, direct ratio bound `P(orbit z n) ≤ (1 + r)/(1 - r) * P(z)` for `r < 1`, null state at `r = 1` (`Wave.edge 2`), and supercritical eigenvector blow-up with `¬ ∃ r, a.CFL r` (`Wave.edge (9/4)`). All exact.
- **`T5` (`Spec/Fork.lean`, `statements.md:94-108`):** Exact prefix/fork semigroup identity (including `t = 0`) and concrete diverging-forcing counterexample (`forcing 1 = 1 ≠ 3 = branchForcing 1`, resumed state `7` vs zeroed-history `5`). All exact.
- **`T6` (`Spec/Diffusion.lean`, `statements.md:112-135`):** Exact signed-stage frozen-flux collapse, order inversion `y.1 < r < y.2`, explicit and implicit mass conservation, unique implicit solution with `r < z.2 < z.1 < l`, and concrete `exampleEdge` verification. All exact.
- **Totality (`0/0`, `0⁻¹`) & `ℕ`-subtraction:** Re-audited every division and natural-number operation across all 6 `Spec/*.lean` files and `statements.md`. **Zero `0/0` or `0⁻¹` traps; zero `ℕ` subtractions.**
- **Witnesses (`Witness/Graphs.lean`, `Witness/Models.lean`):** All 6 witnesses (`kron_witness`, `lts_witness`, `wave_witness`, `face_witness`, `fork_witness`, `diffusion_witness`) hand-verified for exact arithmetic and non-degeneracy. Every witness exercises asymmetric parameters, boundary transitions, and non-trivial dynamics.
- **Clean-room / scope boundaries:** Every `Spec/*.lean` ledger matches its formal definitions accurately; `statements.md` clearly states finite-dimensional scope and defines `NEPIN`; zero private/proprietary names or leaks.

---

## 4. Final Sign-Off

All Round 1 Majors (`M1`–`M3`) and Minors (`m1`–`m7`) are fully resolved with **0 Blockers, 0 Majors, and 0 Minors** remaining.

**Decision: `APPROVE`** — Cleared to materialize `Challenge/` and proceed to proofs.
