# Independent Blind Back-Translation & Mathematical Audit (Round 1) — `domains/lts_drd_conservation`

> Statement review by Gemini 4 Neon in a fresh context. Local paths and the working label were removed for publication. This receipt concerns the statements and non-vacuity witnesses before proof construction.
> This review describes the original version. See [Round 2](../round-2/audit.md) for the disposition of every finding.

**Verdict:** `REVISE`
**Blockers:** `0` (all six proposed theorems `T1`–`T6` and all six witnesses are mathematically true and free of `0/0`, `0⁻¹`, or `ℕ`-subtraction bugs)
**Majors:** `4` (`M1`–`M4`: two witness-degeneracy gaps, one missing explicit `drd`/`massChange` conjunct in `T3`, and one missing isolated-cell upper bound in `Admissible`)
**Minors:** `6` (`m1`–`m6`: unused `hdt` hypothesis, bundled ground counterexamples, dry-cell below-bed note in `T5`, `Mathlib.Basic.Real.Basic` import check, unused simp lemmas & symmetric-cover witnesses, and `PairData` range note)

**Files Audited (strictly read-only isolation):**
1. `FloodLeanLtsDrdConservation/Spec/Lts.lean`
2. `FloodLeanLtsDrdConservation/Spec/Redistribution.lean`
3. `FloodLeanLtsDrdConservation/Witness/Conservation.lean`
4. `statements.md`

---

## 1. Blind Back-Translation (Formal → Plain Mathematical Prose)

### 1.1 `Spec/Lts.lean`

- **`Mesh C F`** (`Lts.lean:34-36`): A directed multigraph (quiver) with cell vertex type `C`, oriented face edge type `F`, and endpoint maps $\text{left}, \text{right} : F \to C$. Permits empty `C`/`F`, isolated cells, parallel faces, opposite-oriented face pairs, and self-loops ($\text{left}(f) = \text{right}(f)$).
- **`period level`** (`Lts.lean:40`): Dyadic step multiplicity $P(\ell) = 2^\ell \in \mathbb{N}_{\ge 1}$. Higher level means a coarser (longer) clock period.
- **`Admissible g cell face top`** (`Lts.lean:42-43`): For every face $f \in F$, $\ell_{\text{left}(f)} \le r_f \le L_{\text{top}}$ and $\ell_{\text{right}(f)} \le r_f \le L_{\text{top}}$, where $\ell_c = \text{cell}(c)$ and $r_f = \text{face}(f)$. Note: imposes **no bound** on $\text{cell}(c)$ when $c$ has no incident faces (see **M4**).
- **`held r q m`** (`Lts.lean:46`): Piecewise-constant flux sampled by face block: $\tilde{q}(m) = q(\lfloor m / 2^r \rfloor)$, constant on each dyadic block $[b \cdot 2^r, (b+1)\cdot 2^r)$. Safe from division by zero since $2^r \ge 1$.
- **`pulse dt l r q m`** (`Lts.lean:49-50`): At every cell clock tick $m$ with $2^\ell \mid m$, books the full cell step volume $(2^\ell \cdot \Delta t) \cdot q(\lfloor m / 2^r \rfloor)$; otherwise $0$.
- **`booked top dt l r q`** (`Lts.lean:52-53`): Total volume booked over one macrostep $m \in \{0, \dots, 2^{L_{\text{top}}} - 1\}$ by a cell at level $\ell$ reading a face flux held at level $r$: $\sum_{m=0}^{2^{L_{\text{top}}}-1} \text{pulse}(\Delta t, \ell, r, q, m)$.
- **`integral top dt r q`** (`Lts.lean:56-57`): Independent base-resolution Riemann sum of the held face flux over the macrostep: $\sum_{m=0}^{2^{L_{\text{top}}}-1} \Delta t \cdot q(\lfloor m / 2^r \rfloor)$.
- **`stepChange g cell face dt q m c`** (`Lts.lean:63-66`): Net volume booked into cell $c$ at base tick $m$:
  $$\sum_{f \in F} \bigl(\mathbf{1}_{\text{right}(f)=c} - \mathbf{1}_{\text{left}(f)=c}\bigr)\, \text{pulse}\bigl(\Delta t, \text{cell}(c), \text{face}(f), q(f), m\bigr).$$
  Positive flux leaves `left f` and enters `right f`; for a self-loop (`left f = right f = c`), $(1 - 1) = 0$.
- **`macroChange g cell face top dt q c`** (`Lts.lean:68-70`): Cumulative volume change of cell $c$ over the macrostep: $\sum_{m=0}^{2^{L_{\text{top}}}-1} \text{stepChange}(\dots, m, c)$.
- **`BoundedLevels raw top`** (`Lts.lean:72`): Every cell's raw level satisfies $\text{raw}(c) \le L_{\text{top}}$.
- **`haloFace g raw f`** (`Lts.lean:74-75`): Pass-1 face level $r_f = \min(\text{raw}(\text{left}(f)), \text{raw}(\text{right}(f)))$.
- **`incident g c`** (`Lts.lean:77-78`): Finset of faces $f \in F$ with $\text{left}(f) = c$ or $\text{right}(f) = c$.
- **`haloCell g raw c`** (`Lts.lean:80-82`): Pass-2 cell level: if `incident g c` is nonempty, the minimum of `haloFace g raw f` over all $f \in \text{incident}(g, c)$ (equivalently, the 1-ring neighborhood minimum of `raw` around $c$); if $c$ is isolated, $\text{raw}(c)$.
- **`updates top l`** (`Lts.lean:85-86`): Number of base ticks $m \in \{0, \dots, 2^{L_{\text{top}}} - 1\}$ with $2^\ell \mid m$ (including $m = 0$).
- **`work top cell`** (`Lts.lean:88`): Total cell updates across the mesh over one macrostep: $\sum_{c \in C} \text{updates}(L_{\text{top}}, \text{cell}(c))$.

### 1.2 `Spec/Redistribution.lean`

- **`Cover S M`** (`Redistribution.lean:42-43`): Every cell $i \in C$ has strictly positive linear storage coefficient $S_i > 0$ and belongs to its own neighborhood ($M_{ii} = \text{true}$). Here $M_{ij} = \text{true}$ means cell $i$ belongs to the neighborhood centered at $j$. $M$ is **not** assumed symmetric.
- **`PairData S M s`** (`Redistribution.lean:45-46`): `Cover S M` together with symmetric real pair weights $s_{ik} = s_{ki}$ for all $i, k \in C$. (Note: $s_{ik}$ is not restricted to $[0, 1]$.)
- **`AtRest S M dV`** (`Redistribution.lean:48-49`): `Cover S M` together with zero volume increment $dV_i = 0$ for all $i \in C$.
- **`provisional S U dV i`** (`Redistribution.lean:51`): Un-redistributed updated state $\hat{u}_i = U_i + dV_i / S_i$.
- **`overlap M i`** (`Redistribution.lean:55`): Overlap multiplicity $N_i = |\{j \in C : M_{ij} = \text{true}\}| \in \mathbb{N}$ (number of neighborhoods containing cell $i$).
- **`P M i j`** (`Redistribution.lean:57-58`): Row-normalized assignment matrix $P_{ij} = N_i^{-1}$ if $M_{ij}$ else $0$.
- **`mergedStorage S M j`** (`Redistribution.lean:61-62`): Effective storage of neighborhood $j$, defined directly without referencing $P$: $\widehat{S}_j = \sum_{i : M_{ij}} S_i / N_i$.
- **`A S M i k`** (`Redistribution.lean:64-65`): Symmetric redistribution kernel $A_{ik} = \sum_j P_{ij} \widehat{S}_j^{-1} P_{kj} = (P \widehat{S}^{-1} P^T)_{ik}$ (units: inverse storage).
- **`applyA S M v i`** (`Redistribution.lean:67-68`): Matrix-vector action $(Av)_i = \sum_k A_{ik} v_k$.
- **`transposeP M v j`** (`Redistribution.lean:70-71`): $(P^T v)_j = \sum_i P_{ij} v_i$.
- **`mergedVolume S M uHat j`** (`Redistribution.lean:73-74`): Effective merged volume in neighborhood $j$: $\widehat{V}_j(\hat{u}) = \sum_i P_{ij} (S_i \hat{u}_i)$.
- **`MergedNonneg S M uHat`** (`Redistribution.lean:76-77`): `Cover S M` together with $\widehat{V}_j(\hat{u}) \ge 0$ for every neighborhood $j \in C$.
- **`srd S M uHat i`** (`Redistribution.lean:80-81`): Piecewise-constant State Redistribution (Berger–Giuliani form): $\text{SRD}(\hat{u})_i = \sum_j P_{ij} (\widehat{V}_j(\hat{u}) / \widehat{S}_j) = (A(S \odot \hat{u}))_i$.
- **`drd S M U dV i`** (`Redistribution.lean:83-84`): Delta Redistribution: $\text{DRD}(U, dV)_i = U_i + (A\, dV)_i$.
- **`exchange S M U i k`** (`Redistribution.lean:86-87`): Antisymmetric pairwise volume exchange $E_{ik} = S_i S_k A_{ik} (U_k - U_i)$.
- **`pairBlend S M U dV s i`** (`Redistribution.lean:89-91`): Pairwise-weighted blend of DRD and SRD: $\text{DRD}_i + S_i^{-1} \sum_k s_{ik} E_{ik}$.
- **`cellBlend S M U dV α i`** (`Redistribution.lean:93-94`): Cell-wise linear blend $(1 - \alpha_i)\,\text{DRD}_i + \alpha_i\,\text{SRD}(\text{provisional})_i$.
- **`massChange S U V`** (`Redistribution.lean:96`): Total discrete volume change $\sum_i S_i (V_i - U_i)$.
- **`pair x y`**, **`together`**, **`bed`**, **`shoreStage`** (`Redistribution.lean:99-105`): Two-cell (`Bool`) fixtures where `false` is cell 0 and `true` is cell 1: `together` is the all-`true` relation, `bed = (0, 3)`, and `shoreStage = (max 1 0, max 1 3) = (1, 3)` (wet low cell at stage 1, dry high cell at bed 3).

### 1.3 Proposed Theorems (`statements.md`)

- **T1 (`lts_substep_mass_telescoping`, `statements.md:18-27`):** Given an `Admissible` level assignment and $dt > 0$: (1) on every face $f$, both endpoints' macrostep `booked` volume transfers equal the base-resolution `integral` of the held face flux; (2) the global sum of `macroChange` over all cells vanishes; (3) if all held face fluxes vanish for $m < 2^{L_{\text{top}}}$, then every `stepChange` ($m < 2^{L_{\text{top}}}$) and every `macroChange` is $0$.
- **T2 (`lts_halo_admissibility_and_work_bound`, `statements.md:31-43`):** Given `BoundedLevels raw top`, setting `cell := haloCell g raw`: (1) `(cell, haloFace g raw, top)` is `Admissible`; (2) `cell c ≤ raw c` for all $c$; (3) `updates top (cell c) = 2^(top - cell c)` for all $c$; (4) `work top cell = ∑ c, 2^(top - cell c)`; (5) `∑ c, 2^(top - cell c) ≤ |C| · 2^top`; (6) if any cell has `cell c ≥ 1`, then `work top cell < |C| · 2^top`.
- **T3 (`drd_srd_mass_conservation_and_operator_psd`, `statements.md:47-61`):** Under `Cover S M`: (1) $N_i \ge 1$; (2) $\widehat{S}_j > 0$; (3) $P_{ij} \ge 0$; (4) $\sum_j P_{ij} = 1$; (5) $\sum_i S_i P_{ij} = \widehat{S}_j$; (6) $\sum_i S_i (A\, dV)_i = \sum_i dV_i$; (7) $\forall \hat{u}, \sum_i S_i\,\text{srd}(\hat{u})_i = \sum_i S_i \hat{u}_i$; (8) $A_{ik} = A_{ki}$; (9) $\forall v, v^T A v = \sum_j \widehat{S}_j^{-1} (P^T v)_j^2 \ge 0$. Note: `drd` and `massChange` are **not** explicitly referenced in `T3` (see **M3**).
- **T4 (`srd_equals_drd_plus_antisymmetric_exchange_and_blend`, `statements.md:65-82`):** Under `PairData S M s`, with $R = \text{srd}(\text{provisional})$ and $D = \text{drd}$: (1) $E_{ik} = -E_{ki}$; (2) $R_i = D_i + S_i^{-1} \sum_k E_{ik}$; (3) `massChange S U (pairBlend ... s) = ∑ dV`; (4) `pairBlend ... 0 = D`; (5) `pairBlend ... 1 = R`; (6) `pairBlend ... (const t) = (1-t) D + t R`; (7) concrete 2-cell counterexample (`a=(1,1), u=(1,3), d=(2,0), α=(1,0)`) showing a convex cell-wise blend `cellBlend` has `massChange = 3 ≠ 2 = ∑ d`.
- **T5 (`drd_lake_at_rest_vs_srd_disturbance`, `statements.md:86-99`):** Under `AtRest S M dV`: (1) `drd S M U dV i = U i` for arbitrary `U`; (2) if `U` is globally constant $\eta$, then `srd S M (provisional S U dV) i = η`; (3) concrete 2-cell shoreline (`a=(1,1), d=0, U=shoreStage=(1,3)`) where `bed false < shoreStage false < shoreStage true = bed true`, `srd` perturbs cell `false` to `2 ≠ 1`, while `drd` preserves `shoreStage` on both cells.
- **T6 (`srd_merged_volume_positivity_and_drd_nonpositivity_witness`, `statements.md:103-119`):** Under `MergedNonneg S M uHat`: (1) `0 ≤ srd S M uHat i` for all $i$; (2) concrete 2-cell counterexample (`a=(1/4, 1), u=(1, 3), d=(0, -2), e=(-2, 0)`): `u ≥ 0`, `provisional a u d = (1, 1) ≥ 0` and `MergedNonneg` hold yet `drd a together u d false = -3/5 < 0`; meanwhile for `e = (-2, 0)`, `provisional a u e false = -7 < 0` yet `MergedNonneg` holds and `srd a together (provisional a u e) i = 1` for both cells.

---

## 2. Mathematical Truth & Adversarial Counterexample Hunt

Every theorem `T1`–`T6` was tested against all boundary cases and independently hand-computed:

| Theorem | Truth | Key Edge Cases Verified | Arithmetic Spot-Checks |
|---|---|---|---|
| **T1** | **TRUE** | `C = Empty`, `F = Empty`, isolated cells (`0 - 0 = 0`), self-loops (`1 - 1 = 0`), parallel faces, `top = 0`, `cell = face = top`, time-varying signed fluxes. Since $2^\ell \mid 2^r \mid 2^{L_{\text{top}}}$, each face block of length $2^r$ contains $2^{r-\ell}$ pulses of size $2^\ell \Delta t\, q(b)$, matching $2^r \Delta t\, q(b)$. | Substep non-conservation at intermediate ticks (e.g. $m=0$ gives $-3/2 + 3 = +3/2 \neq 0$) cancels by synchronization ($m=1$ gives $-3/2 + 0$). |
| **T2** | **TRUE** | `C = Empty`, `F = Empty`, `top = 0`, isolated cells, self-loops, parallel faces. `cell c ≤ raw c ≤ top` prevents `ℕ` truncated-subtraction hazards in `top - cell c`. Strict inequality `<` holds because `∃ c, 1 ≤ cell c` forces `1 ≤ top`, hence `top - cell c < top` and `2^(top - cell c) < 2^top`. | Notice `haloCell` can legitimately leave large level jumps across a face (e.g. `raw = [0, 5, 5]` on a 3-cell chain gives `haloCell = [0, 0, 5]` and `haloFace = [0, 5]`), which remains `Admissible`. |
| **T3** | **TRUE** | `C = Empty`, asymmetric `M`, unequal `S`. `M i i = true` forces `overlap M i ≥ 1` and `mergedStorage S M j ≥ S j / overlap M j > 0`, eliminating all `0/0` and `0⁻¹` Lean `ℝ` totality hazards. `A` is genuinely PSD and not PD (for `together` on `Bool`, `v = (1, -1)` gives `v^T A v = 0`). | On `cover_witness` (`S=(1,3)`, `M i j = !i \|\| j`): `overlap=(2,1)`, `mergedStorage=(1/2, 7/2)`, `A false true = (1/2)(2/7)(1) = 1/7`. Exact. |
| **T4** | **TRUE** | `C = Empty`, asymmetric `M`, unequal `S`, arbitrary symmetric `s : C → C → ℝ`, diagonal `exchange i i = 0`. Using $\sum_k A_{ik} S_k = \sum_j P_{ij} \widehat{S}_j^{-1} \widehat{S}_j = 1$, $R_i - D_i = \sum_k A_{ik} S_k (U_k - U_i) = S_i^{-1} \sum_k E_{ik}$. Sign is exact. | Concrete `cellBlend`: `A = 1/2`, `drd = (2, 4)`, `provisional = (3, 3)`, `srd = (3, 3)`, `cellBlend = (3, 4)`, `massChange = 1(3-1) + 1(4-3) = 3 ≠ 2 = ∑ d`. Exact. |
| **T5** | **TRUE** | `C = Empty`, asymmetric `M`, unequal `S`, constant and non-constant `U`. Physical caveat in `Redistribution.lean:29-32` honestly flags that `a = (1, 1)` prescribes positive dry-cell weights rather than a zero dry-storage derivative. | Concrete `shoreStage`: `bed = (0, 3)`, `shoreStage = (1, 3)`, `mergedVolume = (2, 2)`, `mergedStorage = (1, 1)`, `srd = (2, 2)`, `2 ≠ 1`, `drd = (1, 3)`. Exact. |
| **T6** | **TRUE** | `C = Empty`, asymmetric `M`, unequal `S`, `mergedVolume = 0`, negative provisional sliver with positive merged volume. | `a=(1/4, 1)` gives `mergedStorage = 5/8`, `A = 4/5`. For `d=(0,-2)`: `provisional=(1,1) ≥ 0`, `mergedVolume=5/8 ≥ 0`, `drd false = 1 + (4/5)(-2) = -3/5 < 0`. For `e=(-2,0)`: `provisional=(-7,3)`, `mergedVolume=(1/2)(-7/4+3)=5/8 ≥ 0`, `srd=(1,1)`. Exact. |

**Result:** **Zero Blockers.** No false statement, no counterexample, no sign swap, no `0/0` or `ℕ`-subtraction failure, and no tautology was found.

---

## 3. Detailed Findings

### Blockers
None.

### Majors

- **M1 — `pairData_witness` on `C = Bool` is degenerate for non-constant pairwise blending (`Witness/Conservation.lean:46-55`)**
  - `pairData_witness` instantiates `C = Bool` and `s i k := if i = k then 0 else 1 / 3`, asserting `s true true ≠ s false true` to witness a non-constant symmetric pair matrix.
  - Because `exchange S M U i i = S i * S i * A S M i i * (U i - U i) = 0`, the diagonal entries `s i i` are completely inert in `pairBlend`. On a 2-cell type `Bool`, there is only **one** unordered off-diagonal pair `{false, true}`, so `pairBlend S M U dV s` is mathematically indistinguishable from the constant global scalar blend `t = 1 / 3` (`(1 - 1/3) * D + (1/3) * R`).
  - **Recommendation:** Upgrade `pairData_witness` to `Fin 3` (at least 3 cells) with at least two distinct off-diagonal pairs carrying unequal symmetric weights (e.g., `s 0 1 = 0`, `s 1 2 = 1 / 3`, or `s 0 1 = 1 / 3`, `s 1 2 = 2 / 3`) and nonzero `exchange` on both pairs, genuinely distinguishing `pairBlend` from constant-scalar blending.

- **M2 — `boundedLevels_witness` uses only 1 face, collapsing `haloCell = haloFace` on all incident cells (`Witness/Conservation.lean:27-33`)**
  - `boundedLevels_witness` uses `F = Unit` with a single edge `(0, 1)` and isolated cell `2`, giving `haloFace () = 1` and `haloCell 0 = haloCell 1 = 1`.
  - Thus it never exercises the defining multi-level feature of the 2-pass halo: a face whose endpoints have **strictly different** final `haloCell` levels, with `haloCell (left f) < haloFace f = haloCell (right f)` (e.g., a 3-cell chain `0 -- 1 -- 2` with `raw = [0, 1, 2]` and `F = Bool`, yielding `haloFace = [0, 1]` and `haloCell = [0, 0, 1]`, plus an optional 4th isolated cell `Fin 4` to retain the isolated-cell check).
  - **Recommendation:** Add a second face (a 2-edge chain, e.g. on `Fin 4` with `F = Bool`) so `boundedLevels_witness` witnesses `haloCell (g.left f) < haloFace g raw f`, `haloCell (g.left f) < haloCell (g.right f)`, an isolated cell, and `1 ≤ haloCell c` simultaneously.

- **M3 — `T3` omits `drd` and `massChange` despite its name `drd_srd_mass_conservation_and_operator_psd` (`statements.md:47-61`)**
  - `T3` proves `(∑ i, S i * applyA S M dV i) = (∑ i, dV i)` and `(∀ uHat, (∑ i, S i * srd S M uHat i) = ∑ i, S i * uHat i)`, but neither `drd` nor `massChange` appears anywhere in its statement.
  - While `∀ U, massChange S U (drd S M U dV) = ∑ i, dV i` is an immediate algebraic consequence, a theorem whose name claims DRD and SRD mass conservation should directly state conservation in terms of `drd` (and `massChange`), so the statement surface matches its name without requiring readers to unfold `drd`.
  - **Recommendation:** Add `(∀ U, massChange S U (drd S M U dV) = ∑ i, dV i)` (and optionally `(∀ U, massChange S U (srd S M (provisional S U dV)) = ∑ i, dV i)`) to `T3`.

- **M4 — `Admissible` leaves isolated cell levels unbounded by `top` (`Spec/Lts.lean:42-43`)**
  - `Admissible g cell face top := ∀ f, cell (g.left f) ≤ face f ∧ cell (g.right f) ≤ face f ∧ face f ≤ top`.
  - For any cell `c` with `incident g c = ∅` (or on a mesh with `F = Empty`), `cell c` can be arbitrarily larger than `top`, meaning `Admissible` does **not** imply `BoundedLevels cell top` (`∀ c, cell c ≤ top`). Although this does not invalidate `T1` (isolated cells have zero flux) or `T2` (which assumes `BoundedLevels raw top`), it is a specification-hygiene trap if any downstream lemma applies `updates` or `work` directly to an `Admissible` schedule.
  - **Recommendation:** Strengthen `Admissible` to include `BoundedLevels cell top` (i.e., `(∀ c, cell c ≤ top) ∧ ∀ f, cell (g.left f) ≤ face f ∧ cell (g.right f) ≤ face f ∧ face f ≤ top`). Both `T1`, `T2`, and `admissible_witness` remain valid without modification.

### Minors

- **m1 — Unused `hdt : 0 < dt` hypothesis and implicit per-cell exactness in `T1` (`statements.md:18-27`)**
  - All three conjuncts of `T1` are linear in `dt` and hold for all `dt : ℝ`; `hdt : 0 < dt` is mathematically unused (harmless as a physical-regime precondition, but worth either dropping for generality or noting).
  - Additionally, while Clause 1 (`booked = integral` per face) implies per-cell macrostep consistency `macroChange g cell face top dt q c = ∑ f, ((if g.right f = c then 1 else 0) - (if g.left f = c then 1 else 0)) * integral top dt (face f) (q f)`, exporting that identity explicitly would make the per-cell guarantee even clearer.

- **m2 — Ground `Bool` counterexamples bundled inside universal `{C : Type}` theorems (`statements.md:65-119`, `T4`–`T6`)**
  - In `T4`, `T5`, and `T6`, the final concrete `Bool` counterexample conjunct does not depend on the universally quantified parameters `(C, S, M, ...)`. Because `Witness/Conservation.lean` proves the hypotheses are non-vacuous, this is logically sound, but downstream callers wanting only the concrete counterexample must supply dummy instances of `Cover`/`PairData`/`AtRest`/`MergedNonneg`. Splitting or documenting this bundling choice improves ergonomics.

- **m3 — Dry-cell stage-below-bed pathology omitted in `T5` (`statements.md:92-99`)**
  - Clause 3 of `T5` checks `srd a together (provisional a shoreStage d) false = 2 ≠ shoreStage false`, omitting the companion fact `srd a together (provisional a shoreStage d) true = 2 ∧ srd a together (provisional a shoreStage d) true < bed true` (SRD pulls the dry cell's stage strictly below its bed elevation). Adding it sharpens the physical contrast with `drd`.

- **m4 — Non-standard Mathlib import path (`Spec/Lts.lean:3`, `Spec/Redistribution.lean:3`)**
  - Both files begin with `public import Mathlib.Basic.Real.Basic`, whereas standard upstream Mathlib 4 places reals in `Mathlib.Data.Real.Basic` (consistent with `Mathlib.Data.Finset.Max` and `Mathlib.Data.Fintype.BigOperators` in the same import blocks). Verify this matches your pinned Mathlib version/shim (ignore if your project's toolchain intentionally provides `Mathlib.Basic.Real.Basic`).

- **m5 — Minor witness polish (`Witness/Conservation.lean:42-43`, `58-72`)**
  - In `cover_witness` (`Witness/Conservation.lean:42-43`), `Finset.filter_insert, Finset.filter_singleton` in `norm_num [...]` appear unnecessary since `overlap` uses `∑ j, if M i j then 1 else 0` rather than `Finset.filter`.
  - `atRest_witness` and `mergedNonneg_witness` both use symmetric `together` on `Bool` (so all neighborhoods coincide); exercising asymmetric `M` (as `cover_witness` does) or distinct neighborhood volumes would make the witness suite even stronger.

- **m6 — Document unconstrained range of `s` in `PairData` (`Spec/Redistribution.lean:45-46`)**
  - `PairData` requires only `s i k = s k i` without `0 ≤ s i k ≤ 1`. That is strictly more general for conservation in `T4`; adding a brief docstring note clarifying that conservation needs only symmetry (not `[0, 1]` bounds) prevents misreading.

---

## 4. Trust-Boundary & Confidentiality Hygiene Check

- **Definitions:** Clean, total, dimensionally consistent, and free of hidden axioms or silent division-by-zero traps.
- **Abstraction & Placeholder Ledgers:** Both `Spec/Lts.lean` and `Spec/Redistribution.lean` clearly delineate abstract inputs, skipped branches, and startup overrides; `Redistribution.lean:29-32` explicitly and honestly disclaims nonlinear dry-storage derivatives in the `shoreStage` example.
- **Confidentiality / Leak Scan:** Inspected all comments, identifiers, and docstrings across all four files. **Zero** private/internal project names, client mesh names, personal identifiers, or solver-specific leaks detected.
