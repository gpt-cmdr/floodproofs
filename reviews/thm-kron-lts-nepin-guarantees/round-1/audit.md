# Independent Blind Back-Translation & Adversarial Mathematical Audit (Round 1) — Draft PR G (`domains/kron_lts_nepin_guarantees`)

**Scope note.** Gemini 4 Neon reviewed the statements and witnesses before proof construction. The six specification files listed below form the trusted model definitions. Local file prefixes have been removed. The verdict applies to statement review only.

- **Auditor Role:** Independent adversarial formal-methods & numerical-analysis referee (zero prior context)
- **Scope Audited (Read-Only, 9 files):**
  1. `statements.md`
  2. `FloodLeanKronLtsNepinGuarantees/Spec/Diffusion.lean`
  3. `FloodLeanKronLtsNepinGuarantees/Spec/Face.lean`
  4. `FloodLeanKronLtsNepinGuarantees/Spec/Fork.lean`
  5. `FloodLeanKronLtsNepinGuarantees/Spec/Kron.lean`
  6. `FloodLeanKronLtsNepinGuarantees/Spec/Transfers.lean`
  7. `FloodLeanKronLtsNepinGuarantees/Spec/Waves.lean`
  8. `FloodLeanKronLtsNepinGuarantees/Witness/Graphs.lean`
  9. `FloodLeanKronLtsNepinGuarantees/Witness/Models.lean`

---

## Executive Verdict

**Verdict: `REVISE`**

- **Blockers:** **0** — Every theorem (`T1`–`T6`) and every witness (`kron_witness`, `lts_witness`, `wave_witness`, `face_witness`, `fork_witness`, `diffusion_witness`) is **mathematically true**, **non-vacuous**, and **free of Lean `ℝ` totality (`0/0`, `0⁻¹`) and `ℕ` truncated-subtraction traps**. All sign conventions, Schur-complement identities, symplectic shadow-energy cancellations, dyadic pulse sums, and exact arithmetic examples check out cleanly.
- **Majors:** **3** (`M1`–`M3`) — Specification-strength, hypothesis-vs-conclusion, and abstraction-ledger defects in `T1`, `T2`, and `T4` that should be resolved before locking L1 signatures for proof engineering.
- **Minors:** **7** (`m1`–`m7`) — Witness richness, minor redundancies, tightening opportunities, and one naming-boundary confirmation.

---

## Summary of Findings

### Blockers
- **None.**

### Majors
- **M1 (`Spec/Kron.lean:63-67`, `statements.md:19-31`) — Unused degree-$\le 2$ pivot restriction in `Network.Legal`:**
  `Legal` restricts every eliminated pivot $p$ to have at most two distinct nonzero neighbors in the current graph (`∃ u v : ℕ, ∀ j ∈ a.nodes.erase p, j = u ∨ j = v ∨ a.w p j = 0`). None of `T1`'s conclusions use this degree bound, and `T1` states no sparsity or edge-count non-growth guarantee. Every conclusion of `T1` holds for arbitrary SDDM Schur-complement pivot sequences (`p ∈ a.nodes` at each step). Either remove the degree-$\le 2$ clause from `Legal` to obtain a strictly stronger general Schur-complement theorem, or add the missing sparsity/edge-count theorem that justifies restricting to degree-$\le 2$ pivots.
- **M2 (`Spec/Transfers.lean:71-86`, `statements.md:35-43`) — Donor-limiter semantics postulated rather than derived, dead `alpha ∈ [0,1]` hypothesis, and overly conservative sub-tick budgeting:**
  `T2` (`lts_donor_limiter_positivity_and_conservation`) never defines a donor-limiter construction or proves that an admissible limiter $\alpha \in [0,1]$ exists. Instead, `Limited` postulates `Affordable` (`g.demand c m ≤ g.volume c m`) directly, and the hypothesis `∀ f k, 0 ≤ g.alpha f k ∧ g.alpha f k ≤ 1` (`Spec/Transfers.lean:82`) is mathematically unused because `q` is unconstrained and `alpha` appears only in the product `alpha * q`. Furthermore, `demand` charges the *full face interval* `2^(face f)` on *every* active tick of a faster cell (even the last tick of a face block), forcing `staggered` (`Witness/Graphs.lean:58`) to require `initial false = 3` when total macro-step outflow is only `2`. Either define/derive a limiter (or tighten the budget to remaining-block or cell-step demand) or reframe `T2` honestly without dead hypotheses.
- **M3 (`Spec/Face.lean:11,23-36`, `statements.md:70-92`) — `T4` majorant contraction is hardcoded to a single concrete 1D function, and its Abstraction Ledger mislabels concrete definitions as `abstract-input`:**
  Unlike `T1`–`T3`, `T5`, and `T6`, Part 2 of `T4` quantifies only over the damping scalar `M ≥ 3` for one hardcoded function `area x = min 1 (3/2 * (x - 1))`, `residual x = (1 + area x) * x - 2` on `[1, 2]` with fixed root `4/3`. Meanwhile, `Spec/Face.lean:11` labels `area, residual` as `abstract-input` in the Abstraction & Placeholder Ledger even though they are fixed concrete formulas. Generalize Part 2 of `T4` to an abstract nondecreasing $L$-Lipschitz conductance $A : \mathbb{R} \to \mathbb{R}$ on a band $[a,b]$ with storage $s > 0$ and load $q$ (retaining the concrete map for the Part 1 Picard 2-cycle witness), or at minimum correct the ledger classification and scope claims.

### Minors
- **m1 (`statements.md:29-31`) — Redundant final conjunct and unstated eliminated-row contraction in `T1`:** The last conjunct (`b.Solves x → 0 ≤ ε → b.Close y x ε → a.Solves (a.recover ps x) ∧ a.Close (a.recover ps y) (a.recover ps x) ε`) is an immediate specialization of the two preceding conjuncts. Conversely, `T1` proves `c_p / d_p < 1` in `SafePivots` but does not expose strict contraction on eliminated nodes.
- **m2 (`Witness/Graphs.lean:13-44`) — Uniform parameters and zero-flux vectors in `kron_witness`:** `pathFour` uses uniform `s = 1`, `w = 1` on chain edges, `b = 1`, and constant vectors `x ≡ 1`, `y ≡ 3/2`, so every `flux` term vanishes identically. Asymmetric `s`, `w`, `b` and non-constant `x`, `y` would exercise nonzero fluxes and asymmetric fill/recovery.
- **m3 (`Witness/Graphs.lean:47-70`, `Spec/Transfers.lean:81`) — Single-block constant-rate `lts_witness`:** `staggered` has `face () = top = 1`, so only block `k = 0` occurs (`m / period (g.face f)` never varies), and `q`, `alpha` are constant. A witness with `top = 2`, `face = 1` (two face blocks with rate change / flow reversal) or multiple faces would better exercise block indexing and multi-face sums. Also, `∀ f, g.left f ≠ g.right f` (`Spec/Transfers.lean:81`) is good modeling hygiene though not strictly needed for the proof.
- **m4 (`statements.md:54-66`, `Witness/Models.lean:15-21`) — `T3` minor strengthenings & witness symmetry:** Adding the companion upper bound `a.energy z ≤ (1 + r) * a.physical z` in Part 1 yields the direct bound `a.physical (a.orbit z n) ≤ ((1 + r)/(1 - r)) * a.physical z`; adding `¬ ∃ r, a.CFL r` in Part 3 ties the blow-up witness directly to the `CFL` predicate. `wave_witness` (`Witness/Models.lean:15-21`) uses a 1-edge uniform-storage graph (`edge (1/2)`) rather than multi-edge / asymmetric-storage incidence.
- **m5 (`Spec/Fork.lean:24-35`, `statements.md:96-108`) — Thin universal structure in `T5`:** Part 1 never inspects the `S × H` product split (it is a standard `Nat.rec` prefix/semigroup lemma on any monolithic state type `Z`). Part 2 uses identical forcing on both branches (strengthening necessity, though distinct from `fork_witness`'s diverging post-fork forcing).
- **m6 (`Spec/Diffusion.lean:38-57`, `statements.md:112-124`) — Frozen-flux collapse, unused `0 ≤ r`, omitted implicit conservation, and 2-cell scope in `T6`:** Because `book` holds the initial difference `l - r` constant rather than refreshing `prev.2`, `frozen l r` collapses algebraically to a single explicit Euler step of size `duration = k * dt`; `dt * w ≤ sR` and `0 ≤ r` are unused in proving `y.1 < r < y.2` (though `dt * w ≤ sR` and `2 ≤ k` frame the multirate paradox). Implicit conservation `sL * z.1 + sR * z.2 = sL * l + sR * r` is omitted from `T6`'s conjuncts (trivial from `implicitPair`), and implicit M-matrix monotonicity is limited to 2 cells rather than a general network.
- **m7 (`statements.md:6`, all `Spec/*.lean`, `Witness/*.lean`) — Clean-room confirmation of package acronym `nepin`:** No private project names, client watershed names, or unapproved personal names appear in comments or code. Confirm only that `nepin` in the package/namespace identifier `FloodLeanKronLtsNepinGuarantees` is an approved public-facing PR G identifier.

---

## 1. Blind Back-Translation (Formal → English Math)

### 1.1 `Spec/Kron.lean` & `T1` (`statements.md:19-31`)

**Definitions (`Spec/Kron.lean`):**
- `Network` (`L28-32`): A finite active node set $V \subset \mathbb{N}$ (`nodes : Finset ℕ`), node storage function $s : \mathbb{N} \to \mathbb{R}$, edge conductance/weight function $w : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$, and right-hand-side load $b : \mathbb{N} \to \mathbb{R}$.
- `SDDM a` (`L36-38`): For all $i \in V$, $s_i > 0$ and $w_{ii} = 0$; for all $i, j \in V$, $w_{ij} \ge 0$ and $w_{ij} = w_{ji}$. This defines the symmetric strictly diagonally dominant M-matrix $A = \operatorname{diag}(s) + L(w)$ on $V$.
- `flux a x i` (`L40-41`): $(L x)_i := \sum_{j \in V} w_{ij}(x_i - x_j)$.
- `Solves a x` (`L43-44`): $\forall i \in V,\; s_i x_i + \sum_{j \in V} w_{ij}(x_i - x_j) = b_i$, i.e., $(Ax)_i = b_i$ on $V$.
- `balance a x` (`L46-47`): $\sum_{i \in V} (s_i x_i - b_i)$ (total storage minus total load).
- `total a` (`L49`): $\sum_{i \in V} s_i$.
- `coupling a p` (`L51`): $c_p := \sum_{j \in V \setminus \{p\}} w_{pj}$.
- `diag a p` (`L52`): $d_p := s_p + c_p = A_{pp}$.
- `eliminate a p` (`L54-58`): One step of Gaussian/Kron elimination of pivot $p$:
  - $V' := V \setminus \{p\}$;
  - $s'_i := s_i + \frac{w_{ip} s_p}{d_p}$;
  - $w'_{ij} := 0$ if $i = j$, else $w_{ij} + \frac{w_{ip} w_{pj}}{d_p}$;
  - $b'_i := b_i + \frac{w_{ip} b_p}{d_p}$.
- `liftRow a p x i` (`L60-61`): Back-substitution of row $p$: replaces $x_p$ with $\hat{x}_p := \frac{b_p + \sum_{j \in V \setminus \{p\}} w_{pj} x_j}{d_p}$ and leaves $x_i$ unchanged for $i \ne p$.
- `Legal a ps` (`L64-68`): Recursively along `ps = p :: ps'`: $p \in V$, at most two distinct nodes $j \in V \setminus \{p\}$ have $w_{pj} \ne 0$, and `Legal (eliminate a p) ps'`.
- `reduceNet a ps` (`L70-72`): Iterated `eliminate` along `ps` from left to right.
- `recover a ps x` (`L74-76`): Iterated `liftRow` in reverse order of `ps` (back-substitution from the reduced core vector `x` to the full graph).
- `loss a ps` (`L78-80`): Cumulative sum $\sum_{k} \frac{(s^{(k)}_{p_k})^2}{d^{(k)}_{p_k}}$ across the elimination steps.
- `SafePivots a ps` (`L82-85`): At each elimination step $k$, $d^{(k)}_{p_k} > 0$ and $0 \le c^{(k)}_{p_k} / d^{(k)}_{p_k} < 1$.
- `KronData a ps` (`L87-88`): `a.SDDM ∧ ps ≠ [] ∧ a.Legal ps`.
- `Close a x y ε` (`L90-91`): $\forall i \in V,\; |x_i - y_i| \le \varepsilon$ (i.e., $\|x - y\|_{\infty, V} \le \varepsilon$).

**Theorem `T1` (`iterated_kron_mmatrix_closure_and_linf_cert`, `statements.md:19-31`):**
For any network $a$ and nonempty legal pivot list `ps` on an SDDM network $a$, letting $b = \operatorname{reduceNet}(a, ps)$:
1. $b$ is SDDM (`b.SDDM`);
2. Every pivot satisfies $d_p > 0$ and $0 \le c_p / d_p < 1$ (`SafePivots`);
3. Total storage satisfies $\sum_{i \in V_b} s^{(b)}_i + \operatorname{loss}(a, ps) = \sum_{i \in V_a} s^{(a)}_i$ with $\operatorname{loss}(a, ps) > 0$;
4. For every vector $x$, total flux sums to $0$ on both $a$ and $b$;
5. For every core vector $x$, recovery leaves $x$ unchanged on $V_b$, preserves global storage-load balance (`a.balance (recover x) = b.balance x`), and satisfies `a.Solves (recover x) ↔ b.Solves x`;
6. For any $x, y$ and $\varepsilon \ge 0$, $\|x - y\|_{\infty, V_b} \le \varepsilon \implies \|\operatorname{recover}(x) - \operatorname{recover}(y)\|_{\infty, V_a} \le \varepsilon$;
7. Specializing (5)–(6): if $x$ solves $b$, $\varepsilon \ge 0$, and $\|y - x\|_{\infty, V_b} \le \varepsilon$, then $\operatorname{recover}(x)$ solves $a$ and $\|\operatorname{recover}(y) - \operatorname{recover}(x)\|_{\infty, V_a} \le \varepsilon$.

**Alignment check:** Matches its docstring and title faithfully, except for **M1** (the degree-$\le 2$ clause in `Legal` is unused by any conclusion) and **m1** (conjunct 7 is a direct specialization of 5–6).

---

### 1.2 `Spec/Transfers.lean` & `T2` (`statements.md:35-43`)

**Definitions (`Spec/Transfers.lean`):**
- `Schedule C F` (`L28-37`): Finite cell type `C` and oriented face type `F` with endpoints `left, right : F → C`, dyadic clock levels `cell : C → ℕ`, `face : F → ℕ`, macro level `top : ℕ`, base tick `dt : ℝ`, per-face-block flux `q : F → ℕ → ℝ`, shared limiter `alpha : F → ℕ → ℝ`, and initial cell volumes `initial : C → ℝ`.
- `period l` (`L39`): $2^l$.
- `Clocks g` (`L45-47`): $\forall c,\; \operatorname{cell}(c) \le \operatorname{top}$, and $\forall f,\; \operatorname{cell}(\operatorname{left}(f)) \le \operatorname{face}(f) \le \operatorname{top}$ and $\operatorname{cell}(\operatorname{right}(f)) \le \operatorname{face}(f) \le \operatorname{top}$.
- `rate g f m` (`L49-51`): $\alpha(f, k) \cdot q(f, k)$ where $k = \lfloor m / 2^{\operatorname{face}(f)} \rfloor$ (piecewise constant on each face block of length $2^{\operatorname{face}(f)}$).
- `active g c m` (`L53`): $2^{\operatorname{cell}(c)} \mid m$.
- `pulse g c f m` (`L55-56`): If $2^{\operatorname{cell}(c)} \mid m$, equals $2^{\operatorname{cell}(c)} \cdot \Delta t \cdot \operatorname{rate}(f, m)$; else $0$.
- `sign g c f` (`L60-61`): $\mathbf{1}_{\operatorname{right}(f)=c} - \mathbf{1}_{\operatorname{left}(f)=c}$ ($+1$ at right endpoint, $-1$ at left endpoint, $0$ otherwise when $\operatorname{left}(f) \ne \operatorname{right}(f)$).
- `delta g c m` (`L65`): $\sum_{f} \operatorname{sign}(c, f) \cdot \operatorname{pulse}(c, f, m)$.
- `volume g c m` (`L67-69`): $V_c(0) = \operatorname{initial}(c)$, $V_c(m+1) = V_c(m) + \operatorname{delta}(c, m)$.
- `demand g c m` (`L73-74`): $\sum_{f} 2^{\operatorname{face}(f)} \cdot \Delta t \cdot \max(0, -\operatorname{sign}(c, f)\operatorname{rate}(f, m))$ (total outgoing demand over the *full face interval* at tick $m$).
- `Affordable g` (`L76-77`): At every tick $m < 2^{\operatorname{top}}$ where cell $c$ is active, $\operatorname{demand}(c, m) \le V_c(m)$.
- `Limited g` (`L79-81`): $\Delta t > 0$, $\forall c,\; \operatorname{initial}(c) \ge 0$, $\forall f,\; \operatorname{left}(f) \ne \operatorname{right}(f)$, $\forall f, k,\; 0 \le \alpha(f, k) \le 1$, and `Affordable g`.
- `LtsData g` (`L83`): `Clocks g ∧ Limited g`.
- `macroChange g c` (`L85`): $V_c(2^{\operatorname{top}}) - \operatorname{initial}(c)$.
- `Schedule.mismatch` (`L88-97`): Concrete 2-cell (`Bool`), 1-face (`Unit`) schedule with `cell false = 0`, `cell true = 1`, `face () = 0`, `top = 1`, `dt = 1`, `q () 0 = 1`, `q () 1 = 3`, `alpha ≡ 1`, `initial false = 4`, `initial true = 0`.

**Theorem `T2` (`lts_donor_limiter_positivity_and_conservation`, `statements.md:35-43`):**
1. *(Universal)* For any finite `Schedule C F` satisfying `LtsData`:
   - Positivity: $V_c(m) \ge 0$ for every cell $c$ and tick $m \le 2^{\operatorname{top}}$;
   - Per-face macro-step pulse balance: $\sum_{m < 2^{\operatorname{top}}} \operatorname{pulse}(\operatorname{left}(f), f, m) = \sum_{m < 2^{\operatorname{top}}} \operatorname{pulse}(\operatorname{right}(f), f, m)$ for every face $f$;
   - Global macro-step conservation: $\sum_c \operatorname{macroChange}(c) = 0$.
2. *(Counterexample)* For `Schedule.mismatch`, `Limited` holds, all levels are $\le \operatorname{top}$, `cell(left) ≤ face`, ONLY `face < cell(right)` breaks `Clocks`, and conservation fails: `macroChange false = -4`, `macroChange true = 2`, total macro change $= -2 \ne 0$.

**Alignment check:** Positivity, conservation, and counterexample are exact, but see **M2** regarding the postulated `Affordable` condition, unused `alpha ∈ [0,1]`, and absence of an actual donor-limiter formula/existence claim.

---

### 1.3 `Spec/Waves.lean` & `T3` (`statements.md:47-66`)

**Definitions (`Spec/Waves.lean`):**
- `Wave C F` (`L28-33`): Oriented graph `left, right : F → C`, cell storages `s : C → ℝ`, edge weights `g : F → ℝ`, time step `dt : ℝ`.
- `State C F` (`L35`): Pair $(\eta, q) \in (C \to \mathbb{R}) \times (F \to \mathbb{R})$.
- `scaleState a z` (`L37-38`): $(a \eta, a q)$.
- `WaveData a` (`L44-45`): $\Delta t > 0$, $\forall i,\; s_i > 0$, and $\forall f,\; g_f > 0 \wedge \operatorname{left}(f) \ne \operatorname{right}(f)$.
- `grad a x f` (`L47`): $(D \eta)_f := \eta_{\operatorname{left}(f)} - \eta_{\operatorname{right}(f)}$.
- `adj a q i` (`L51-52`): $(D^\top q)_i := \sum_f (\mathbf{1}_{\operatorname{left}(f)=i} q_f - \mathbf{1}_{\operatorname{right}(f)=i} q_f)$.
- `stage a z i` (`L54`): $\eta'_i := \eta_i - \frac{\Delta t}{s_i} (D^\top q)_i$.
- `next a z` (`L57-58`): $(\eta', q')$ where $q'_f := q_f + \Delta t \, g_f \, (D \eta')_f$.
- `orbit a z n` (`L60-62`): $n$-fold iterate of `next` starting from $z$.
- `charge a i` (`L64-65`): Weighted degree $\sum_f (\mathbf{1}_{\operatorname{left}(f)=i} g_f + \mathbf{1}_{\operatorname{right}(f)=i} g_f)$.
- `CFL a r` (`L68-69`): $0 < r \le 1$ and $\forall i,\; 2 \Delta t^2 \operatorname{charge}(i) \le 4 r^2 s_i$.
- `physical a z` (`L73-74`): $P(\eta, q) := \frac{1}{2}\left(\sum_i s_i \eta_i^2 + \sum_f \frac{q_f^2}{g_f}\right)$.
- `energy a z` (`L76-77`): Modified/symplectic shadow energy $E(\eta, q) := P(\eta, q) - \frac{\Delta t}{2} \sum_f q_f (D \eta)_f$.
- `Wave.edge w` (`L79-80`): 2-cell (`Bool`), 1-edge (`Unit`) wave model with $s \equiv 1$, $g \equiv w$, $\Delta t = 1$.
- `Wave.expanding` (`L82`): State $\eta(\text{false}) = 1,\; \eta(\text{true}) = -1,\; q() = 3$.

**Theorem `T3` (`staggered_forward_backward_wave_cfl_stability`, `statements.md:47-66`):**
1. *(Universal)* Under `WaveData`, for every state $z$:
   - Exact one-step and all-step invariance: $E(\operatorname{next} z) = E(z)$ and $\forall n,\; E(\operatorname{orbit} z \, n) = E(z)$;
   - For any $r$ satisfying `CFL r`: $E(z) \ge 0$, $(1 - r) P(z) \le E(z)$, and if $r < 1$, $\forall n,\; P(\operatorname{orbit} z \, n) \le E(z) / (1 - r)$.
2. *(Threshold null-state witness)* For `Wave.edge 2` and $z = ((1, -1), 2)$: `WaveData`, `CFL 1`, $P(z) > 0$, and $E(z) = 0$.
3. *(Above-CFL blow-up witness)* For `Wave.edge (9/4)` and $z = \text{expanding}$: `WaveData`, $\Delta t^2 (2 g()) > 4$, $\eta(\text{false}) \ne 0$, $\operatorname{next}(z) = (-2) z$, $|-2| > 1$, $\operatorname{orbit}(z, n) = (-2)^n z$, and $|(\operatorname{orbit}(z, n))_1(\text{false})|$ diverges above every real bound $B$.

**Alignment check:** Completely faithful, exact, and mathematically sharp.

---

### 1.4 `Spec/Face.lean` & `T4` (`statements.md:70-92`)

**Definitions (`Spec/Face.lean`):**
- `InBand x` (`L23`): $x \in [1, 2]$.
- `area x` (`L25`): $A(x) := \min\!\left(1,\; \frac{3}{2}(x - 1)\right)$ (piecewise linear, slope $3/2$ on $[1, 5/3]$, capped at $1$ on $[5/3, 2]$).
- `residual x` (`L27`): $R(x) := (1 + A(x)) x - 2$.
- `picard x` (`L29`): $P(x) := \frac{2}{1 + A(x)}$.
- `FaceData M` (`L32`): $M \ge 3$.
- `damp M x` (`L34`): $f_M(x) := x - \frac{R(x)}{2 + M}$.
- `rho M` (`L36`): $\rho_M := 1 - \frac{1}{2 + M}$.
- `iterate f x n` (`L38-40`): $f^{(n)}(x)$.
- `Converges u x` (`L42-43`): $\forall \varepsilon > 0,\; \exists N,\; \forall n \ge N,\; |u_n - x| < \varepsilon$.

**Theorem `T4` (`nonconvex_face_area_picard_cycle_vs_majorant_contraction`, `statements.md:70-92`):**
1. *(Concrete non-convexity & Picard 2-cycle)*:
   - $(A(1) + A(2))/2 < A(3/2)$ (violation of convexity; $A$ is concave at the kink);
   - On $[1, 2]$, $A(x) \ge 0$, $1 + A(x) > 0$, and $P(x) \in [1, 2]$;
   - On $[1, 5/3]$, $A(x) = \frac{3}{2}(x - 1)$ and $\frac{3}{2} x > 1$;
   - $P(1) = 2$, $P(2) = 1$, $P^{(n+2)}(1) = P^{(n)}(1)$ for all $n$, and $(P^{(n)}(1))$ does not converge.
2. *(Majorant contraction for the same concrete map, parameterized by `M ≥ 3`)*:
   - $2 + M > 0$, $0 \le \rho_M < 1$, $R(4/3) = 0$, $f_M(4/3) = 4/3$;
   - On $[1, 2]$, $f_M$ maps $[1, 2]$ into $[1, 2]$, and $4/3$ is the unique fixed point of $f_M$ and unique zero of $R$;
   - On $[1, 2]$, $A$ is $(3/2)$-Lipschitz and $f_M$ is a $\rho_M$-contraction;
   - From any $x \in [1, 2]$, $z_n = f_M^{(n)}(x)$ remains in $[1, 2]$, converges to $4/3$ with $|z_{n+1} - 4/3| \le \rho_M |z_n - 4/3|$, increases monotonically to $4/3$ if $x \le 4/3$, and decreases monotonically to $4/3$ if $4/3 \le x$.

**Alignment check:** True as stated, but see **M3** (Part 2 is restricted to the single hardcoded map rather than a general class of face-area functions, and `Spec/Face.lean:11` mislabels `area, residual` as `abstract-input`).

---

### 1.5 `Spec/Fork.lean` & `T5` (`statements.md:96-108`)

**Definitions (`Spec/Fork.lean`):**
- `runFrom step f t z n` (`L26-29`): Deterministic state-history trajectory starting from $z \in S \times H$ at absolute forcing index $t$: $z_0 = z$, $z_{n+1} = \operatorname{step}(z_n, f(t + n))$.
- `ForkData x y f g t` (`L31-32`): $x = y$ and $\forall n < t,\; f(n) = g(n)$.
- `memoryStep z f` (`L34`): $(s, h) \mapsto (s + h + f,\; f)$ on $\mathbb{R} \times \mathbb{R}$.
- `forcing n` (`L36`): $2$ if $n = 0$, else $1$.

**Theorem `T5` (`warmup_prefix_fork_equivalence_and_history_necessity`, `statements.md:96-108`):**
1. *(Universal)* For any deterministic `step : S × H → F → S × H`, equal initial pairs $x = y$, and forcings $f, g$ agreeing on $\{0, \dots, t-1\}$:
   - Prefix trajectories agree for all $n \le t$;
   - Resuming at time $t$ from the prefix-end pair $\operatorname{runFrom}(f, 0, x, t)$ under forcing $g$ matches the full $g$-trajectory at every $t + k$.
2. *(Omitted-history counterexample)* For `memoryStep` and `forcing` from $(0, 0)$:
   - At $t = 1$, $z = (2, 2)$ with $z.2 \ne 0$;
   - Resuming with history $z$ gives physical state $5$, matching the 2-step full run;
   - Resuming with zeroed history $(z.1, 0) = (2, 0)$ gives physical state $3 \ne 5$.

**Alignment check:** Exact and true; see **m5** regarding the thinness of Part 1.

---

### 1.6 `Spec/Diffusion.lean` & `T6` (`statements.md:112-124`)

**Definitions (`Spec/Diffusion.lean`):**
- `Diffusion` (`L23-28`): Two-cell diffusive edge with coarse storage `sL`, fine storage `sR`, conductance `w`, fine substep `dt`, and substep count `k : ℕ`.
- `duration d` (`L34`): $T := k \cdot \Delta t$.
- `DiffData d l r` (`L36-38`): $s_L, s_R, w, \Delta t > 0$, $k \ge 2$, $0 \le r < l$, $s_L < T w$ (coarse CFL $> 1$), and $\Delta t \, w \le s_R$ (fine CFL $\le 1$).
- `book d l r n` (`L41-46`): Accumulates $(n \Delta t \, w (l - r),\; r + n \Delta t \, w (l - r)/s_R)$ over $n$ substeps holding the initial difference $l - r$ frozen.
- `settle d l ledger` (`L48-49`): Debits accumulated volume from coarse cell: $(l - \operatorname{ledger}_1 / s_L,\; \operatorname{ledger}_2)$.
- `frozen d l r` (`L51`): `settle l (book l r k)` $= \bigl(l - \frac{Tw}{s_L}(l - r),\; r + \frac{Tw}{s_R}(l - r)\bigr)$.
- `implicitPair d l r z` (`L53-55`): Fully implicit backward-Euler two-cell equations over duration $T$:
  $$s_L(z_1 - l) + Tw(z_1 - z_2) = 0, \qquad s_R(z_2 - r) + Tw(z_2 - z_1) = 0.$$
- `exampleEdge` (`L57`): $s_L = 1,\; s_R = 2,\; w = 4,\; \Delta t = 1/8,\; k = 4$ (so $T = 1/2$).

**Theorem `T6` (`diffusive_multirate_monotonicity_barrier`, `statements.md:112-124`):**
1. *(Universal)* Under `DiffData d l r`, letting $y = \operatorname{frozen}(l, r)$:
   - $\Delta t \, w / s_R \le 1$ and $1 < T w / s_L$;
   - Overshoot & gradient inversion: $y_1 < r < y_2$ (hence $y_1 < y_2$);
   - Exact mass conservation: $s_L y_1 + s_R y_2 = s_L l + s_R r$;
   - Existence and uniqueness of the implicit solution $z$, which strictly satisfies $r < z_2 < z_1 < l$.
2. *(Concrete example)* For `exampleEdge` with $(l, r) = (1, 0)$: `DiffData 1 0` holds, $Tw/s_L = 2$, $\Delta t \, w/s_R = 1/4$, $\operatorname{frozen}(1, 0) = (-1, 1)$ (negative coarse stage and inversion), and $\operatorname{implicitPair}(1, 0, (1/2, 1/4))$.

**Alignment check:** Exact and true; see **m6** for modeling/scope observations.

---

## 2. Mathematical Truth, Edge-Case & Counterexample Audit (`T1`–`T6`)

### 2.1 `T1` (Iterated Kron)
- **Empty graph (`a.nodes = ∅`):** `ps ≠ []` forces `p ∈ a.nodes` via `Legal`, so `KronData` is unsatisfiable (no vacuous conclusion leak).
- **1-node graph (`a.nodes = {0}`, `ps = [0]`):** `b.nodes = ∅`, `b.SDDM` holds vacuously, `SafePivots` holds (`0 / s_0 = 0 ∈ [0, 1)`), `b.total + loss = 0 + s_0^2 / s_0 = s_0 = a.total`, `0 < s_0`, flux sums $= 0$, `recover [0] x 0 = b_0 / s_0` solves `a` while `b.Solves x` holds vacuously, `balance = 0`, and `|recover x 0 - recover y 0| = 0 ≤ ε`. **All conjuncts hold.**
- **All nodes eliminated (`ps` = permutation of `a.nodes`):** Same — `recover` produces the unique exact solution independent of `x`, so `a.Solves (recover x) ↔ True` and `Close` holds with distance `0 ≤ ε`.
- **Duplicate / out-of-bounds pivots:** Forbidden automatically by `Legal`, since `p ∈ a.nodes` and `eliminate` erases `p` from `nodes`.
- **Schur fill symmetry & nonnegativity:** `w'_{ij} = w_{ij} + w_{ip} w_{pj} / d_p` (`i ≠ j`), `w'_{ii} = 0`, `s'_i = s_i + w_{ip} s_p / d_p > 0`. Symmetry follows from `w_{ip} = w_{pi}` and `w_{pj} = w_{jp}` on `a.nodes`.
- **Cumulative storage shift:** $\sum_{i \in V \setminus \{p\}} s'_i = \sum_{i \in V \setminus \{p\}} s_i + \frac{s_p c_p}{d_p} = \operatorname{total}(a) - s_p + \frac{s_p(d_p - s_p)}{d_p} = \operatorname{total}(a) - \frac{s_p^2}{d_p}$. Exact!
- **Unconditional balance preservation:**
  $$s_p \hat{x}_p - b_p = \frac{s_p}{d_p}\sum_{j \ne p} w_{pj} x_j + b_p\left(\frac{s_p}{d_p} - 1\right) = \frac{s_p}{d_p}\sum_{j \ne p} w_{pj} x_j - \frac{c_p}{d_p} b_p,$$
  which cancels identically with the shifts in `s'_i x_i - b'_i` for **all** $x$ (even non-solutions). Exact!
- **Exact solution recovery (`a.Solves (liftRow p x) ↔ a'.Solves x`):** Verified by writing $x_i - \hat{x}_p = \frac{s_p x_i - b_p + \sum_{j \ne p} w_{pj}(x_i - x_j)}{d_p}$; the $j=i$ term vanishes, matching `w'_{ii} = 0`. Exact!
- **$L_\infty$ error non-expansiveness:** $|\hat{x}_p - \hat{y}_p| \le \frac{1}{d_p}\sum_{j \ne p} w_{pj}|x_j - y_j| \le \frac{c_p}{d_p}\varepsilon \le \varepsilon$ since $0 \le \frac{c_p}{d_p} < 1$ and $\varepsilon \ge 0$; retained rows preserve equality $|x_i - y_i| \le \varepsilon$. Exact!

### 2.2 `T2` (LTS + Donor Limiter)
- **Empty `C`, empty `F`, isolated cells, zero outflows (`q = 0` or `alpha = 0`):** All sums over empty `Fintype` are `0`; isolated cells have `sign = 0`, `delta = 0`, `demand = 0 ≤ initial`; positivity and conservation hold trivially.
- **Positivity induction:** For $m < 2^{\operatorname{top}}$, inactive ticks have `delta = 0`. At active ticks, for every face $f$ incident to $c$, `Clocks` gives $\operatorname{cell}(c) \le \operatorname{face}(f) \implies 2^{\operatorname{cell}(c)} \le 2^{\operatorname{face}(f)}$, while non-incident faces have $\operatorname{sign}(c, f) = 0$. Since $\Delta t > 0$ and $u \ge -\max(0, -u)$,
  $$\operatorname{delta}(c, m) \ge -\sum_f 2^{\operatorname{cell}(c)} \Delta t \max(0, -\operatorname{sign}(c, f)\operatorname{rate}(f, m)) \ge -\operatorname{demand}(c, m) \ge -V_c(m),$$
  so $V_c(m+1) \ge 0$. Exact!
- **Macro-step conservation:** Since $2^{\operatorname{cell}(c)} \mid 2^{\operatorname{face}(f)} \mid 2^{\operatorname{top}}$, each face block $k \in \{0, \dots, 2^{\operatorname{top}-\operatorname{face}(f)}-1\}$ contains exactly $2^{\operatorname{face}(f)-\operatorname{cell}(c)}$ active ticks of $c$ with constant rate $R_k = \alpha(f, k) q(f, k)$. Hence
  $$\sum_{m < 2^{\operatorname{top}}} \operatorname{pulse}(c, f, m) = \sum_{k < 2^{\operatorname{top}-\operatorname{face}(f)}} 2^{\operatorname{face}(f)} \Delta t \, R_k,$$
  independent of $c$ whenever $\operatorname{cell}(c) \le \operatorname{face}(f) \le \operatorname{top}$. Summing over $c$ telescopes `macroChange` to $\sum_f (P(\operatorname{right}(f), f) - P(\operatorname{left}(f), f)) = 0$. Exact!
- **Counterexample `Schedule.mismatch` arithmetic verification:**
  - `cell false = 0 ≤ 0 = face () < 1 = cell true ≤ 1 = top`.
  - `rate () 0 = 1`, `rate () 1 = 3`.
  - Cell `false` (`period = 1`): $V(0)=4$, $\operatorname{demand}(0)=1 \le 4$, $\delta(0)=-1 \implies V(1)=3$; $\operatorname{demand}(1)=3 \le 3$, $\delta(1)=-3 \implies V(2)=0$. `macroChange false = -4`.
  - Cell `true` (`period = 2`): $V(0)=0$, $\operatorname{demand}(0)=0 \le 0$, $\delta(0)=+2 \implies V(1)=2$; tick $1$ inactive $\implies V(2)=2$. `macroChange true = 2`.
  - Total: $-4 + 2 = -2$. `Limited` holds (`Affordable` satisfied at all active ticks). Exact!

### 2.3 `T3` (Staggered Wave CFL)
- **Sign convention & exact energy invariance:** With $S(\eta' - \eta) = -\Delta t D^\top q$ and $G^{-1}(q' - q) = +\Delta t D \eta'$:
  $$2E(\eta', q') - 2E(\eta, q) = -\Delta t\langle D\eta' + D\eta, q\rangle + \Delta t\langle q' + q, D\eta'\rangle - \Delta t\langle q', D\eta'\rangle + \Delta t\langle q, D\eta\rangle = 0.$$
  Holds identically for **all** $\Delta t > 0$ (even above CFL). Exact!
- **Coercivity & CFL threshold (`CFL r`):** By AM-GM for $r > 0$, $g_f > 0$:
  $$\Delta t \, q_f (D\eta)_f \le \frac{r}{g_f} q_f^2 + \frac{\Delta t^2 g_f}{4r} (D\eta)_f^2 \le \frac{r}{g_f} q_f^2 + \frac{2\Delta t^2 g_f}{4r} (\eta_{\operatorname{left}(f)}^2 + \eta_{\operatorname{right}(f)}^2).$$
  Summing over $f$ gives $\Delta t \langle q, D\eta\rangle \le r \sum_f q_f^2 / g_f + \sum_i \frac{2\Delta t^2 \operatorname{charge}(i)}{4r} \eta_i^2 \le 2r P(\eta, q)$ iff $2 \Delta t^2 \operatorname{charge}(i) \le 4 r^2 s_i$. Thus $(1 - r)P(z) \le E(z)$ for $0 < r \le 1$, giving $E(z) \ge 0$ for $r \le 1$ and $P(\operatorname{orbit}(z,n)) \le E(z)/(1 - r)$ for $r < 1$. Exact!
- **Threshold null-state (`Wave.edge 2`, $z = ((1, -1), 2)$):** `charge = 2`, $2(1)^2(2) = 4 \le 4(1)^2(1)$ (`CFL 1`), $P(z) = (1 + 1 + 4/2)/2 = 2 > 0$, $E(z) = 2 - \frac{1}{2}(2 \cdot 2) = 0$. Exact!
- **Above-CFL blow-up (`Wave.edge (9/4)`, $z = ((1, -1), 3)$):** $\Delta t^2(2g()) = 9/2 > 4$; $\eta' = (1 - 3, -1 + 3) = (-2, 2)$; $D\eta' = -4$; $q' = 3 + \frac{9}{4}(-4) = -6$. Thus $\operatorname{next}(z) = (-2)z$, $\operatorname{orbit}(z, n) = (-2)^n z$, and $|(\operatorname{orbit}(z, n))_1(\text{false})| = 2^n \to \infty$. Exact!
- **Totality check (`G = 0`, `0⁻¹`):** `WaveData` requires $\forall i,\; 0 < s_i$ and $\forall f,\; 0 < g_f$, and `energy z / (1 - r)` is guarded by `r < 1 →`. Zero totality traps!

### 2.4 `T4` (Non-Convex Face Area Picard 2-Cycle vs Majorant Contraction)
- **Non-convexity:** $A(1) = 0$, $A(2) = 1$, $A(3/2) = 3/4$; $(0 + 1)/2 = 1/2 < 3/4$. Exact!
- **Picard 2-cycle:** $P(1) = 2/(1 + 0) = 2$, $P(2) = 2/(1 + 1) = 1$; $P^{(n+2)}(1) = P^{(n)}(1)$; no limit exists (distance between consecutive iterates is $1$). Exact!
- **Majorant contraction for $M \ge 3$:** On $[1, 2]$, $A$ is nondecreasing and $(3/2)$-Lipschitz with $0 \le A(x) \le 1$. For $1 \le x \le y \le 2$:
  $$R(y) - R(x) = (1 + A(x))(y - x) + y(A(y) - A(x)) \in \bigl[1 \cdot (y - x),\; (2 + 2 \cdot \tfrac{3}{2})(y - x)\bigr] = [y - x,\; 5(y - x)] \subseteq [y - x,\; (2 + M)(y - x)].$$
  Therefore $0 \le f_M(y) - f_M(x) \le \bigl(1 - \frac{1}{2+M}\bigr)(y - x) = \rho_M(y - x)$ with $\rho_M \in [4/5, 1)$. Also $R(4/3) = (3/2)(4/3) - 2 = 0$, $f_M(1) = 1 + \frac{1}{2+M} > 1$, $f_M(2) = 2 - \frac{2}{2+M} < 2$, so $f_M([1,2]) \subset [1,2]$, $4/3$ is the unique fixed point/zero, and iterates converge monotonically from either side. Exact!

### 2.5 `T5` (Warm-Up Prefix-Fork)
- **Universal prefix & fork equivalence:** Straightforward induction on $n \le t$ and $k \in \mathbb{N}$; holds at $t = 0$ as well (`∀ n < 0` vacuous). Exact!
- **Omitted-history counterexample:** `runFrom memoryStep forcing 0 (0,0) 1 = (0 + 0 + 2, 2) = (2, 2)`; full step 2 gives `(2 + 2 + 1, 1) = (5, 1)`; fork with `(2, 2)` gives `(5, 1)`; fork with `(2, 0)` gives `(2 + 0 + 1, 1) = (3, 1)`, and $3 \ne 5$. Exact!

### 2.6 `T6` (Diffusive Multirate Monotonicity Barrier)
- **Frozen-flux trajectory:** $y_1 = l - \frac{Tw}{s_L}(l - r)$, $y_2 = r + \frac{Tw}{s_R}(l - r)$. Since $Tw/s_L > 1$ and $l - r > 0$, $y_1 - r = (1 - Tw/s_L)(l - r) < 0 \implies y_1 < r$. Since $Tw/s_R > 0$, $y_2 > r$. Hence $y_1 < r < y_2$, and $s_L y_1 + s_R y_2 = s_L l + s_R r$. Exact!
- **Implicit system:** Determinant $\Delta = s_L s_R + Tw(s_L + s_R) > 0$. Unique solution:
  $$z_1 = l - \frac{Tw s_R}{\Delta}(l - r), \qquad z_2 = r + \frac{Tw s_L}{\Delta}(l - r), \qquad z_1 - z_2 = \frac{s_L s_R}{\Delta}(l - r) > 0.$$
  Hence $r < z_2 < z_1 < l$ strictly. Exact!
- **`exampleEdge` (`sL=1, sR=2, w=4, dt=1/8, k=4`, `l=1, r=0`):** $T = 1/2$, $Tw/s_L = 2$, $\Delta t \, w / s_R = 1/4$, `frozen 1 0 = (-1, 1)`, and `implicitPair 1 0 (1/2, 1/4)`: $1(\frac{1}{2}-1) + 2(\frac{1}{2}-\frac{1}{4}) = 0$ and $2(\frac{1}{4}-0) + 2(\frac{1}{4}-\frac{1}{2}) = 0$. Exact!

### 2.7 Lean `ℝ` Totality & `ℕ` Truncated-Subtraction Audit
- **Checked every `/` and `ℕ` `-` across all 6 `Spec/*.lean` files and `statements.md`:**
  - `Spec/Kron.lean`: All divisions are by `a.diag p`, guaranteed $> 0$ under `KronData` (`a.SDDM` + `Legal`). Zero `ℕ` subtractions.
  - `Spec/Transfers.lean`: Only `ℕ` `/` and `%` by `period l = 2 ^ l ≥ 1`. Zero `ℝ` divisions, zero `ℕ` subtractions.
  - `Spec/Waves.lean` & `statements.md`: Divisions by `a.s i > 0`, `a.g f > 0` (under `WaveData`), constant `2`, and `1 - r > 0` (guarded by `r < 1 →`). Zero `ℕ` subtractions.
  - `Spec/Face.lean`: Divisions by `2`, `1 + area x ≥ 1` (on `InBand`), and `2 + M ≥ 5` (under `FaceData`). Zero `ℕ` subtractions.
  - `Spec/Fork.lean`: Zero divisions, zero `ℕ` subtractions.
  - `Spec/Diffusion.lean` & `statements.md`: Divisions by `d.sR > 0` and `d.sL > 0` (under `DiffData`). Zero `ℕ` subtractions.
- **Result:** **0 totality traps, 0 truncated-subtraction traps.**

---

## 3. Non-Vacuity & Witness Quality Audit (`Witness/Graphs.lean`, `Witness/Models.lean`)

| Witness | File & Lines | Non-Vacuous? | Exact Arithmetic Verified? | Quality / Degeneracy Assessment |
|---|---|---|---|---|
| `kron_witness` | `Witness/Graphs.lean:13-44` | Yes | Yes (`w' 0 2 = 1/3`, `w'' 0 3 = 1/8`, `Solves`, `Close`) | Good structure: 4 nodes (`{0,1,2,3}`), 2 rounds (`[1,2]`), genuine fill creation and reuse, `y 0 ≠ x 0`. **Minor (`m2`):** uniform `s=1, w=1, b=1` and constant `x≡1, y≡3/2` make all fluxes identically `0`. |
| `lts_witness` | `Witness/Graphs.lean:47-70` | Yes | Yes (`demand false 1 = 2 = volume false 1`, `delta = -1, 2`) | Good: `cell false = 0 < 1 = cell true`, `0 < alpha = 1/2 < 1`, dry receiver `initial true = 0`, tight budget at `m = 1`. **Minor (`m3`):** single face block (`face = top = 1`), constant `q` and `alpha`, so block indexing `m / period (face f)` never crosses a boundary. |
| `wave_witness` | `Witness/Models.lean:15-21` | Yes | Yes (`energy = 1`, `next = (0, 1; 1/2)`, tight `CFL (1/2)`) | Non-degenerate (`r = 1/2 < 1`, `grad ≠ 0`, `q ≠ 0`). **Minor (`m4`):** 1-edge uniform-storage graph (`edge (1/2)`). |
| `face_witness` | `Witness/Models.lean:23-27` | Yes | Yes (`area = 3/4`, `residual = 5/8`, `damp = 11/8`, `rho = 4/5`) | Clean interior point `x = 3/2 ∈ (1, 2)` at tight `M = 3`. |
| `fork_witness` | `Witness/Models.lean:29-40` | Yes | Yes (`runFrom f 1 = (2,2)`, `runFrom g 2 = (7,3)`) | Clean: `t = 1 > 0`, diverging post-fork forcing `f 1 = 1 ≠ 3 = g 1`. |
| `diffusion_witness` | `Witness/Models.lean:42-47` | Yes | Yes (`dt*w/sR = 1/4`, `T*w/sL = 2`, `book 1 = (1/2, 1/4)`, `book 2 = (1, 1/2)`) | Clean asymmetric storages (`sL = 1, sR = 2`), `k = 4` substeps, verifies intermediate substep ledger values. |

---

## 4. Clean-Room & Trust-Boundary Check

- Scanned all 9 files (code, identifiers, docstrings, Abstraction & Placeholder Ledgers, and `statements.md` prose).
- **Private/internal project or engine names:** None found (ledgers and prose use generic "Engine correspondence" / "Engine probes are prospective").
- **Client watershed names:** None found.
- **Unapproved personal names:** None found (only standard mathematical/numerical terms `Kron`, `Picard`, `SDDM`, `CFL`, `LTS`).
- **Minor check (`m7`):** Confirm that the acronym `nepin` appearing solely in the package/namespace identifier `FloodLeanKronLtsNepinGuarantees` (matching the PR directory `domains/kron_lts_nepin_guarantees`) is an approved public-facing identifier.
