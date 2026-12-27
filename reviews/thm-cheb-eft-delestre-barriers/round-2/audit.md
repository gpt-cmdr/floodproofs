# Independent Blind Back-Translation & Round 2 Disposition Verification

> Statement review by Gemini 4 Neon in a fresh context, before proof construction. Local paths and the working label were removed for publication.
> It accepted the [revised statements](statements.md). It is a statement review and does not cover the proofs.

**Target:** `domains/cheb_eft_delestre_barriers` — Round 2 Revision  
**Protocol:** Strict Two-Phase Isolated Read-Only Audit  
- **Phase 1 (Blind Back-Translation):** Audited ONLY the 7 revised specification, statement, and witness files before reading any Round 1 material.
- **Phase 2 (Disposition Verification):** Audited ONLY `blind-review-neon-round1.md` and `statements-round1.md` after completing Phase 1.

**Audited Files:**
1. `statements.md`
2. `FloodLeanChebEftDelestreBarriers/Spec/Operator.lean`
3. `FloodLeanChebEftDelestreBarriers/Spec/Rounding.lean`
4. `FloodLeanChebEftDelestreBarriers/Spec/Reconstruction.lean`
5. `FloodLeanChebEftDelestreBarriers/Spec/RareEvent.lean`
6. `FloodLeanChebEftDelestreBarriers/Spec/Volume.lean`
7. `FloodLeanChebEftDelestreBarriers/Witness/Barriers.lean`
8. `blind-review-neon-round1.md` *(Phase 2 only)*
9. `statements-round1.md` *(Phase 2 only)*

---

## Executive Summary & Verdict

- **Verdict:** **`APPROVE`** — Ready to materialize `Challenge/` and prove.
- **New Blockers:** **0**
- **New Majors:** **0**
- **New Minors:** **0** *(two purely informational notes recorded below; neither is a defect)*
- **Round 1 Findings Disposition:** Both Round 1 Majors (`M1`, `M2`) and all actionable Round 1 Minors (`m1`–`m6`) are **fully resolved** without regressions, false statements, vacuity, totality traps (`0/0`, `0⁻¹`, `ℕ`-subtraction), or clean-room leaks. Item `m7` (pinned v4.36.0 Mathlib import/lemma compilation in CI) remains an external CI verification step outside this read-only audit.

---

## Phase 1: Independent Blind Back-Translation & Mathematical Audit

### 1.1 `T1` (`Spec/Operator.lean` & `lottes_fourth_kind_chebyshev_spd_and_gershgorin_bound`)

- **Definitions (`Spec/Operator.lean`):**
  - `cheb s k`: $q_0(s) = 1$, $q_1(s) = 1 - \frac{4}{3}s$, $q_{k+2}(s) = \frac{2(2k+3)(1-2s)q_{k+1}(s) - (2k+1)q_k(s)}{2k+5}$. Denominator $2k+5 \ge 5 > 0$ for all $k \in \mathbb{N}$.
  - `Sddm S W`: $S_i > 0$, $W_{ij} = W_{ji}$, $W_{ij} \ge 0$, $W_{ii} = 0$.
  - `applyA S W v i` $= S_i v_i + \sum_j W_{ij}(v_i - v_j)$, `diagA S W i` $= S_i + \sum_j W_{ij}$, `dot x y` $= \sum_i x_i y_i$.
  - `smoother S W r k`: $k$-step 4th-kind Chebyshev smoother from zero initial guess with fixed spectral bound $2$, dividing only by `diagA S W i` ($> 0$ under `Sddm`) and $2k+5 \ge 5$.
- **Theorem Clauses (`statements.md:50-69`):**
  1. *(Trig identity):* $(2k+1)\sin\varphi \cdot q_k(\sin^2\varphi) = \sin((2k+1)\varphi)$ for all $k \in \mathbb{N}, \varphi \in \mathbb{R}$. **TRUE** by induction using $1 - 2\sin^2\varphi = \cos(2\varphi)$ and $2\cos(2\varphi)\sin((2k+3)\varphi) - \sin((2k+1)\varphi) = \sin((2k+5)\varphi)$.
  2. *(Strict bracket):* For $k \ge 1$ and $s \in (0, 1]$, $|q_k(s)| < 1 \land 0 < 1 - q_k(s) < 2$. **TRUE** since choosing $\varphi \in (0, \pi/2]$ with $\sin\varphi = \sqrt{s} > 0$ gives $|\cos\varphi| < 1$ and strictly $|\sin((2k+1)\varphi)| < (2k+1)\sin\varphi$ for $2k+1 \ge 3$.
  3. *(Operator & smoother properties under `Sddm S W` on finite `ι : Type`):*
     - **(3a)** With local `[DecidableEq ι]`: $D_i > 0$ and $(A e_i)_i = D_i$ (uses $W_{ii} = 0$). **TRUE**.
     - **(3b)** For $v \neq 0$: $0 < \langle v, Av \rangle < 2\sum_i D_i v_i^2$. **TRUE** because $\langle v, Av \rangle = \sum_i S_i v_i^2 + \frac{1}{2}\sum_{i,j} W_{ij}(v_i - v_j)^2 > 0$ and $2\sum_i D_i v_i^2 - \langle v, Av \rangle = \sum_i S_i v_i^2 + \frac{1}{2}\sum_{i,j} W_{ij}(v_i + v_j)^2 > 0$.
     - **(3c)** Eigenmode error: $Ax = 2sDx \implies x - M_k(Ax) = q_k(s)x$. **TRUE** by induction using $2(2k+3) - (2k+1) = 2k+5$ and $D_i > 0$.
     - **(3d)** Symmetry: $\langle t, M_k r \rangle = \langle M_k t, r \rangle$. **TRUE** via $M_k = D^{-1/2} p_k(D^{-1/2} A D^{-1/2}) D^{-1/2}$.
     - **(3e)** SPD for $k \ge 1$: $r \neq 0 \implies \langle r, M_k r \rangle > 0$. **TRUE** since $\lambda_j = 2s_j \in (0, 2)$ implies $(1 - q_k(s_j)) / (2s_j) > 0$.
     - **(3f)** Energy bound for $k \ge 1$: $x \neq 0 \implies \langle Ax, M_k(Ax) \rangle < 2\langle x, Ax \rangle$. **TRUE** since $1 - q_k(s_j) < 2$ and $\lambda_j > 0$.
- **Edge cases & totality:** `ι = Empty` holds vacuously; zero `0/0` or `ℕ`-subtraction traps.
- **Witness (`sddm_witness`, `Witness/Barriers.lean:24-48`):**
  - $S = (2, 7)$, $W_{01} = W_{10} = 2$, $D = (4, 9)$, $v = (1, -1)$, $x = (3, -2)$.
  - Verified independently: $Av = (6, -11)$, $\langle v, Av \rangle = 17 < 26 = 2(4 + 9)$; $u_1 = (1/6, -2/27)$, $Au_1 = (22/27, -1)$, $u_2 = (23/90, -4/45)$ (not proportional to $u_1$); $Ax = (16, -24) = \frac{4}{3} D x$ (so $s = 2/3$), $q_1(2/3) = 1/9$, $M_1(Ax) = (8/3, -16/9) = \frac{8}{9}x$; $q_1(1) = -1/3$, $q_2(1) = 1/5$. **ALL EXACT.**

---

### 1.2 `T2` (`Spec/Rounding.lean` & `eft_twosum_exact_and_portable_mmatrix_enclosure`)

- **Definitions (`Spec/Rounding.lean`):**
  - `Rounding u η fl`: $0 \le u < 1/2$, $0 \le \eta$, $\forall x, |\operatorname{fl}(x) - x| \le u|x| + \eta$. Note $1 - u > 1/2 > 0$.
  - `err a b s` $= (a - (s - (s - a))) + (b - (s - a)) = a + b - s$ in exact arithmetic (honestly documented as exact correction).
  - `twoSum fl a b`: all six operations rounded: $s = \operatorname{fl}(a+b)$, $b' = \operatorname{fl}(s-a)$, $a' = \operatorname{fl}(s-b')$, $\delta_b = \operatorname{fl}(b-b')$, $\delta_a = \operatorname{fl}(a-a')$, output $(s, \operatorname{fl}(\delta_a + \delta_b))$.
  - `compStep`, `compSum`, `absSum`, `sumBound`, `compBound`, `radius`, `inflate`, `Margin`: unchanged from clean mathematical structure; `radius` divides only by $1 - u > 0$.
- **Theorem Clauses (`statements.md:71-108`):**
  1. *(Clause 1 — General 6-op `TwoSum` exactness without `Rounding`, lines 72-78):*
     For any $\operatorname{fl} : \mathbb{R} \to \mathbb{R}$ and $a, b \in \mathbb{R}$, with $s := \operatorname{fl}(a+b)$ and $b' := \operatorname{fl}(s-a)$ (NOT assumed equal to $s-a$):
     if $\operatorname{fl}(s - b') = s - b'$, $\operatorname{fl}(b - b') = b - b'$, $\operatorname{fl}(a - (s - b')) = a - (s - b')$, and $\operatorname{fl}(a + b - s) = a + b - s$, then
     $$\texttt{twoSum}\;\operatorname{fl}\;a\;b = (s, a + b - s) \;\land\; (\texttt{twoSum}\;\operatorname{fl}\;a\;b).1 + (\texttt{twoSum}\;\operatorname{fl}\;a\;b).2 = a + b.$$
     **TRUE:** $a' = s - b'$, $\delta_b = b - b'$, $\delta_a = a - (s - b')$, so $\delta_a + \delta_b = (a - s + b') + (b - b') = a + b - s$ with $b'$ cancelling identically even when $b' \neq s - a$; then $\operatorname{fl}(\delta_a + \delta_b) = a + b - s$.
  2. *(Clause 2 — Under `Rounding u η fl`, lines 79-97):*
     - **(2a)** Exact `err` identity and bound $|\operatorname{err}(a,b,\operatorname{fl}(a+b))| \le u|a+b| + \eta$. **TRUE**.
     - **(2b)** Compensated sum error bound $|\operatorname{compSum}(\operatorname{fl}, l) - \sum l| \le u|\sum l| + (1+u)\operatorname{compBound}(u,\eta,l) + \eta$ and enclosure $|\sum l| \le \operatorname{radius}(u,\eta,\operatorname{fl},l)$. **TRUE**: writing $s_n + E = \sum l$ and $|c_n - E| \le B := \operatorname{compBound}(u,\eta,l)$, we have $|(s_n + c_n) - \sum l| \le B$. Applying `Rounding` to $x = s_n + c_n$ gives directly $(1-u)|x| \le |\operatorname{fl}(x)| + \eta$, whence $|\sum l| \le |x| + B \le (|\operatorname{compSum}(\operatorname{fl}, l)| + \eta)/(1-u) + B = \operatorname{radius}(u,\eta,\operatorname{fl},l)$ (no extra $(1+u)/(1-u)$ factor needed!). Also holds for $l = []$.
     - **(2c)** Under `Margin u η κ τ` and $x \ge 0$, $x \le \operatorname{inflate}(\operatorname{fl}, \kappa, \tau, x)$. **TRUE** (`Margin` and $1-u > 0$ imply $\kappa > 0$ and $\tau - \kappa\eta \ge \eta/(1-u) \ge 0$, so $y = \kappa\operatorname{fl}(x) + \tau \ge 0$ and $\operatorname{fl}(y) \ge (1-u)^2\kappa x + ((1-u)\tau - (1-u)\kappa\eta - \eta) \ge x$).
     - **(2d)** Portable M-matrix enclosure: `Sddm S W`, `Margin u η κ τ`, $(\texttt{terms}\;i).\text{sum} = b_i - (A\tilde{x})_i$, $\operatorname{inflate}(\operatorname{fl}, \kappa, \tau, \operatorname{radius}(u,\eta,\operatorname{fl},\texttt{terms}\;i)) \le \varepsilon(Av)_i$ imply unique $x^*$ with $Ax^* = b$ and $|\tilde{x}_i - x^*_i| \le \varepsilon v_i$. **TRUE** via inverse-positivity of the SDDM matrix $A$ ($Az \ge 0 \implies z \ge 0$), without requiring separate positivity hypotheses on $\varepsilon$ or $v$.
  3. *(Clause 3 — Uniform $v \equiv 1$ M-matrix enclosure, lines 98-103):* **TRUE** since $(A\mathbf{1})_i = S_i$.
  4. *(Clause 4 — Negative counterexample to `Rounding (1/4) 0 fl` implying `TwoSum` exactness, lines 104-107):*
     $$\exists\,(\operatorname{fl} : \mathbb{R} \to \mathbb{R})\,(a\;b : \mathbb{R}),\; \texttt{Rounding}\;(1/4)\;0\;\operatorname{fl} \;\land\; (\forall x,\; \operatorname{fl}(-x) = -\operatorname{fl}(x)) \;\land\; (\forall x,\; \operatorname{fl}(\operatorname{fl}(x)) = \operatorname{fl}(x)) \;\land\; \operatorname{fl}(0) = 0 \;\land\; \operatorname{fl}(a) = a \;\land\; \operatorname{fl}(b) = b \;\land\; (\texttt{twoSum}\;\operatorname{fl}\;a\;b).1 + (\texttt{twoSum}\;\operatorname{fl}\;a\;b).2 \neq a + b.$$
     **TRUE** — independently constructed and verified in Section 1.6 below!
- **Edge cases & totality:** Zero `0/0` or `ℕ`-subtraction traps.

---

### 1.3 `T3` (`Spec/Reconstruction.lean` & `delestre_steep_slope_hydrostatic_stall_vs_tilted_drive`)

- **Definitions (`Spec/Reconstruction.lean`):** `recon`, `hydroSource`, `slopeSource`, `tiltedSource`, `SteepSheet`. Unchanged, clean.
- **Theorem Clauses (`statements.md:113-135`):**
  1. Under `SteepSheet`: $h_L^* = h_L$, $h_R^* = 0$, `hydroSource` $= g h_L^2 / (2\,\Delta x)$. **TRUE**.
  2. Uniform depth under `SteepSheet`: `hydroSource > 0`, `slopeSource = (2(zL-zR)/h) * hydroSource`, force amplification, quadratic-drag velocity ratio $K v_H \le v_S$ whenever $K \ge 0$ and $K^2 h \le 2(z_L - z_R)$, and `tiltedSource = slopeSource`. **TRUE**.
  3. Mild slope $0 \le z_L - z_R \le h$ ($\Delta x > 0, h > 0$): `hydroSource = slopeSource - g(zL-zR)^2 / (2 dx)`. **TRUE**.
  4. Lake-at-rest ($\Delta x > 0, h_L > 0, h_R > 0, z_L + h_L = z_R + h_R$): both `tiltedSource = 0` and `hydroSource = 0`. **TRUE**.
  5. Strict positive tilted drive ($g, \Delta x, h_f, h > 0$, $z_R < z_L$): `0 < tiltedSource g dx hf zL h zR h`. **TRUE**.
- **Witness (`steepSheet_witness`, `Witness/Barriers.lean:221-241`):**
  - $g = 10, \Delta x = 1, z_L = 9/50, h = 1/100, z_R = 0, c = 9/500, v_H = 1/6, v_S = 1$.
  - Verified independently: `hydroSource = 1/2000`, `slopeSource = tiltedSource = 9/500`, $c v_H^2 = 1/2000$, $c v_S^2 = 9/500$, $6^2 h = 9/25 = 2(z_L - z_R)$, $v_S = 6 v_H$; mild step $z_L' = h/2 = 1/200$ gives `hydroSource = 3/8000` and `slopeSource = 1/2000`; still pool $h_R = 19/100$ gives $z_L + h = z_R + 19/100$ and both sources $= 0$. **ALL EXACT.**

---

### 1.4 `T4` (`Spec/RareEvent.lean` & `cvis_rare_event_unbiased_and_linear_cv_collapse`)

- **Definitions (`Spec/RareEvent.lean`):** `Binary`, `exceed`, `weighted`, `Law`, `RareEvent`, `mean`, `variance`, `mixture`. Unchanged, clean.
- **Theorem Clauses (`statements.md:141-168`):**
  - Clauses 1a–1g (IS unbiasedness, CV+IS unbiasedness for arbitrary $\alpha$, nonnegativity of IS variance, exact variance reduction identity, dominance criterion, matched-mean CV degradation iff $2\mathbb{E}_p[YX] < \mathbb{E}_p[Y](1 + \mathbb{E}_p[Y])$, defensive mixture `Law` and exact second moment under $0 < \varepsilon \le 1$ and $\mathbb{E}_p[X] > 0$): **ALL TRUE**, zero `0/0` traps.
  - Clause 2 (4-state counterexample): $p = [1, 3, 3, 393]/400$, $q \equiv 1/4$, $Y = [1, 1, 0, 0]$, $X = [1, 0, 1, 0]$, $\mathbb{E}_p[Y] = \mathbb{E}_p[X] = 1/100$, $\operatorname{Var}_p(Y) = 99/10000$, $\operatorname{Var}_p(Y-X) = 3/200 > 99/10000$, $\operatorname{Var}_q((p/q)Y) = 3/20000$, and $\operatorname{Var}_{m_{1/2}}((p/m_{1/2})Y) = \frac{1}{20200} + \frac{149}{10000} > \frac{99}{10000}$. **ALL EXACT.**
- **Witness (`rareEvent_witness`, `Witness/Barriers.lean:246-269`):** $p = [1/10, 1/20, 1/20, 4/5]$, $q = [2/5, 1/5, 1/5, 1/5]$, $Y = [1, 1, 0, 0]$, $X = [1, 0, 1, 0]$: $\mathbb{E}_p[Y] = \mathbb{E}_p[X] = 3/20$, $\operatorname{Var}_p(Y) = 51/400$, $\operatorname{Var}_q((p/q)Y) = 3/200$, $\operatorname{Var}_p(Y-X) = 1/10 < 51/400$. **ALL EXACT.**

---

### 1.5 `T5` (`Spec/Volume.lean` & `stelling_vce_single_solve_positivity_and_conservation`)

- **Definitions (`Spec/Volume.lean`):** `VolumeData`, `exchange`, `Step`, `explicitStep`. Unchanged, clean.
- **Theorem Clauses (`statements.md:174-190`):**
  1. Existence, uniqueness, mass conservation, and unconditional nonnegativity under `VolumeData` on any finite `C : Type` (works for asymmetric $k_{ij} \neq k_{ji}$, arbitrary $k_{ii} \ge 0$, disconnected graphs, and `C = Empty`): **TRUE** via strict column diagonal dominance ($\sum_i M_{ij} = 1$) and summing $MV = b \ge 0$ over $N = \{i \mid V_i < 0\}$.
  2. Symmetric-rate Laplacian form: **TRUE**.
  3. Area-weighted form ($S_i > 0$, $w_{ij} = w_{ji}$): **TRUE**.
  4. 2-cell contrast ($\Delta t = 2$, $V^{\text{old}} = (1, 0)$, $V = (3/5, 2/5)$, `explicitStep ... false = -1`): **TRUE**.
- **Witness (`volumeData_witness`, `Witness/Barriers.lean:274-294`):**
  - $k_{01} = 3, k_{10} = 1, w_{01} = w_{10} = 3, S = (1, 3)$ (so $k_{ij} = w_{ij}/S_i$), $\Delta t = 2$, $V^{\text{old}} = (4, 0)$, $q^{\text{in}} = (0, 1/2)$, $V = (14/9, 31/9)$.
  - Verified independently: $\operatorname{exchange}(k, V, \text{false}) = 3(14/9) - 1(31/9) = 11/9$; $14/9 + 2(11/9) = 36/9 = 4$; $31/9 - 22/9 = 1 = 0 + 2(1/2)$; `explicitStep ... false` $= 4 - 2(12) = -20 < 0$. **ALL EXACT.**

---

### 1.6 Independent Arithmetic Verification of Revised `M1` Witness & `M2` Counterexample

#### A. Revised `M1` 3-Digit Binary `TwoSum` Witness (`Witness/Barriers.lean:51-214`)

Model: `snap w x := w * round (x / w)` where Mathlib `round y = ⌊y + 1/2⌋` (ties round up), and
$$\texttt{threeBit}(x) = \begin{cases} \texttt{snap}\;2\;x & 8 \le x < 16, \\ \texttt{snap}\;4\;x & 16 \le x < 32, \\ \texttt{snap}\;8\;x & 32 \le x < 64, \\ x & \text{otherwise.} \end{cases}$$

1. **`Rounding (1/8) (1/100) threeBit` check:**
   - On $[8, 16)$: $|\texttt{snap}\;2\;x - x| \le 1 = \frac{1}{8}\cdot 8 \le \frac{1}{8}|x| + \frac{1}{100}$.
   - On $[16, 32)$: $|\texttt{snap}\;4\;x - x| \le 2 = \frac{1}{8}\cdot 16 \le \frac{1}{8}|x| + \frac{1}{100}$.
   - On $[32, 64)$: $|\texttt{snap}\;8\;x - x| \le 4 = \frac{1}{8}\cdot 32 \le \frac{1}{8}|x| + \frac{1}{100}$.
   - Elsewhere: $|x - x| = 0 \le \frac{1}{8}|x| + \frac{1}{100}$. **EXACT.**

2. **Forward order `twoSum threeBit (7 / 2) 14` (inexact $b'$, both $\delta_a$ and $\delta_b$ nonzero):**
   - Inputs: $a = 7/2 = 3.5$ ($< 8$, exact: $\texttt{threeBit}(7/2) = 7/2$), $b = 14$ ($\in [8, 16)$, $14/2 + 1/2 = 7.5 \in [7, 8)$, so $\texttt{threeBit}(14) = 2 \cdot 7 = 14$).
   - Step 1: $a + b = 35/2 = 17.5 \in [16, 32)$. $(35/2)/4 + 1/2 = 39/8 = 4.875 \in [4, 5) \implies s = 4 \cdot 4 = 16$. (Exact error $a + b - s = 3/2$.)
   - Step 2: $s - a = 16 - 7/2 = 25/2 = 12.5 \in [8, 16)$. $(25/2)/2 + 1/2 = 27/4 = 6.75 \in [6, 7) \implies b' = 2 \cdot 6 = 12$. Since $12 \neq 25/2$, **$b'$ is strictly inexact!**
   - Step 3: $s - b' = 16 - 12 = 4 < 8 \implies a' = \texttt{threeBit}(4) = 4 = s - b'$ (exact).
   - Step 4: $b - b' = 14 - 12 = 2 < 8 \implies \delta_b = \texttt{threeBit}(2) = 2 = b - b'$ (exact, **nonzero**).
   - Step 5: $a - a' = 7/2 - 4 = -1/2 < 8 \implies \delta_a = \texttt{threeBit}(-1/2) = -1/2 = a - (s - b')$ (exact, **nonzero**).
   - Step 6: $\delta_a + \delta_b = -1/2 + 2 = 3/2 < 8 \implies \texttt{threeBit}(\delta_a + \delta_b) = 3/2 = a + b - s$ (exact).
   - Output: `(16, 3 / 2)` with $16 + 3/2 = 35/2 = 7/2 + 14$. All four T2.1 hypotheses hold while $b' = 12 \neq 12.5$ and both $\delta_a = -1/2 \neq 0$, $\delta_b = 2 \neq 0$ actively contribute!

3. **Reversed order `twoSum threeBit 14 (7 / 2)` (exact $b'$):**
   - $s = 16$, $b' = \texttt{threeBit}(16 - 14) = 2 = 16 - 14$ (exact), $a' = \texttt{threeBit}(14) = 14$, $\delta_b = \texttt{threeBit}(3/2) = 3/2$, $\delta_a = 0$, output `(16, 3 / 2)`. **EXACT.**

4. **Enclosure, `Margin`, `compSum`, `radius`, and active `inflate` perturbations in `rounding_witness`:**
   - Parameters: $u = 1/8$, $\eta = 1/100$, $\kappa = 4/3$, $\tau = 1/40$, $\varepsilon = 32$, $S = (1, 3)$, $W_{01} = W_{10} = 2$, $b = (13/2, -15/2)$, $\tilde{x} = (1, -1)$, $v = (2, 1)$.
   - `Margin`: $(1 - u)^2 \kappa = \frac{49}{64}\cdot\frac{4}{3} = \frac{49}{48} \ge 1$; $(1 - u)\kappa\eta + \eta = \frac{7}{600} + \frac{6}{600} = \frac{13}{600} \le \frac{7}{320} = (1 - u)\tau$ ($13 \cdot 320 = 4160 \le 4200 = 7 \cdot 600$). **HOLDS.**
   - Residual consistency: $(A\tilde{x})_0 = 1(1) + 2(1 - (-1)) = 5 \implies b_0 - (A\tilde{x})_0 = 3/2 = [14, 7/2, -16].\text{sum}$; $(A\tilde{x})_1 = 3(-1) + 2(-1 - 1) = -7 \implies b_1 - (A\tilde{x})_1 = -1/2 = [7/2, 14, -16, -2].\text{sum}$.
   - `compSum`:
     - Row `false` `[14, 7/2, -16]`: $(0,0) \to (14, 0) \to (16, 3/2) \to (0, 3/2) \implies \texttt{threeBit}(3/2) = 3/2$.
     - Row `true` `[7/2, 14, -16, -2]`: $(0,0) \to (7/2, 0) \to (16, 3/2) \to (0, 3/2) \to (-2, 3/2) \implies \texttt{threeBit}(-1/2) = -1/2$.
   - `radius` & double rounding in `inflate`:
     - Row `false` ($n = 3$, `absSum` $= 33.5$): $\frac{3}{8}(9/8)^3 = \frac{2187}{4096} \approx 0.533936$, $M_1 \approx 17.9329$, $\texttt{compBound} \approx 9.621$, $(3/2 + 1/100)/(7/8) \approx 1.7257 \implies \texttt{radius} \approx 11.347 \in (11, 12)$. Thus $\texttt{threeBit}(\texttt{radius}) = 12 \neq \texttt{radius}$. Next $\frac{4}{3}\cdot 12 + \frac{1}{40} = \frac{641}{40} = 16.025 \in [16, 32)$ with $\frac{641}{160} + \frac{1}{2} = \frac{721}{160} \in [4, 5)$, so $\texttt{threeBit}(641/40) = 16 \neq 641/40$. And $16 \le 32 \cdot (Av)_0 = 32 \cdot 4 = 128$.
     - Row `true` ($n = 4$, `absSum` $= 35.5$): $\frac{4}{8}(9/8)^4 = \frac{6561}{8192} \approx 0.800903$, $M_1 \approx 28.504$, $\texttt{compBound} \approx 22.901$, $(1/2 + 1/100)/(7/8) \approx 0.5829 \implies \texttt{radius} \approx 23.484 \in (23, 24)$. Thus $\texttt{threeBit}(\texttt{radius}) = 24 \neq \texttt{radius}$. Next $\frac{4}{3}\cdot 24 + \frac{1}{40} = \frac{1281}{40} = 32.025 \in [32, 64)$ with $\frac{1281}{320} + \frac{1}{2} = \frac{1441}{320} \in [4, 5)$, so $\texttt{threeBit}(1281/40) = 32 \neq 1281/40$. And $32 \le 32 \cdot (Av)_1 = 32 \cdot 1 = 32$ (tight!).
   - Uniform bound: $|3/2| \le \frac{3}{2}\cdot 1$ and $|-1/2| \le \frac{3}{2}\cdot 3$. **ALL EXACT.**

#### B. Revised `M2` Odd/Idempotent Representable-Input Counterexample (`statements.md:104-107`)

Independently verified by explicit construction: define
$$\operatorname{fl}(x) := \begin{cases} 10 & x = 8, \\ -10 & x = -8, \\ 5/2 & x = 2, \\ -5/2 & x = -2, \\ x & \text{otherwise,} \end{cases} \qquad a := 1, \quad b := 7.$$
- `Rounding (1 / 4) 0 fl`: $0 \le 1/4 < 1/2$, $0 \le 0$; at $x = \pm 8$, $|\operatorname{fl}(x) - x| = 2 = \frac{1}{4}|x|$; at $x = \pm 2$, $|\operatorname{fl}(x) - x| = 1/2 = \frac{1}{4}|x|$; elsewhere $0 \le \frac{1}{4}|x|$.
- **Odd:** $\operatorname{fl}(-x) = -\operatorname{fl}(x)$ for all $x \in \mathbb{R}$, and $\operatorname{fl}(0) = 0$.
- **Idempotent:** The modified magnitudes $\{2, 8\}$ and output magnitudes $\{5/2, 10\}$ are disjoint, so $\operatorname{fl}(\operatorname{fl}(x)) = \operatorname{fl}(x)$ for all $x \in \mathbb{R}$.
- **Representable inputs:** $\operatorname{fl}(1) = 1$ and $\operatorname{fl}(7) = 7$.
- **`twoSum fl 1 7` trace:**
  - $s = \operatorname{fl}(1 + 7) = \operatorname{fl}(8) = 10$
  - $b' = \operatorname{fl}(10 - 1) = \operatorname{fl}(9) = 9$
  - $a' = \operatorname{fl}(10 - 9) = \operatorname{fl}(1) = 1$
  - $\delta_b = \operatorname{fl}(7 - 9) = \operatorname{fl}(-2) = -5/2$
  - $\delta_a = \operatorname{fl}(1 - 1) = \operatorname{fl}(0) = 0$
  - $t = \operatorname{fl}(0 + (-5/2)) = \operatorname{fl}(-5/2) = -5/2$
  - $s + t = 10 - 5/2 = 15/2 \neq 8 = 1 + 7$.

*(An equivalent construction with $(a, b) = (4, 2)$ and $\operatorname{fl}(\pm 6) = \pm 7, \operatorname{fl}(\pm 1) = \pm 5/4$ also yields $s + t = 7 - 5/4 = 23/4 \neq 6$.)* Thus Clause 4 of `T2` is **100% TRUE, non-degenerate, and provable**.

---

## Phase 2: Item-by-Item Disposition Verification (`M1`–`M2`, `m1`–`m7`)

| ID | Round 1 Finding | Round 2 Changes Verified | Disposition |
|---|---|---|---|
| **`M1`** | `T2` Clause 1b assumed `fl (s - a) = s - a` (collapsing 6-op `TwoSum` to `FastTwoSum` with `δa = 0`) and sat unused inside `Rounding u η fl`. | Pulled out as standalone Clause 1 of `T2` (`statements.md:72-78`) for arbitrary `fl` with general Knuth cancellation conditions (`b' := fl(s - a)` allowed inexact). Witnessed in `Witness/Barriers.lean:105-119` by 3-digit binary `threeBit` on `(7/2, 14)` where `b' = 12 ≠ 25/2`, `δa = -1/2 ≠ 0`, `δb = 2 ≠ 0`, plus exact-`b'` reversed order `(14, 7/2)`. Scope and ledger updated (`statements.md:22-28`, `Spec/Rounding.lean:14-17, 25, 47-50`). | **RESOLVED** |
| **`M2`** | `T2` Clause 3 (`twoSum fl 1 0`) forced unrepresentable input `fl 1 ≠ 1`. | Replaced (`statements.md:104-107`) with `∃ fl a b, Rounding (1/4) 0 fl ∧ (∀ x, fl (-x) = -fl x) ∧ (∀ x, fl (fl x) = fl x) ∧ fl 0 = 0 ∧ fl a = a ∧ fl b = b ∧ (twoSum fl a b).1 + (twoSum fl a b).2 ≠ a + b`. Independently verified true with odd, idempotent `fl` and representable inputs. | **RESOLVED** |
| **`m1`** | `rounding_witness` used `approx = 0`, constant `v = [1, 1]`, identical positive `terms = [4, 1]`, and `fl` exact inside `inflate`. | Upgraded (`Witness/Barriers.lean:51-214`) to `threeBit` with nonzero `approx = (1, -1)`, non-constant `v = (2, 1)` (making `W` active and tight at `32 ≤ 32`), distinct cancelling lists `[14, 7/2, -16]` and `[7/2, 14, -16, -2]`, and explicit proof that BOTH roundings in `inflate` perturb their inputs on both rows. | **RESOLVED** |
| **`m2`** | `T3` Clause 4 physical guards `0 < hL, 0 < hR` algebraically unused; Clause 5 lacked `0 < h`. | Added `0 < h` to `T3` Clause 5 (`statements.md:133`) and explicitly documented in `statements.md:45-47` that depth positivity guards fix physical meaning. | **RESOLVED** |
| **`m3`** | `T4` scope note should clarify variance results cover unit-CV under `p` and pure IS under `q`/`mixture`, with combined CV+IS unbiasedness only. | Clarified verbatim in `statements.md:34-40`. | **RESOLVED** |
| **`m4`** | `T5` Clause 3 guard `∀ i, 0 < S i` physically appropriate though algebraically unused under total division. | Retained and explicitly documented in `statements.md:45-47` and `Spec/Volume.lean:21`. | **RESOLVED** |
| **`m5`** | Optional witness upgrades for `sddm_witness`, `steepSheet_witness`, `volumeData_witness`. | All three upgraded in `Witness/Barriers.lean`: generalized eigenvector `x = (3, -2)` (`s = 2/3`) and `cheb 1 1, cheb 1 2` in `sddm_witness`; `tiltedSource`, mild-slope (`h/2`), and lake-at-rest (`19/100`) in `steepSheet_witness`; explicit `S = (1, 3)`, symmetric `w = 3`, and `k i j = w i j / S i` in `volumeData_witness`. | **RESOLVED** |
| **`m6`** | `[DecidableEq ι]` in `T1.3` over-scoped; `Type` vs `Type*` convention. | `[DecidableEq ι]` moved locally to `T1.3a` (`statements.md:57`); `Type` convention documented in `statements.md:47`. | **RESOLVED** |
| **`m7`** | Confirm `Mathlib.Basic.Real.Basic` matches pinned Lean/Mathlib v4.36.0 in CI. | Unchanged across all 5 Spec modules under the v4.36.0 pin (`statements.md:12`). External CI `lake build` check (including `ite_eq_left`/`ite_eq_right` used in `Witness/Barriers.lean:166, 171`). Not a spec defect. | **EXTERNAL CI CHECK** |

---

## Clean-Room, Totality & Informational Notes

- **Clean-Room & Trust-Boundary Check:** **PASS.** Zero private project names, local paths, client/watershed identifiers, or unapproved personal names appear in any of the 7 revised files. Only standard public literature citations appear (`Lottes 2023`, `Ogita, Rump and Oishi 2005`, `Ozaki et al. 2007`, `Ogita, Oishi and Ushiro 2001`, `Knuth`, `Delestre et al. 2012`, `Chakroborty, Dhulipala and Shields 2025`, `Stelling 2022`).
- **Totality & Vacuity Check:** **PASS.** Zero `0/0`, `0⁻¹`, or `ℕ`-subtraction traps across all 5 Spec modules, all 5 theorem bundles, and all 5 witnesses.
- **Informational Notes (Non-Blocking, 0 Minors):**
  1. In `T2` Clause 4 (`statements.md:106`), `fl 0 = 0` is implied by both `∀ x, fl (-x) = -fl x` and `Rounding (1 / 4) 0 fl`; keeping it explicit is harmless and reader-friendly.
  2. In `T3` Clause 5 (`statements.md:133`), the newly added `0 < h` is a physical wet-sheet guard (like `0 < hL, 0 < hR` in Clause 4) rather than an algebraic requirement.

---

## Final Recommendation

**`APPROVE`** — All Round 1 Majors (`M1`–`M2`) and actionable Minors (`m1`–`m6`) are cleanly resolved with zero regressions and zero new blockers or majors. The specification surface (`statements.md`, `Spec/*.lean`, `Witness/Barriers.lean`) is ready for `Challenge/` materialization and formal proof development.
