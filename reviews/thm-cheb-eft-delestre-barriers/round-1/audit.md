# Independent Blind Back-Translation & Adversarial Mathematical Audit (Round 1)

> Statement review by Gemini 4 Neon in a fresh context, before proof construction. Local paths and the working label were removed for publication.
> This review describes the original version. See [Round 2](../round-2/audit.md) for the disposition of every finding.

**Target:** `domains/cheb_eft_delestre_barriers`  
**Audited Files (Strict Read-Only Isolation):**
1. `statements.md`
2. `FloodLeanChebEftDelestreBarriers/Spec/Operator.lean`
3. `FloodLeanChebEftDelestreBarriers/Spec/Rounding.lean`
4. `FloodLeanChebEftDelestreBarriers/Spec/Reconstruction.lean`
5. `FloodLeanChebEftDelestreBarriers/Spec/RareEvent.lean`
6. `FloodLeanChebEftDelestreBarriers/Spec/Volume.lean`
7. `FloodLeanChebEftDelestreBarriers/Witness/Barriers.lean`

---

## Executive Summary & Verdict

- **Verdict:** **`REVISE`**
- **Blockers (0):** None. All five theorem bundles (`T1`–`T5`) are mathematically **true** as formally stated, free of Lean `ℝ` division-by-zero totality traps and `ℕ` truncated subtraction traps, non-vacuous (all five have concrete witnesses in `Witness/Barriers.lean`), and pass the clean-room / trust-boundary check.
- **Majors (2):**
  - **`M1` (`statements.md:71-74`, `Spec/Rounding.lean:33-43`):** Clause 1b of `T2` proves exactness of `twoSum` under representability hypotheses that (a) do not use `Rounding u η fl` at all (pure congruence rewriting), and (b) assume `fl (fl (a + b) - a) = fl (a + b) - a`, which forces `δa = 0` and collapses Knuth's 6-operation `TwoSum` onto the degenerate `FastTwoSum` branch instead of exercising Knuth's two-branch error cancellation (`b' = fl(s - a)` allowed inexact).
  - **`M2` (`statements.md:93-94`):** Clause 3 of `T2` — `∃ fl, Rounding (1/4) 0 fl ∧ fl 0 = 0 ∧ (twoSum fl 1 0).1 + (twoSum fl 1 0).2 ≠ 1 + 0` — is a degenerate counterexample: any witness `fl` *must* violate `fl 1 = 1` (because `fl 1 = 1 ∧ fl 0 = 0` forces `twoSum fl 1 0 = (1, 0)`). Thus it only shows `twoSum` fails on an *unrepresentable input* `a = 1`, rather than showing `Rounding u η fl` alone does not make `TwoSum` exact on representable inputs (`fl a = a ∧ fl b = b`).
- **Minors (7):** `m1`–`m7` detailed in Section 5 below (witness coverage/degeneracy in `rounding_witness` and other witnesses, algebraically unused physical domain guards in `T3`/`T5`, scope clarification of `cvis_...` in `T4`, monomorphic `Type` vs `Type*`, and CI verification of the `Mathlib.Basic.Real.Basic` import path under v4.36.0).

---

## 1. Blind Back-Translation (Formal → English Math)

### 1.1 `Spec/Operator.lean` & `T1` (`lottes_fourth_kind_chebyshev_spd_and_gershgorin_bound`)

**Local Definitions (`Spec/Operator.lean`):**
- `cheb (s : ℝ) : ℕ → ℝ` (`lines 36-40`): Recursively defines a sequence of polynomials $q_k(s)$ by
  $$q_0(s) = 1, \quad q_1(s) = 1 - \frac{4}{3}s, \quad q_{k+2}(s) = \frac{2(2k+3)(1 - 2s)\,q_{k+1}(s) - (2k+1)\,q_k(s)}{2k+5}.$$
  Every denominator is $2k+5 \ge 5 > 0$.
- `Sddm (S : ι → ℝ) (W : ι → ι → ℝ) : Prop` (`lines 46-47`): On index set $\iota$, $S_i > 0$ for all $i$, $W_{ij} = W_{ji}$ for all $i,j$, $W_{ij} \ge 0$ for all $i,j$, and $W_{ii} = 0$ for all $i$. This parameterizes a symmetric strictly diagonally dominant M-matrix (SDDM) $A = \operatorname{diag}(S) + L(W)$ with positive row excess $S_i$ and zero-diagonal symmetric nonnegative graph weights $W$.
- `applyA S W v i` (`lines 52-53`): Computes $(Av)_i = S_i v_i + \sum_j W_{ij}(v_i - v_j)$.
- `diagA S W i` (`line 56`): Computes $D_i = S_i + \sum_j W_{ij}$.
- `dot x y` (`line 58`): Standard Euclidean inner product $\langle x, y \rangle = \sum_i x_i y_i$.
- `smoother S W r k` (`lines 62-68`): Defines a vector sequence $u_k \in \mathbb{R}^\iota$ starting from $u_0 = 0$:
  $$u_0 = 0, \qquad (u_1)_i = \frac{2}{3}\frac{r_i}{D_i}, \qquad (u_{k+2})_i = \frac{2(2k+3)\!\left((u_{k+1})_i + \frac{r_i - (A u_{k+1})_i}{D_i}\right) - (2k+1)(u_k)_i}{2k+5}.$$
  This is $k$ steps of Lottes's 4th-kind Chebyshev polynomial smoother $M_k r$ for $A$ preconditioned by its diagonal $D$ with fixed spectral upper bound $\lambda_{\max}(D^{-1}A) \le 2$.

**Theorem `T1` (`statements.md:41-60`):**
1. *(Trigonometric closed form, lines 42-44):* For all $k \in \mathbb{N}$ and $\varphi \in \mathbb{R}$,
   $$(2k+1)\sin\varphi \cdot q_k(\sin^2\varphi) = \sin((2k+1)\varphi).$$
2. *(Strict scalar bracket, lines 45-46):* For all $k \ge 1$ and $s \in (0, 1]$, $|q_k(s)| < 1$, $0 < 1 - q_k(s)$, and $1 - q_k(s) < 2$.
3. *(Operator & smoother properties, lines 47-60):* For every finite type $\iota$ (with decidable equality) and every $S, W$ satisfying `Sddm S W`:
   - **(3a)** Every $D_i > 0$ and $(A e_i)_i = D_i$ (where $e_i = \texttt{Pi.single}\;i\;1$).
   - **(3b)** For every $v \neq 0$, $0 < \langle v, Av \rangle < 2 \sum_i D_i v_i^2$ (strict SPD and strict Gershgorin upper bound $\lambda_{\max}(D^{-1}A) < 2$).
   - **(3c)** For every $k \in \mathbb{N}$, $s \in \mathbb{R}$, and generalized eigenvector $x$ satisfying $Ax = 2s D x$, the residual error satisfies $x - M_k(Ax) = q_k(s)\, x$.
   - **(3d)** $M_k$ is symmetric: $\langle t, M_k r \rangle = \langle M_k t, r \rangle$ for all $k, r, t$.
   - **(3e)** For $k \ge 1$, $M_k$ is strictly positive definite: $r \neq 0 \implies \langle r, M_k r \rangle > 0$.
   - **(3f)** For $k \ge 1$ and $x \neq 0$, $\langle Ax, M_k(Ax) \rangle < 2 \langle x, Ax \rangle$ (together with 3e applied to $r = Ax \neq 0$, this is the energy-norm contraction condition $0 < A^{1/2} M_k A^{1/2} < 2I$).

**Name / Docstring Alignment:** Strong match. `statements.md:19-21` accurately states the scope (fixed bound 2, SPD smoother, energy bound with constant 2, no convergence rate).

---

### 1.2 `Spec/Rounding.lean` & `T2` (`eft_twosum_exact_and_portable_mmatrix_enclosure`)

**Local Definitions (`Spec/Rounding.lean`):**
- `Rounding u η fl` (`lines 30-31`): $0 \le u < 1/2$, $0 \le \eta$, and $|\operatorname{fl}(x) - x| \le u|x| + \eta$ for all $x \in \mathbb{R}$.
- `err a b s` (`line 34`): $(a - (s - (s - a))) + (b - (s - a))$, which in exact real arithmetic simplifies identically to $a + b - s$.
- `twoSum fl a b` (`lines 37-43`): Knuth's 6-operation `TwoSum` where all six arithmetic operations are wrapped in `fl`:
  $s = \operatorname{fl}(a+b)$, $b' = \operatorname{fl}(s-a)$, $a' = \operatorname{fl}(s-b')$, $\delta_b = \operatorname{fl}(b-b')$, $\delta_a = \operatorname{fl}(a-a')$, returning $(s, \operatorname{fl}(\delta_a + \delta_b))$.
- `compStep fl (s, c) p` (`lines 46-47`): Advances a running rounded sum $s' = \operatorname{fl}(s + p)$ and a running rounded correction $c' = \operatorname{fl}(c + \operatorname{err}(s, p, s'))$, using the *exact* residual $\operatorname{err}(s, p, s') = s + p - s'$.
- `compSum fl l` (`lines 49-50`): Folds `compStep fl` over `l` from `(0, 0)` to obtain `(s_n, c_n)` and returns $\operatorname{fl}(s_n + c_n)$.
- `absSum l` (`line 52`): $\sum_{p \in l} |p|$.
- `sumBound u η n M` (`lines 55-56`): $n u (1+u)^n (M + n\eta) + n\eta$.
- `compBound u η l` (`lines 59-60`): $\operatorname{sumBound}(u, \eta, |l|, \operatorname{sumBound}(u, \eta, |l|, \operatorname{absSum}(l)))$.
- `radius u η fl l` (`lines 63-64`): $(|\operatorname{compSum}(\operatorname{fl}, l)| + \eta)/(1 - u) + \operatorname{compBound}(u, \eta, l)$.
- `inflate fl κ τ x` (`line 67`): $\operatorname{fl}(\kappa \cdot \operatorname{fl}(x) + \tau)$.
- `Margin u η κ τ` (`lines 70-71`): $1 \le (1-u)^2 \kappa$ and $(1-u)\kappa\eta + \eta \le (1-u)\tau$.

**Theorem `T2` (`statements.md:66-94`):**
1. For all $u, \eta, \operatorname{fl}$ satisfying `Rounding u η fl`:
   - **(1a, lines 68-70):** For all $a, b$, $\operatorname{fl}(a+b) + \operatorname{err}(a,b,\operatorname{fl}(a+b)) = a+b$ and $|\operatorname{err}(a,b,\operatorname{fl}(a+b))| \le u|a+b| + \eta$.
   - **(1b, lines 71-74):** If $\operatorname{fl}(a) = a$, $\operatorname{fl}(0) = 0$, $\operatorname{fl}(\operatorname{fl}(a+b)-a) = \operatorname{fl}(a+b)-a$, and $\operatorname{fl}(a+b-\operatorname{fl}(a+b)) = a+b-\operatorname{fl}(a+b)$, then `twoSum fl a b = (fl (a + b), a + b - fl (a + b))`.
   - **(1c, lines 75-77):** For every list $l$, $|\operatorname{compSum}(\operatorname{fl}, l) - \sum l| \le u|\sum l| + (1+u)\operatorname{compBound}(u,\eta,l) + \eta$ and $|\sum l| \le \operatorname{radius}(u,\eta,\operatorname{fl},l)$.
   - **(1d, line 78):** If `Margin u η κ τ` and $x \ge 0$, then $x \le \operatorname{inflate}(\operatorname{fl}, \kappa, \tau, x)$.
   - **(1e, lines 79-86):** For any finite SDDM operator $A = \texttt{applyA}\;S\;W$, `Margin u η κ τ`, vectors $b, \tilde{x}, v$, scalar $\varepsilon$, and residual-term lists `terms i` summing to $b_i - (A\tilde{x})_i$: if $\operatorname{inflate}(\operatorname{fl}, \kappa, \tau, \operatorname{radius}(u,\eta,\operatorname{fl},\texttt{terms}\;i)) \le \varepsilon (Av)_i$ for all $i$, then $Ax = b$ has a unique solution $x^*$ and $|\tilde{x}_i - x^*_i| \le \varepsilon v_i$ for all $i$.
2. **(Clause 2, lines 87-92):** Uniform comparison-vector ($v \equiv 1$) exact enclosure: for any finite SDDM $A$, if $|b_i - (A\tilde{x})_i| \le \rho_i \le \varepsilon S_i$ for all $i$, then $Ax = b$ has a unique solution $x^*$ with $\|\tilde{x} - x^*\|_\infty \le \varepsilon$.
3. **(Clause 3, lines 93-94):** There exists $\operatorname{fl}$ satisfying `Rounding (1/4) 0 fl` and $\operatorname{fl}(0) = 0$ such that the two outputs of `twoSum fl 1 0` do not sum to $1 + 0$.

**Name / Docstring Alignment:** Partially strained — see **`M1`** and **`M2`** below. (The `statements.md` limits section and `Spec/Rounding.lean` ledger are commendably candid about exact `err` and not proving Knuth's binary theorem, but Clauses 1b and 3 still have substantive spec weaknesses.)

---

### 1.3 `Spec/Reconstruction.lean` & `T3` (`delestre_steep_slope_hydrostatic_stall_vs_tilted_drive`)

**Local Definitions (`Spec/Reconstruction.lean`):**
- `recon z h zs` (`line 30`): $\max(0, z + h - z_s)$, the nonnegatively clipped reconstructed depth above face bed $z_s$.
- `hydroSource g dx zL hL zR hR` (`lines 34-35`): $\frac{g}{2\,\Delta x}\left((h_L^*)^2 - (h_R^*)^2\right)$ where $z_s = \max(z_L, z_R)$ and $h_{L,R}^* = \operatorname{recon}(z_{L,R}, h_{L,R}, z_s)$.
- `slopeSource g dx h dz` (`line 38`): $g h \,\Delta z / \Delta x$.
- `tiltedSource g dx hf zL hL zR hR` (`lines 41-42`): $g h_f ((z_L + h_L) - (z_R + h_R)) / \Delta x$.
- `SteepSheet g dx zL hL zR hR` (`lines 45-46`): $g > 0$, $\Delta x > 0$, $h_L > 0$, $h_R > 0$, and $h_R \le z_L - z_R$.

**Theorem `T3` (`statements.md:100-121`):**
1. *(Delestre stall, lines 101-103):* Under `SteepSheet g dx zL hL zR hR`, $h_L^* = h_L$, $h_R^* = 0$, and `hydroSource` $= g h_L^2 / (2\,\Delta x)$ (independent of the bed step $z_L - z_R$!).
2. *(Uniform-depth amplification & drag equilibrium, lines 104-114):* Under `SteepSheet g dx zL h zR h`:
   - `hydroSource > 0`;
   - `slopeSource` $= \frac{2(z_L - z_R)}{h} \cdot \texttt{hydroSource}$;
   - for any $K$ with $Kh < 2(z_L - z_R)$, $K \cdot \texttt{hydroSource} < \texttt{slopeSource}$;
   - under quadratic drag $c v_H^2 = \texttt{hydroSource}$ and $c v_S^2 = \texttt{slopeSource}$ ($c > 0$, $v_H, v_S \ge 0$), any $K \ge 0$ with $K^2 h \le 2(z_L - z_R)$ satisfies $K v_H \le v_S$;
   - `tiltedSource g dx h zL h zR h = slopeSource g dx h (zL - zR)`.
3. *(Mild-slope regime, lines 115-117):* For $\Delta x > 0$, $h > 0$, $0 \le z_L - z_R \le h$, `hydroSource` $= \texttt{slopeSource} - \frac{g(z_L - z_R)^2}{2\,\Delta x}$.
4. *(Wet lake-at-rest, lines 118-119):* For $\Delta x > 0$, $h_L, h_R > 0$, $z_L + h_L = z_R + h_R$, both `tiltedSource = 0` and `hydroSource = 0`.
5. *(Positive uniform-sheet tilted drive, lines 120-121):* For $g, \Delta x, h_f > 0$ and $z_R < z_L$, `tiltedSource g dx hf zL h zR h > 0`.

**Name / Docstring Alignment:** Accurate; `Spec/Reconstruction.lean:18` properly discloses the skipped wet-dry shoreline branch for `tiltedSource`.

---

### 1.4 `Spec/RareEvent.lean` & `T4` (`cvis_rare_event_unbiased_and_linear_cv_collapse`)

**Local Definitions (`Spec/RareEvent.lean`):**
- `Binary Y` (`line 33`): $\forall \omega,\, Y(\omega) \in \{0, 1\}$.
- `exceed depth threshold ω` (`lines 36-37`): $\mathbf{1}_{\text{depth}(\omega) \ge \text{threshold}}$.
- `weighted p q f ω` (`line 40`): $(p(\omega)/q(\omega)) f(\omega)$.
- `Law p` (`line 44`): $\forall \omega,\, p(\omega) > 0$ and $\sum_\omega p(\omega) = 1$.
- `RareEvent p q Y X` (`line 47`): `Law p ∧ Law q ∧ Binary Y ∧ Binary X`.
- `mean p f` (`line 49`): $\mathbb{E}_p[f] = \sum_\omega p(\omega) f(\omega)$.
- `variance p f` (`line 51`): $\operatorname{Var}_p(f) = \sum_\omega p(\omega)(f(\omega) - \mathbb{E}_p[f])^2$.
- `mixture p X ε ω` (`lines 54-55`): $m_\varepsilon(\omega) = (1 - \varepsilon)\frac{p(\omega) X(\omega)}{\mathbb{E}_p[X]} + \varepsilon p(\omega)$.

**Theorem `T4` (`statements.md:127-154`):**
1. For any finite space $\Omega$ and `RareEvent p q Y X`:
   - **(1a, line 129):** Exact IS unbiasedness: $\mathbb{E}_q[(p/q)Y] = \mathbb{E}_p[Y]$.
   - **(1b, line 130):** Exact CV+IS unbiasedness for any $\alpha \in \mathbb{R}$: $\mathbb{E}_q[(p/q)(Y - \alpha X)] + \alpha \mathbb{E}_p[X] = \mathbb{E}_p[Y]$.
   - **(1c, line 131):** $\operatorname{Var}_q((p/q)Y) \ge 0$.
   - **(1d, lines 132-133):** Exact variance reduction identity: $\operatorname{Var}_p(Y) - \operatorname{Var}_q((p/q)Y) = \sum_\omega p(\omega)(1 - p(\omega)/q(\omega)) Y(\omega)$.
   - **(1e, lines 134-136):** If $p(\omega) \le q(\omega)$ whenever $Y(\omega) = 1$, then $\operatorname{Var}_q((p/q)Y) \le \operatorname{Var}_p(Y)$, with strict inequality if $\exists \omega$ with $Y(\omega) = 1$ and $p(\omega) < q(\omega)$.
   - **(1f, lines 137-139):** If $\mathbb{E}_p[X] = \mathbb{E}_p[Y]$, then $\operatorname{Var}_p(Y) < \operatorname{Var}_p(Y - X) \iff 2\,\mathbb{E}_p[YX] < \mathbb{E}_p[Y](1 + \mathbb{E}_p[Y])$.
   - **(1g, lines 140-144):** For $0 < \varepsilon \le 1$ and $\mathbb{E}_p[X] > 0$, $m_\varepsilon = \texttt{mixture}\;p\;X\;\varepsilon$ is a valid `Law`, and
     $$\mathbb{E}_{m_\varepsilon}\!\left[\left(\frac{p}{m_\varepsilon} Y\right)^2\right] = \frac{\mathbb{E}_p[YX]}{(1-\varepsilon)/\mathbb{E}_p[X] + \varepsilon} + \frac{\mathbb{E}_p[Y(1-X)]}{\varepsilon}.$$
2. **(Clause 2, lines 145-154):** Concrete 4-state counterexample ($p = [1, 3, 3, 393]/400$, $q \equiv 1/4$, $Y = \mathbf{1}_{[3/2, 5/4, 3/4, 0] \ge 1} = [1,1,0,0]$, $X = \mathbf{1}_{[5/4, 3/4, 3/2, 0] \ge 1} = [1,0,1,0]$) establishing `RareEvent`, $\mathbb{E}_p[Y] = \mathbb{E}_p[X] = 1/100$, $\operatorname{Var}_p(Y) = 99/10000$, $\operatorname{Var}_p(Y - X) = 3/200 > \operatorname{Var}_p(Y)$, $\operatorname{Var}_q((p/q)Y) = 3/20000$, and $\operatorname{Var}_p(Y) < \operatorname{Var}_{m_{1/2}}((p/m_{1/2})Y)$.

**Name / Docstring Alignment:** Good, with one minor nuance (`m3`): variance analysis covers plain CV (1f) and pure IS (1d, 1e, 1g), while combined CV+IS is covered for unbiasedness only (1b).

---

### 1.5 `Spec/Volume.lean` & `T5` (`stelling_vce_single_solve_positivity_and_conservation`)

**Local Definitions (`Spec/Volume.lean`):**
- `VolumeData k dt Vold qin` (`lines 36-37`): $k_{ij} \ge 0$ for all $i,j$, $\Delta t > 0$, $V^{\text{old}}_i \ge 0$, $q^{\text{in}}_i \ge 0$ for all $i$.
- `exchange k V i` (`lines 42-43`): Net outflow rate $\sum_j (k_{ij} V_i - k_{ji} V_j)$.
- `Step k dt Vold qin V` (`lines 46-47`): Implicit volume equation $\forall i,\, V_i + \Delta t \cdot \operatorname{exchange}(k, V, i) = V^{\text{old}}_i + \Delta t \cdot q^{\text{in}}_i$.
- `explicitStep k dt Vold qin i` (`lines 50-51`): $V^{\text{old}}_i + \Delta t \cdot q^{\text{in}}_i - \Delta t \cdot \operatorname{exchange}(k, V^{\text{old}}, i)$.

**Theorem `T5` (`statements.md:160-176`):**
1. *(Existence, uniqueness, conservation, unconditional positivity, lines 161-166):* Under `VolumeData k dt Vold qin` on any finite type $C$, there exists a unique $V : C \to \mathbb{R}$ satisfying `Step k dt Vold qin V`, with $\sum_i V_i = \sum_i (V^{\text{old}}_i + \Delta t\, q^{\text{in}}_i)$ and $\forall i,\, 0 \le V_i$.
2. *(Symmetric-rate Laplacian form, lines 167-168):* If $c_{ij} = c_{ji}$, then $\operatorname{exchange}(c, V, i) = \sum_j c_{ij}(V_i - V_j)$.
3. *(Area-weighted stage/depth form, lines 169-171):* If $S_i > 0$ and $w_{ij} = w_{ji}$, then $\operatorname{exchange}((i,j) \mapsto w_{ij}/S_i, V, i) = \sum_j w_{ij}(V_i/S_i - V_j/S_j)$.
4. *(2-cell implicit vs explicit contrast, lines 172-176):* On `Bool` with symmetric unit off-diagonal rates, $\Delta t = 2$, $V^{\text{old}} = (1, 0)$, $q^{\text{in}} = 0$, the implicit solution is $V = (3/5, 2/5) \ge 0$ whereas `explicitStep ... false = -1 < 0`.

**Name / Docstring Alignment:** Exact match.

---

## 2. Mathematical Truth, Edge-Case & Counterexample Hunt (`T1`–`T5`)

Every single theorem clause was independently verified for mathematical truth, edge cases (`Empty`, zero vectors, boundary parameters, asymmetry, disconnected components), Lean `ℝ` totality (`0/0 = 0`, `0⁻¹ = 0`), and `ℕ` truncated subtraction.

### `T1` (`Operator.lean`) — **ALL CLAUSES TRUE**
- **Clause 1:** Base $k=0$ gives $\sin\varphi = \sin\varphi$; $k=1$ gives $3\sin\varphi(1 - \frac{4}{3}\sin^2\varphi) = \sin(3\varphi)$; inductive step uses $2\cos(2\varphi)\sin((2k+3)\varphi) - \sin((2k+1)\varphi) = \sin((2k+5)\varphi)$. Valid for all $\varphi \in \mathbb{R}$, including $\sin\varphi = 0$.
- **Clause 2:** For $s \in (0, 1]$, choose $\varphi \in (0, \pi/2]$ with $\sin\varphi = \sqrt{s} > 0$, so $|\cos\varphi| < 1$. By induction on $n \ge 2$, $|\sin(n\varphi)| < n\sin\varphi$ strictly ($|\sin 2\varphi| = 2\sin\varphi|\cos\varphi| < 2\sin\varphi$; $|\sin((n+1)\varphi)| \le |\sin(n\varphi)| + \sin\varphi < (n+1)\sin\varphi$). For $n = 2k+1 \ge 3$ ($k \ge 1$), $|q_k(s)| < 1$ strictly, hence $0 < 1 - q_k(s) < 2$.
- **Clause 3 (`ι = Empty`, `v = 0`, strict `<`):**
  - If `ι = Empty`, `∀ i` is vacuous and `v ≠ 0` is false (unique map `Empty → ℝ` is `0`), so all sub-clauses hold vacuously.
  - **(3a):** $D_i = S_i + \sum_j W_{ij} \ge S_i > 0$; $W_{ii} = 0$ ensures $(Ae_i)_i = S_i + \sum_{j \neq i} W_{ij} = D_i$.
  - **(3b):** $\langle v, Av \rangle = \sum_i S_i v_i^2 + \frac{1}{2}\sum_{i,j} W_{ij}(v_i - v_j)^2 > 0$ for $v \neq 0$, and $2\sum_i D_i v_i^2 - \langle v, Av \rangle = \sum_i S_i v_i^2 + \frac{1}{2}\sum_{i,j} W_{ij}(v_i + v_j)^2 > 0$ strictly (since $S_i > 0$ everywhere and $v \neq 0$).
  - **(3c):** Induction on $k$ using $2(2k+3) - (2k+1) = 2k+5$, linearity of `applyA`, and $D_i > 0$ gives $x - u_k = q_k(s)x$.
  - **(3d–3f):** With $\tilde{A} = D^{-1/2} A D^{-1/2}$ symmetric, all eigenvalues $\lambda_j = 2s_j$ of $\tilde{A}$ lie strictly in $(0, 2)$ by 3b, so $s_j \in (0, 1)$. By 3c, $D^{1/2} M_k D^{1/2}$ shares the eigenbasis of $\tilde{A}$ with eigenvalues $(1 - q_k(s_j)) / (2s_j) > 0$ (for $k \ge 1$). Thus $M_k$ is symmetric (3d), SPD for $k \ge 1$ (3e), and $\langle Ax, M_k(Ax)\rangle = \sum_j \lambda_j(1 - q_k(s_j))c_j^2 < 2\sum_j \lambda_j c_j^2 = 2\langle x, Ax\rangle$ for $x \neq 0, k \ge 1$ (3f).
- **Totality / `ℕ` traps:** None ($2k+5 \ge 5 > 0$; $D_i > 0$; no `ℕ` subtraction).

### `T2` (`Rounding.lean`) — **ALL CLAUSES TRUE** (with Majors `M1`, `M2`)
- **Clause 1a:** `err a b s = a + b - s` identically; bound follows directly from `Rounding`.
- **Clause 1b:** Pure rewriting using the four hypotheses (`b' = s - a`, `a' = a`, `δa = 0`, `δb = a + b - s`, `fl(δa + δb) = a + b - s`). True, but see **`M1`**.
- **Clause 1c:** Induction gives $|s_k| \le (1+u)^k(\sum_{j \le k}|p_j| + k\eta)$, hence $\sum_{k=1}^n |e_k| \le \operatorname{sumBound}(u,\eta,n,\operatorname{absSum}(l))$. Applying the same lemma to the plain rounded sum $c_n$ of $[e_1,\dots,e_n]$ gives $|\delta| = |c_n - E| \le \operatorname{compBound}(u,\eta,l)$ where $s_n + E = \sum l$. Setting $x = \sum l + \delta$ yields both $|\operatorname{fl}(x) - \sum l| \le u|\sum l| + (1+u)|\delta| + \eta$ and $(1-u)|x| \le |\operatorname{fl}(x)| + \eta \implies |\sum l| \le |x| + |\delta| \le \operatorname{radius}(u,\eta,\operatorname{fl},l)$. Edge case $l = []$ holds ($|\operatorname{fl}(0)| \le \eta$).
- **Clause 1d:** From `Margin` and $1 - u > 0$: $\kappa \ge (1-u)^{-2} > 0$ and $\tau \ge \kappa\eta$. For $x \ge 0$, $y = \kappa \operatorname{fl}(x) + \tau \ge \kappa(1-u)x + (\tau - \kappa\eta) \ge 0$, hence $\operatorname{fl}(y) \ge (1-u)y - \eta \ge (1-u)^2\kappa x + ((1-u)\tau - (1-u)\kappa\eta - \eta) \ge x$.
- **Clause 1e & Clause 2 (`ι = Empty`, `v_i ≤ 0`, `ε ≤ 0`, `S_i ≤ 0`):**
  - $S_i > 0$ is guaranteed by `Sddm`.
  - No division by $v_i$ or $S_i$ occurs.
  - Because `radius ≥ 0` and `x ≤ inflate fl κ τ x`, the hypothesis yields $0 \le |b_i - (A\tilde{x})_i| \le \varepsilon (Av)_i = (A(\varepsilon v))_i$ for all $i$.
  - $A$ is inverse-positive ($Az \ge 0 \implies z \ge 0$, proved via minimum coordinate of $z$) and bijective on the finite-dimensional space $\iota \to \mathbb{R}$ (including `ι = Empty`).
  - Applying inverse-positivity to $\varepsilon v \pm (\tilde{x} - x^*)$ gives $|\tilde{x}_i - x^*_i| \le \varepsilon v_i$ automatically — *without* needing separate assumptions $0 \le \varepsilon$ or $0 \le v_i$ (if $\varepsilon v_i < 0$ at some $i$, the hypothesis $0 \le (A(\varepsilon v))_j$ cannot hold).
  - Clause 2 is the $v \equiv 1$ specialization since $(A\mathbf{1})_i = S_i$.
- **Clause 3:** Witnessed e.g. by $\operatorname{fl}(x) = \frac{5}{4}x$ (gives $s + \operatorname{err} = 505/1024 \neq 1$) or $\operatorname{fl}(x) = \text{if } x = 1 \text{ then } 5/4 \text{ else } x$ (gives $3/4 \neq 1$). True, but see **`M2`**.
- **Totality / `ℕ` traps:** None ($1 - u > 1/2 > 0$; no `ℕ` subtraction).

### `T3` (`Reconstruction.lean`) — **ALL CLAUSES TRUE**
- **Clause 1:** $0 < h_R \le z_L - z_R \implies \max(z_L, z_R) = z_L$, $h_L^* = h_L$, $h_R^* = 0$, `hydroSource` $= g h_L^2 / (2\,\Delta x)$.
- **Clause 2:** Direct algebra using $g, \Delta x, h, c > 0$ and $v_H, v_S, K \ge 0$.
- **Clause 3:** $0 \le z_L - z_R \le h \implies h_L^* = h$, $h_R^* = h - (z_L - z_R)$, $h^2 - (h - \Delta z)^2 = 2h\Delta z - \Delta z^2$.
- **Clause 4:** $z_L + h_L = z_R + h_R \implies h_L^* = h_R^*$ and $(z_L + h_L) - (z_R + h_R) = 0$.
- **Clause 5:** `tiltedSource g dx hf zL h zR h = g * hf * (zL - zR) / dx > 0`.
- **Totality / `ℕ` traps:** None ($0 < \Delta x$ in all clauses; $0 < h$ where divided by $h$).

### `T4` (`RareEvent.lean`) — **ALL CLAUSES TRUE**
- **Edge case `Ω = Empty`:** Impossible under `Law p` since $\sum_{\omega:\text{Empty}} p(\omega) = 0 \neq 1$.
- **Clauses 1a–1e:** Standard finite-sum algebra using $q(\omega) > 0$, $\sum p = \sum q = 1$, and $Y(\omega)^2 = Y(\omega)$.
- **Clause 1f:** With $\mu = \mathbb{E}_p[Y] = \mathbb{E}_p[X]$, $\operatorname{Var}_p(Y) = \mu - \mu^2$ and $\operatorname{Var}_p(Y - X) = \mathbb{E}_p[(Y - X)^2] = 2\mu - 2\mathbb{E}_p[YX]$, so $\operatorname{Var}_p(Y) < \operatorname{Var}_p(Y - X) \iff 2\mathbb{E}_p[YX] < \mu(1+\mu)$. Checked boundary cases $\mu = 0$ and $\mu = 1$ (both sides False).
- **Clause 1g:** $m_\varepsilon(\omega) \ge \varepsilon p(\omega) > 0$, $\sum m_\varepsilon = (1-\varepsilon) + \varepsilon = 1$, and splitting by $X(\omega) \in \{0, 1\}$ yields the exact second-moment formula with strictly positive denominators $(1-\varepsilon)/\mathbb{E}_p[X] + \varepsilon \ge \varepsilon > 0$.
- **Clause 2 (Exact Arithmetic Audit):**
  - $\sum p = (1 + 3 + 3 + 393)/400 = 1$, $Y = [1, 1, 0, 0]$, $X = [1, 0, 1, 0]$.
  - $\mathbb{E}_p[Y] = \mathbb{E}_p[X] = 4/400 = 1/100$.
  - $\operatorname{Var}_p(Y) = (1/100)(99/100) = 99/10000$.
  - $\operatorname{Var}_p(Y - X) = (3/400) + (3/400) = 6/400 = 3/200 = 150/10000 > 99/10000$.
  - $\operatorname{Var}_q((p/q)Y) = \frac{1}{4}\!\left((1/100)^2 + (3/100)^2\right) - (1/100)^2 = \frac{10}{40000} - \frac{1}{10000} = \frac{3}{20000}$.
  - For $m_{1/2}$: $\mathbb{E}_{m_{1/2}}[((p/m_{1/2})Y)^2] = \frac{1/400}{50 + 1/2} + \frac{3/400}{1/2} = \frac{1}{20200} + \frac{3}{200}$, so $\operatorname{Var}_{m_{1/2}} = \frac{1}{20200} + \frac{149}{10000} > \frac{99}{10000} = \operatorname{Var}_p(Y)$. All arithmetic exact!
- **Totality / `ℕ` traps:** None.

### `T5` (`Volume.lean`) — **ALL CLAUSES TRUE**
- **Clause 1 (`C = Empty`, `k i i ≠ 0`, asymmetric rates, disconnected components):**
  - Diagonal rates $k_{ii}$ cancel identically in $k_{ii}V_i - k_{ii}V_i = 0$.
  - The linear operator $M(V)_i = V_i + \Delta t \sum_j (k_{ij}V_i - k_{ji}V_j)$ satisfies $\sum_i |M(z)_i| \ge \sum_i |z_i|$ (strict column diagonal dominance with column sums identically $1$), so $M$ is injective on finite-dimensional $C \to \mathbb{R}$, hence bijective (unique solution $V$, vacuously true on `C = Empty`).
  - Mass conservation: $\sum_i \operatorname{exchange}(k, V, i) = 0$ by `Finset.sum_comm`.
  - Unconditional positivity: Summing $M(V)_i = b_i \ge 0$ over $N = \{i \mid V_i < 0\}$, internal fluxes on $N \times N$ cancel and cross-fluxes $(i \in N, j \notin N)$ satisfy $k_{ij}V_i - k_{ji}V_j \le 0$, giving $0 \le \sum_{i \in N} b_i \le \sum_{i \in N} V_i$, forcing $N = \emptyset$. Works for arbitrary asymmetric rates and disconnected graphs.
- **Clauses 2 & 3:** Direct algebraic rewrites.
- **Clause 4 (Exact Arithmetic Audit):** $V_{\text{false}} = 3/5$, $V_{\text{true}} = 2/5$, $\Delta t = 2$:
  - $3/5 + 2(3/5 - 2/5) = 1 = V^{\text{old}}_{\text{false}}$;
  - $2/5 + 2(2/5 - 3/5) = 0 = V^{\text{old}}_{\text{true}}$;
  - $\texttt{explicitStep}\;c\;2\;V^{\text{old}}\;0\;\texttt{false} = 1 - 2(1 - 0) = -1$. Exact!
- **Totality / `ℕ` traps:** None ($S_i > 0$ guarded in Clause 3; no `ℕ` subtraction).

---

## 3. Non-Vacuity & Witness Quality Audit (`Witness/Barriers.lean`)

All five theorems in `Witness/Barriers.lean` have verified arithmetic and establish non-vacuity of their respective specification predicates:

| Witness | File & Lines | Non-Vacuity | Quality Assessment |
|---|---|---|---|
| `sddm_witness` | `Witness/Barriers.lean:23-41` | Pass | Good 2-cell unequal-diagonal coupled system (`S = [1, 3]`, `W = 2`, `v = [1, -1]`, non-proportional `k=1,2` smoother steps). Minor: `Bool` only, no generalized-eigenvector witness for `T1.3c`. |
| `rounding_witness` | `Witness/Barriers.lean:46-82` | Pass | **Weak regime coverage (`m1`):** `approx = 0` and `v = [1, 1]` collapse `applyA S W v i = S i` (eliminating `W` from the enclosure test, reducing `T2.1e` to `T2.2`), `terms i = [4, 1]` is identical and sign-uniform on both rows, and `fl x = if x = 5 then 4 else x` is exact at every rounding inside `inflate`. |
| `steepSheet_witness` | `Witness/Barriers.lean:87-99` | Pass | Good physically realistic steep-sheet example (1 cm on 18% slope, 36× force / 6× velocity ratio). Minor: uniform `hL = hR`, omits `tiltedSource`, mild-slope (`T3.3`), and lake-at-rest (`T3.4`). |
| `rareEvent_witness` | `Witness/Barriers.lean:104-132` | Pass | Strong 4-state witness (`p ≠ q`, partial overlap `Y ≠ X`, strict dominance on `{Y=1}`, CV-helpful regime complementing `T4.2`'s CV-harmful example). Minor: omits `mixture` (covered in `T4.2`). |
| `volumeData_witness` | `Witness/Barriers.lean:136-148` | Pass | Strong asymmetric 2-cell witness (`k_01 = 3 ≠ 1 = k_10`, dry cell `Vold_1 = 0`, positive inflow `qin_1 = 1/2`, `V = [14/9, 31/9]`, `explicitStep_0 = -20 < 0`). Minor: 2-cell only, omits `T5.3` area-weighted form. |

---

## 4. Clean-Room & Trust-Boundary Check

- **Result:** **PASS**
- Inspected every line of all seven files. Zero private/internal project names, zero client or watershed names, zero local paths/usernames, and zero unapproved personal names appear anywhere in code, comments, or docstrings. Only standard public literature attributions appear (`Lottes 2023`, `Ogita, Rump and Oishi 2005`, `Knuth`, `Delestre et al. 2012`, `Chakroborty, Dhulipala and Shields 2025`, `Stelling 2022`).

---

## 5. Detailed Findings Ledger

### Blockers
None.

### Majors

- **`M1` — `T2` Clause 1b collapses Knuth's `TwoSum` onto the degenerate `δa = 0` (`FastTwoSum`) branch (`statements.md:71-74`, `Spec/Rounding.lean:33-43`):**
  - Clause 1b assumes `fl a = a`, `fl 0 = 0`, `fl (fl (a + b) - a) = fl (a + b) - a`, and `fl (a + b - fl (a + b)) = a + b - fl (a + b)`.
  - Under these hypotheses, `Rounding u η fl` is never used, `b' = s - a` is exact, `a' = a`, `δa = 0`, and `δb = a + b - s` is directly assumed representable. This bypasses the entire two-branch compensation (`δa = a - a'` absorbing the rounding error in `b' = fl(s - a)`) that distinguishes Knuth's 6-operation `TwoSum` from 3-operation `FastTwoSum`.
  - **Recommended fix:** Replace the four hypotheses of Clause 1b with the general Knuth-mechanism exactness conditions (setting `s := fl (a + b)` and `b' := fl (s - a)` without assuming `b' = s - a`):
    1. `fl (s - b') = s - b'`,
    2. `fl (b - b') = b - b'`,
    3. `fl (a - (s - b')) = a - (s - b')`,
    4. `fl (a + b - s) = a + b - s`.
    Then `(a - (s - b')) + (b - b') = a + b - s` cancels `b'` identically even when `b' ≠ s - a`, genuinely exercising both `δa` and `δb` (and strictly generalizing the current Clause 1b).

- **`M2` — `T2` Clause 3 negative counterexample relies on an unrepresentable input `fl 1 ≠ 1` (`statements.md:93-94`):**
  - Clause 3 states: `∃ fl : ℝ → ℝ, Rounding (1 / 4) 0 fl ∧ fl 0 = 0 ∧ (twoSum fl 1 0).1 + (twoSum fl 1 0).2 ≠ 1 + 0`.
  - If `fl 1 = 1` and `fl 0 = 0`, then `twoSum fl 1 0 = (1, 0)` always holds. Therefore, *every* witness to Clause 3 must have `fl 1 ≠ 1` — meaning the input `a = 1` is not even representable in the floating-point format! Showing that `TwoSum(1, 0)` fails when `1` itself cannot be represented does not faithfully demonstrate that the symmetric error bound `Rounding u η fl` alone fails to make Knuth's `TwoSum` exact on floating-point inputs.
  - **Recommended fix:** Require representable inputs `fl a = a ∧ fl b = b ∧ fl 0 = 0` (and optionally oddness/idempotence), e.g.:
    `∃ fl : ℝ → ℝ, Rounding (1 / 4) 0 fl ∧ fl 0 = 0 ∧ fl 4 = 4 ∧ fl 2 = 2 ∧ (twoSum fl 4 2).1 + (twoSum fl 4 2).2 ≠ 4 + 2`
    (witnessed by `fl x = if |x| = 6 then 7/6 * x else if |x| = 1 then 5/4 * x else x`, which is odd, idempotent, satisfies `Rounding (1/4) 0 fl`, fixes `0, 2, 4`, and yields `twoSum fl 4 2 = (7, -5/4)` with `7 - 5/4 = 23/4 ≠ 6`).

### Minors

- **`m1` (`Witness/Barriers.lean:46-82`):** Strengthen `rounding_witness` to use a nonzero `approx`, a non-constant comparison vector `v` (e.g. `v false ≠ v true` so `W` actively enters `applyA S W v`), a residual list with mixed signs/cancellation, and a rounding map `fl` that genuinely perturbs intermediate values inside `inflate`.
- **`m2` (`statements.md:118-121`):** In `T3` Clause 4, `0 < dx`, `0 < hL`, `0 < hR` are physically appropriate wet-cell guards though algebraically unused; in `T3` Clause 5, `h` has no `0 < h` guard and cancels out of `tiltedSource` (acceptable, since `hf > 0` carries positivity, but adding `0 < h` matches the physical sheet-flow framing).
- **`m3` (`statements.md:127-154`):** In `T4` (`cvis_rare_event_unbiased_and_linear_cv_collapse`), note in `statements.md:31-34` that the variance results cover plain unit-coefficient CV (`p`, Clause 1f) and pure IS (`q` / `mixture`, Clauses 1d, 1e, 1g), whereas combined CV+IS is analyzed for unbiasedness only (Clause 1b).
- **`m4` (`statements.md:169-171`):** In `T5` Clause 3, `∀ i, 0 < S i` is a physically appropriate area guard though algebraically unused under Lean's total division.
- **`m5` (`Witness/Barriers.lean:23-41, 87-99, 136-148`):** Optional witness coverage upgrades: include a generalized eigenvector in `sddm_witness` (for `T1.3c`), `tiltedSource`/mild-slope/lake-at-rest values in `steepSheet_witness` (for `T3.3–5`), and an area-weighted `w i j / S i` check in `volumeData_witness` (for `T5.3`).
- **`m6` (`statements.md:47, 79, 87, 128, 161`):** Finite index types `ι`, `Ω`, `C` are fixed in `Type` (`Type 0`) rather than `Type*`, and `[DecidableEq ι]` in `T1` Clause 3 is scoped over all six sub-clauses even though only `3a` (`Pi.single`) requires it.
- **`m7` (`Spec/Operator.lean:3`, `Spec/Rounding.lean:3`, `Spec/Reconstruction.lean:3`, `Spec/RareEvent.lean:3`, `Spec/Volume.lean:3`):** All five spec modules import `Mathlib.Basic.Real.Basic` (under Lean/Mathlib v4.36.0); confirm this path matches the pinned v4.36.0 Mathlib in CI (likely already verified since `Witness/Barriers.lean` has complete proof scripts).
