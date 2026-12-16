# Eliminating the Side-Orifice Crown Transition Discontinuity in EPA SWMM 5.2.4: Analytical Root Cause, Linear Fade-Out Blend, Machine-Checked Lean 4 Proof, and Empirical Verification

**Prepared by:** William M. Katzenmeyer, P.E., C.F.M. (`ORCID: 0009-0009-3288-8204`, CLB Engineering Corporation, `@gpt-cmdr`)  
**Status Banner (`MAINTAINER-ATTRIBUTION-HOLD`):** **Review draft circulated for maintainer review; strictly held from external journal or preprint submission (hold off on submitting anywhere, including arXiv, or publishing release PDFs / minting DOIs until alignment with the OpenSWMM Engine maintainer (`@cbuahin`) on attribution of `#244`/`#245` engine-side review findings and co-author consent).**  
**Credited contribution:** the $0.25\,D$ linear fade-out blend analysed in this note was proposed by Caleb Buahin (`@cbuahin`, maintainer of OpenSWMM Engine, developed by HydroCouple) in a comment on `USEPA/Stormwater-Management-Model#248`. This draft does **not** assume his co-authorship, endorsement, or agreement to any venue. Author list, author order, attribution of `#244`/`#245` engine-side review findings, and acknowledgment wording are all open until he has reviewed the draft and given his consent.  
**Document Type:** Technical Note, review draft circulated for maintainer review. Strictly held under `MAINTAINER-ATTRIBUTION-HOLD` (hold off on submitting anywhere, including arXiv, or publishing release PDFs / minting DOIs until alignment with `@cbuahin` and co-author consent). Venues under discussion after hold release: *Environmental Modelling & Software* (Technical Note), *Journal of Hydraulic Engineering* (Technical Note), or an arXiv preprint first.  
**Verification status:** `KERNEL-VERIFIED (EXACT ARITHMETIC)` for the no-flap-gate side-orifice rating. Claim-ladder rungs: `L1` Model-Proved (13 frozen `T12` Lean 4 theorems) and `L2` Oracle-Tested (differential and finite-difference tests on compiled EPA SWMM 5.2.4, plus post-merge `L2` verification on OpenSWMM Engine, developed by HydroCouple, at `swmm6_rel @ b0d6bb6e`). Flap-gate behavior is `L2`-only and outside the Lean model. See Section 4.3 and `CLAIM_MAP.md`.  
**Review package:** `REVIEW_GUIDE.md` in this directory (human review and coding-agent replay instructions).

---

## Plain-Language Executive Summary

**What happens in the model:** In EPA SWMM 5.2.4, when water behind a side orifice rises past the top (crown) of the opening while the downstream side is partially submerged, the calculated flow can suddenly jump upward—or worse, suddenly **drop** even though the upstream water level is still rising. At moderate tailwater (halfway up the opening), flow jumps upward by up to +18.3%. At high tailwater, the largest absolute flow drop is −23.4% (and −18.9% at the tailwater level in EPA Issue `#248`), while the relative drop approaches −100% as tailwater nears the crown (Section 2.2).

**Why it happens:** Below the crown, SWMM treats the side orifice as a submerged weir and applies a tailwater reduction factor. The instant upstream water crosses the crown, SWMM switches abruptly to an orifice equation matched to the weir equation only under *free-flow* (dry-downstream) conditions, so the two formulas disagree whenever tailwater sits between the crest and the crown.

**What practitioners should check and what fixes it:** Whenever a SWMM model includes a side orifice that operates under partial downstream submergence, inspect its outflow rating curve as upstream water crosses the opening crown for a sudden jump or drop (see Sections 3.2 and 5 for limits and interpretation). Following a fix proposed by OpenSWMM Engine maintainer Caleb Buahin (matching HEC-RAS's 1.0–1.25 gated transition band), linearly fading out the mismatch over a 0.25-opening-height band above the crown eliminates every tested crown drop outside the narrow `1e-4 ft` (`FUDGE`) cut-off strip (where flow still drops to zero), cuts the moderate-tailwater jump by 54×, and keeps free-flow and bottom-orifice controls unchanged. This fix is merged into OpenSWMM Engine (`HydroCouple/openswmm.engine#244`).

**What was checked—and what was not:** An automated mathematical proof check verifies that the blended formula stays continuous and always increases with upstream head for non-flap side orifices in exact arithmetic, and compiled-engine tests check EPA SWMM 5.2.4 and OpenSWMM Engine. The proof does not cover flap gates, the `FUDGE` cut-off strip, computer rounding, or physical field validation (Section 4.3).

---

## Abstract

In EPA Storm Water Management Model (SWMM) version 5.2.4, side-orifice discharge transitions at the opening crown ($h_1 = h_{\text{crown}}$) from a Villemonte-submerged weir equation to a submerged orifice equation whose head reference switches to the opening midpoint or tailwater. Because the equivalent weir coefficient is calibrated only to the free-flow limit ($h_2 \le h_{\text{crest}}$), the two branches disagree for every tailwater elevation strictly between the crest and crown ($0 < r < 1$, where $r = (h_2 - h_{\text{crest}})/D_{\text{eff}}$). For moderate tailwater ($0 < r < 0.8350$), discharge jumps abruptly upward across the crown (by up to $+18.3\%$ at $r = 0.50$). For high tailwater ($0.8350 < r < 1$), discharge drops discontinuously even as upstream head rises. The maximum absolute dimensionless drop is $\Delta Q = 0.04155$ ($-23.4\%$) at $r = 0.9814$. At the EPA Issue `#248` tailwater $r = 0.97$, the instantaneous analytical base jump is $-18.9\%$ (and the relative drop tends to $-100\%$ as $r \to 1^-$), whereas the $-15.8\%$ figure quoted for that deck is the step observed between two 20-s reporting intervals ($0.8468 \to 0.7131\text{ cfs}$). These are different quantities and neither is a bound on the other. After defect confirmation (*"Seems like a real defect in my book"*) and the $0.25\,D$ linear fade-out blend proposed by Caleb Buahin (`@cbuahin`) in a comment on `USEPA/Stormwater-Management-Model#248`, which matches HEC-RAS's $1.0\text{--}1.25$ weir-to-orifice transition width, we analyze a minimal C prototype (`+42 / -7` lines in `src/solver/link.c`) that implements the $C^0$ linear blend (`Q_blend`) over a $0.25\,D_{\text{eff}}$ band above the crown and updates `Link[j].dqdh` for SWMM's surcharged nodal `sumdqdh` denominator. We formalize the exact real-arithmetic, no-flap-gate (`hasFlapGate = FALSE`), positive fixed-setting side-orifice rating in Lean `v4.36.0` (13 frozen theorems in `FloodLeanSwmm.SwmmSideOrifice`, public repository `gpt-cmdr/floodlean`, `domains/swmm`), proving global continuity in upstream head, continuity and antitonicity in tailwater across the blend band, strict monotonicity in upstream head, exact free-flow and crown-submerged agreement, exact positivity of SWMM's stored `Link[j].dqdh`, and shape-independent dimensional scale invariance. Two further theorems characterize an unimplemented optional cubic smoothstep alternative. The formalization does not cover `hasFlapGate = TRUE`, `FUDGE = 1e-4 ft` cut-offs, IEEE-754 rounding, or full dynamic-wave solver convergence. The `domains/swmm` package is `KERNEL-VERIFIED (EXACT ARITHMETIC)` by the FloodLean Tier A gate (`GATE_SH_VERSION=2`, `bubblewrap --paranoid`) with a public GitHub Actions run and SLSA Build Provenance attestation. On patched EPA SWMM 5.2.4, the prototype eliminates every side-orifice crown drop across 8 side-orifice synthetic cases outside the narrow `FUDGE` strip (the 9th, bottom-orifice control stays bit-identical), reduces the $r = 0.50$ step jump by $54\times$, and matches centered finite-difference derivatives to $8.54 \times 10^{-10}$ across 112 non-flap probes (isolating a pre-existing $9.83 \times 10^{-3}$ ARMCO flap-gate chain-rule discrepancy). Local MinGW base-versus-patched checks re-implementing `nrtest-swmm` rules (not MSVC CI) show 4 of 6 CI-executed orifice models in archived `USEPA/swmm-nrtestsuite v2.5.0-dev` bit-identical, with `extran5` and `gate_control_3` changing, and `gate_control_2` (present in `pyswmm/swmm-nrtestsuite v3.3.0`, not executed here) expected to change as well. The corresponding upstream contribution, `HydroCouple/openswmm.engine#244` (legacy C plus v6 C++ parity), was **merged into OpenSWMM Engine, developed by HydroCouple** (Buahin, 2025; Buahin & Horsburgh, 2018), onto `swmm6_rel` at commit `6113691f` on `2026-12-09` by `@cbuahin`, and coexists with companion merged contribution `#245` (`b0d6bb6e`); Section 6.3 summarizes the post-merge `b0d6bb6e` `L2` verification, independent third-party cross-engine corroboration reported by Robert Dickinson (`@dickinsonre`) on `HydroCouple/openswmm.engine#248`, and remaining follow-up engineering items.

**Keywords:** EPA SWMM; side orifice; Villemonte submergence; rating-curve monotonicity; formal verification; Lean 4; dynamic-wave routing.

---

## 1. Introduction and Engineering Context

The U.S. Environmental Protection Agency's Storm Water Management Model (SWMM) is a widely used open-source engine for urban stormwater, combined sewer, and real-time control modeling (Rossman et al., 2004; Rossman, 2017; Tryby et al., 2024). In dynamic-wave (`DYNWAVE`) routing, hydraulic structures such as side orifices connect storage nodes, diversion chambers, and trunk conduits, and their head-discharge relations enter both the nodal continuity balance and the iterative solver's surcharged head update (Rossman, 2017).

Two structural properties of a hydraulic rating curve $Q(h_1, h_2)$ are essential for both physical fidelity and numerical robustness:

1. **Physical monotonicity and continuity:** For fixed tailwater head $h_2$, discharge $Q(h_1, h_2)$ must be continuous and non-decreasing with upstream head $h_1$; for fixed $h_1$, discharge must be non-increasing with tailwater $h_2$. A non-monotone jump—where rising upstream water level causes computed outflow to fall—violates basic hydraulics and can create artificial oscillations or inverted sensitivities in real-time gate control (cf. PySWMM real-time control workflows in Tryby et al., 2024).
2. **Iterative solver stability and `sumdqdh` denominator sign:** SWMM solves each dynamic-wave time step using under-relaxed successive approximations (Picard iteration) in free-surface mode and an EXTRAN surcharge head update when a node is surcharged (`src/solver/dynwave.c:579–588, 713–736`; Rossman, 2017). In surcharge mode, the nodal depth increment is computed as $\Delta y = c_{\text{corr}}\,\Delta Q_{\text{net}} / \text{denom}$, where $\text{denom}$ accumulates `Link[j].dqdh` $= \partial Q / \partial h$ across adjoining links into the surcharged nodal `Xnode[i].sumdqdh` denominator (blended with `oldSurfArea / dt` near the crown). Discontinuities in $Q(h_1, h_2)$ obstruct fixed-point contraction when nodal heads straddle the jump, and a negative or inconsistent `Link[j].dqdh` degrades or reverses the surcharged head update (cf. monotone-operator analyses of semi-implicit urban drainage solvers in Casulli & Zanolli, 2012; Casulli & Stelling, 2013; and SWMM transient studies in Pachaly et al., 2020; Geller et al., 2025).

Weir-to-orifice transition discontinuities and head-definition switches have a long history in hydraulic modeling. Earlier UK drainage software exhibited numerical instabilities from abrupt head-definition switches at pipe surcharge transitions (Balmforth, 2009), and in SWMM itself, an earlier stability issue with submerged side orifices motivated adding the Villemonte (1947) submergence correction to the below-crown weir branch (Rossman, 2009), which created today's below-crown versus above-crown asymmetry. Production hydraulic codes routinely enforce continuous weir-to-orifice transitions via explicit blending or transition stages: HEC-RAS applies a linear weighted average over $1.0\text{–}1.25\times$ the gate opening height for gated spillways and pipe-network hydraulic structures (USACE HEC, 2026), Bentley SewerCAD linearly interpolates across a weir-to-orifice transition zone to improve convergence (Bentley Systems, 2015), and FHWA HEC-22 explicitly identifies the weir-to-orifice transition stage (FHWA, 2024). Within the SWMM ecosystem, OpenSWMM Engine, developed by HydroCouple (`HydroCouple/openswmm.engine`, v6, commit `5b2b673e72`, November 2026; Buahin, 2025; Buahin & Horsburgh, 2018; Buahin & HydroCouple Contributors, 2026) already documented and addressed, for the non-flap case, the bottom-orifice weir/orifice jump, together with the omission of the Villemonte derivative in `dqdh` under `SEMI_IMPLICIT` node continuity, while leaving the side-orifice crown branch unchanged. A flap-gated `hCrit` jump and a small-opening `SEMI_IMPLICIT` drop remain (Section 6.3).

During code forensics of EPA SWMM 5.2.4 (`USEPA/Stormwater-Management-Model`, commit `07c371f8`, whose `src/solver/link.c` matches the official v5.2.4 release binary aside from line endings; U.S. EPA, 2023), we identified the side-orifice crown-transition non-monotonicity and reported it with a minimal reproducible input deck as `USEPA/Stormwater-Management-Model#248` (EPA SWMM Issue `#248`, 2026). In a comment on `#248`, Caleb Buahin (`@cbuahin`) confirmed the finding—stating *"Seems like a real defect in my book"*—and proposed linearly fading the crown mismatch over a transition band of $0.25\,D$ above the orifice crown (matching HEC-RAS's $1.0\text{–}1.25$ transition width). `USEPA/Stormwater-Management-Model` is now archived (read-only). The fix was therefore submitted as a contribution to **OpenSWMM Engine, developed by HydroCouple** (`HydroCouple/openswmm.engine`, pull request `#244`), carrying both the legacy C file `src/legacy/engine/link.c` and the v6 C++ engine `src/engine/hydraulics/HydStructures.cpp` so legacy and v6 do not diverge. Pull request `#244` was **merged into OpenSWMM Engine, developed by HydroCouple**, onto `swmm6_rel` at commit `6113691f` on `2026-12-09` by `@cbuahin` after all seven review requests were addressed or deferred by agreement, and coexists cleanly with companion contribution `#245` (`b0d6bb6e`, `2026-12-10` UTC / `2026-12-09` EST; Section 6.3). The maintained Open Water Analytics fork `pyswmm/Stormwater-Management-Model` (Open Water Analytics / PySWMM Contributors, 2026; last push `2026-07-15`) is a second candidate target for the SWMM 5 C patch (Buahin & HydroCouple Contributors, 2026).

In parallel with emerging formal-methods efforts in computational hydrology and drainage—including concurrent Lean 4 formalization of EPA SWMM 5.2.4 cross-section geometry (`dickinsonre/swmm5-xsect-lean`; Dickinson, 2026), Lean 4 formalization of the Xinanjiang rainfall-runoff model (Tong et al., 2026, preprint), and earlier Coq verification of a C wave-equation solver (Boldo et al., 2013)—this Technical Note applies machine-checked theorem proving specifically to SWMM's side-orifice crown transition law. Because linear weir-to-orifice blending is established hydraulic practice and the $0.25\,D$ fade formula was proposed by `@cbuahin`, our novel contribution lies in the exact dimensionless root-cause diagnosis, the formal proof obligation, and the machine-checked verification package:

1. **Exact dimensionless root-cause analysis** of the EPA SWMM 5.2.4 side-orifice rating curve, showing that the defect produces *both* a high-tailwater discharge drop (for $r > 0.8350$) and a moderate-tailwater upward jump (for $0 < r < 0.8350$).
2. **Minimal C implementation** of `@cbuahin`'s $0.25\,D_{\text{eff}}$ $C^0$ linear fade-out blend in `src/solver/link.c` with consistent `Link[j].dqdh` (for SWMM's surcharged nodal `sumdqdh` denominator), gate-setting scaling, reverse-flow symmetry, and explicit disclosure of ARMCO flap-gate and `FUDGE`-strip edge behavior, together with an analysis of an unimplemented optional cubic smoothstep alternative ($C^1$ at $x = 5/4$ only).
3. **Machine-checked formal proof in Lean `v4.36.0`** (`FloodLeanSwmm.SwmmSideOrifice`, 13 frozen theorems, public `gpt-cmdr/floodlean`, `domains/swmm`, `KERNEL-VERIFIED (EXACT ARITHMETIC)` by the Tier A `bubblewrap --paranoid` gate, `GATE_SH_VERSION=2`) establishing exact analytical continuity in upstream head and tailwater, strict $h_1$-monotonicity, $h_2$-antitonicity, positive `Link[j].dqdh`, and shape-independent dimensional scale invariance for the exact real-arithmetic, no-flap-gate side-orifice rating outside `FUDGE` cut-offs (claim-ladder rung `L1`).
4. **Empirical verification on compiled EPA SWMM 5.2.4** (claim-ladder rung `L2`), spanning 9 targeted synthetic decks, an independent 224-configuration dense C harness, a 224-point C finite-difference `Link[j].dqdh` probe (isolating a pre-existing ARMCO flap-gate chain-rule discrepancy), and local MinGW base-vs.-patched `nrtest`-rule impact accounting across all orifice models in archived `USEPA/swmm-nrtestsuite v2.5.0-dev` contrasted against the active `pyswmm/swmm-nrtestsuite v3.3.0` descriptor inventory.

---

## 2. Root Cause in EPA SWMM 5.2.4

### 2.1 Code Path in `src/solver/link.c`

In EPA SWMM 5.2.4 (`USEPA/Stormwater-Management-Model`, commit `07c371f8`, `src/solver/link.c`), a side orifice (`Orifice[k].type == SIDE_ORIFICE`) has full cross-sectional height $D_{\text{full}} = \texttt{Link[j].xsect.yFull}$, gate setting $s = \texttt{Link[j].setting} \in (0, 1]$, effective opening height $D_{\text{eff}} = s\,D_{\text{full}}$, crest elevation $h_{\text{crest}} = z_1 + \text{offset}_1$, crown elevation $h_{\text{crown}} = h_{\text{crest}} + D_{\text{eff}}$, and midpoint elevation $h_{\text{midpt}} = (h_{\text{crest}} + h_{\text{crown}})/2 = h_{\text{crest}} + D_{\text{eff}}/2$ (`link.c:1756, 1875–1877`). In `orifice_setSetting` and `orifice_getWeirCoeff` (`link.c:1756–1761, 1797–1808`), SWMM sets:
$$
C_{\text{orif}} = C_d\,A_{\text{eff}}\sqrt{2g}, \qquad
C_{\text{weir}} = C_{\text{orif}}\sqrt{\frac{D_{\text{eff}}}{2}}, \qquad
h_{\text{crit}} = D_{\text{eff}},
$$
where $A_{\text{eff}} = \texttt{xsect\_getAofY(\&Link[j].xsect, } D_{\text{eff}}\texttt{)}$ and $g = 32.2\text{ ft/s}^2$ (`consts.h:37`).

In `orifice_getInflow` (`link.c:1843–1853`), SWMM handles reverse flow by setting $\text{dir} = +1$ if $h_1 \ge h_2$ and $-1$ otherwise, swapping $h_1$ and $h_2$ when $\text{dir} < 0$ so that $h_1 \ge h_2$ throughout the flow calculation. For a side orifice (`link.c:1879–1888`), the inlet submergence fraction $f$ and effective head $H$ are:
$$
f = \begin{cases}
\dfrac{h_1 - h_{\text{crest}}}{D_{\text{eff}}}, & h_1 < h_{\text{crown}}, \\[6pt]
1, & h_1 \ge h_{\text{crown}},
\end{cases}
\qquad
H = \begin{cases}
h_1 - h_{\text{crest}}, & f < 1, \\
h_1 - h_{\text{midpt}}, & f = 1 \text{ and } h_2 < h_{\text{midpt}}, \\
h_1 - h_2, & f = 1 \text{ and } h_2 \ge h_{\text{midpt}}.
\end{cases}
$$
If $H \le \texttt{FUDGE}$ (`1.0e-4 ft`, `link.c:1891`), `orifice_getInflow` returns $0$ immediately. Otherwise, without a flap gate (`hasFlapGate == FALSE`), `orifice_getFlow` (`link.c:1961–1972` unpatched; `1996–2007` patched) evaluates $Q = C_{\text{weir}}\,f^{3/2}$ for $f < 1$ and $Q = C_{\text{orif}}\sqrt{H}$ for $f = 1$. Immediately afterward, `orifice_getInflow` (`link.c:1927–1932`) multiplies $Q$ by the Villemonte (1947) submerged-weir factor **only while $f < 1$ and $h_2 > h_{\text{crest}}$**:
$$
Q \leftarrow Q \cdot \left(1 - \left(\frac{h_2 - h_{\text{crest}}}{h_1 - h_{\text{crest}}}\right)^{3/2}\right)^{0.385}.
$$

### 2.2 Dimensionless Formulation and Both Regimes of Discontinuity

Define dimensionless upstream head and tailwater ratio above the crest,
$$
x = \frac{h_1 - h_{\text{crest}}}{D_{\text{eff}}}, \qquad
r = \frac{h_2 - h_{\text{crest}}}{D_{\text{eff}}},
$$
and the discharge scale $Q_{\text{scale}} = C_{\text{orif}}\sqrt{D_{\text{eff}}}$. Because $C_{\text{weir}} = Q_{\text{scale}} / \sqrt{2}$, factoring out $Q_{\text{scale}}$ collapses *every* non-flap side orifice of any size, cross-section shape, discharge coefficient, gravity, and positive gate setting $s \in (0, 1]$ (away from `FUDGE` cut-offs) onto a single parameter-free dimensionless rating curve:
$$
Q_{\text{weir}}(x, r) = \frac{1}{\sqrt{2}}\,x^{3/2}\,\operatorname{sub}(x, r), \qquad
\operatorname{sub}(x, r) = \begin{cases}
1, & r \le 0, \\
0, & r > 0 \text{ and } x \le r, \\
\bigl(1 - (r/x)^{3/2}\bigr)^{77/200}, & 0 < r < x,
\end{cases}
$$
$$
Q_{\text{orif}}(x, r) = \sqrt{\max\!\bigl(0,\; x - \max(r, \tfrac{1}{2})\bigr)}.
$$
Unpatched SWMM evaluates $Q_{\text{weir}}(x, r)$ for $x < 1$ and $Q_{\text{orif}}(x, r)$ for $x \ge 1$. At the crown ($x = 1$), the left-hand (weir) and right-hand (orifice) limits are:
$$
Q_{\text{weir}}(1, r) = \frac{1}{\sqrt{2}}\,\operatorname{sub}(1, r), \qquad
Q_{\text{orif}}(1, r) = \sqrt{\max\!\bigl(0,\; 1 - \max(r, \tfrac{1}{2})\bigr)},
$$
and their crown mismatch is $\Delta Q(r) = Q_{\text{weir}}(1, r) - Q_{\text{orif}}(1, r)$.

Inspection of $\Delta Q(r)$ reveals four distinct tailwater regimes:

1. **Free-flow tailwater ($r \le 0$):** $Q_{\text{weir}}(1, r) = 1/\sqrt{2} = Q_{\text{orif}}(1, r)$, so $\Delta Q(r) = 0$. The SWMM calibration $C_{\text{weir}} = C_{\text{orif}}\sqrt{D_{\text{eff}}/2}$ enforces continuity *only* here (and trivially for $r \ge 1$).
2. **Moderate tailwater ($0 < r < r_{\text{cross}}$):** For $0 < r \le 1/2$, $Q_{\text{orif}}(1, r) = 1/\sqrt{2}$ ignores tailwater altogether while $Q_{\text{weir}}(1, r)$ is reduced by Villemonte submergence, so $\Delta Q(r) < 0$ and the unpatched curve jumps **upward** across the crown. The upward jump peaks at $r = 0.50$, where $Q_{\text{weir}}(1, 0.50) = \frac{1}{\sqrt{2}}(1 - 0.5^{3/2})^{0.385} \approx 0.5978$ jumps to $Q_{\text{orif}}(1, 0.50) = 1/\sqrt{2} \approx 0.7071$ ($\Delta Q = -0.1093$, a **$+18.3\%$** step increase; exact $+18.29\%$). Above $r = 0.50$, $Q_{\text{orif}}(1, r) = \sqrt{1 - r}$ decreases faster than $Q_{\text{weir}}(1, r)$ until the two curves cross at **$r_{\text{cross}} \approx 0.8350$** (`0.834958`).
3. **High tailwater ($r_{\text{cross}} < r < 1$):** Here $(1 - r)^{1/2}$ decays faster than $(1 - r^{3/2})^{0.385}$, so $Q_{\text{weir}}(1, r) > Q_{\text{orif}}(1, r)$ and $\Delta Q(r) > 0$. Unpatched SWMM **drops discontinuously** as upstream head rises past the crown. The **maximum absolute dimensionless drop** occurs at **$r^* \approx 0.9814$** (`0.98142`), where $Q_{\text{weir}}(1, r^*) \approx 0.1779$ falls to $Q_{\text{orif}}(1, r^*) \approx 0.1363$, giving $\Delta Q(r^*) \approx 0.04155$ (a **$-23.4\%$** relative drop; exact $-23.36\%$). As $r \to 1^-$, $\Delta Q(r) \to 0$ while the *relative* drop $(Q_{\text{orif}} - Q_{\text{weir}})/Q_{\text{weir}} \to -100\%$. At the Issue `#248` tailwater $r = 0.97$, $Q_{\text{weir}}(1, 0.97) \approx 0.2137$ drops to $Q_{\text{orif}}(1, 0.97) \approx 0.1732$ ($\Delta Q \approx 0.0404$, a $-18.9\%$ analytical crown drop; for a $1\text{ ft}$ circular opening with $C_d = 0.65$, $q^- \approx 0.8753\text{ cfs}$ drops to $q^+ \approx 0.7096\text{ cfs}$).
4. **Crown-submerged tailwater ($r \ge 1$):** Both limits vanish ($Q_{\text{weir}}(1, r) = Q_{\text{orif}}(1, r) = 0$), so $\Delta Q(r) = 0$.

| Tailwater ratio $r$ | $Q_{\text{weir}}(1, r)$ | $Q_{\text{orif}}(1, r)$ | $\Delta Q(r) = Q_{\text{weir}} - Q_{\text{orif}}$ | Unpatched crown jump $(Q_{\text{orif}} - Q_{\text{weir}})/Q_{\text{weir}}$ | Regime behavior |
|---:|---:|---:|---:|---:|---|
| $\le 0.00$ | $0.7071$ | $0.7071$ | $0.0000$ | $0.0\%$ | Free flow (exact match) |
| $0.50$ | $0.5978$ | $0.7071$ | $-0.1093$ | **$+18.3\%$** | Peak upward jump |
| $0.8350$ | $0.4063$ | $0.4063$ | $0.0000$ | $0.0\%$ | Crossover root $r_{\text{cross}}$ |
| $0.97$ | $0.2137$ | $0.1732$ | $+0.0404$ | $-18.9\%$ | Issue `#248` analytical crown drop |
| $0.9814$ | $0.1779$ | $0.1363$ | **$+0.0416$** | **$-23.4\%$** | Peak absolute drop $r^*$ |
| $\ge 1.00$ | $0.0000$ | $0.0000$ | $0.0000$ | $0.0\%$ | Crown-submerged (exact match) |

![Figure 1. Crown mismatch dQ(r) against tailwater ratio r, with the proved bound 1/20 and the points r = 0.50, 0.835, 0.97, and 0.9814](figures/fig1_crown_mismatch.svg)

*Figure 1.* Crown mismatch $\Delta Q(r) = Q_{\text{weir}}(1, r) - Q_{\text{orif}}(1, r)$. Negative values are an upward jump across the crown, positive values a drop. Closed-form evaluation of the equations above; no measured points. Regenerate with `figures/make_figures.py`.

---

## 3. The $C^0$ Linear Crown-Transition Blend, C Implementation, and Optional Cubic Variant

### 3.1 Linear $0.25\,D_{\text{eff}}$ Fade-Out Blend (Proposed by `@cbuahin` on `#248`)

In a comment on `USEPA/Stormwater-Management-Model#248`, Caleb Buahin (`@cbuahin`) confirmed the side-orifice discontinuity (*"Seems like a real defect in my book"*) and proposed fading out the crown mismatch linearly over a span of $0.25\,D_{\text{eff}}$ above the crown—matching the $1.0\text{–}1.25$ transition width used in HEC-RAS (USACE HEC, 2026)—so that below-crown weir flow and fully submerged orifice flow above $1.25\,D_{\text{eff}}$ remain completely unchanged.

In dimensionless coordinates, with fade width $w = 1/4$ (corresponding to $x \in [1, 5/4]$) and linear weight $1 - 4(x - 1) \in [0, 1]$, the blended rating curve is:
$$
Q_{\text{blend}}(x, r) = \begin{cases}
Q_{\text{weir}}(x, r), & x < 1, \\[4pt]
Q_{\text{orif}}(x, r) + \Delta Q(r)\,\bigl(1 - 4(x - 1)\bigr), & 1 \le x < \tfrac{5}{4}, \\[4pt]
Q_{\text{orif}}(x, r), & x \ge \tfrac{5}{4}.
\end{cases}
$$
In dimensional coordinates, setting $\text{blendSpan} = 0.25\,D_{\text{eff}}$ and $\Delta Q_{\text{dim}}(h_2) = Q_{\text{weir,dim}}(h_{\text{crown}}, h_2) - Q_{\text{orif,dim}}(h_{\text{crown}}, h_2)$, the dimensional discharge on $h_1 \in [h_{\text{crown}}, h_{\text{crown}} + \text{blendSpan})$ is:
$$
Q_{\text{blend,dim}}(h_1, h_2) = Q_{\text{orif,dim}}(h_1, h_2) + \Delta Q_{\text{dim}}(h_2)\left(1 - \frac{h_1 - h_{\text{crown}}}{\text{blendSpan}}\right),
$$
with exact $h_1$-derivative (for non-flap orifices on the interior of the blend band):
$$
\frac{\partial Q_{\text{blend,dim}}}{\partial h_1} = \frac{C_{\text{orif}}}{2\sqrt{h_1 - \max(h_2, h_{\text{midpt}})}} - \frac{\Delta Q_{\text{dim}}(h_2)}{\text{blendSpan}}.
$$

Two behavioral consequences of this blend merit explicit statement. First, the blend trusts the Villemonte weir value at $x = 1$ and shifts the pre-existing orifice-regime curve to meet it: at the crown, orifice-regime discharge changes by **$-15.5\%$** at $r = 0.50$ and **$+23.4\%$** at $r = 0.97$ (and $+30.5\%$ at $r^* = 0.9814$), fading linearly to $0\%$ at $x = 5/4$. Second, $Q_{\text{blend}}$ is **$C^0$ only** (not $C^1$), leaving slope discontinuities at both $x = 1$ and $x = 5/4$. Crucially, however, because the orifice term grows as $\sqrt{x - \max(r, 1/2)}$ whose slope on $(1, 5/4)$ is strictly greater than $1/2$, while the crown mismatch satisfies $\Delta Q(r) < 1/20$ uniformly for all $r \in (0, 1)$ (Section 4), the subtractive term $-4\,\Delta Q(r)$ can never overcome the positive orifice slope: $\partial Q_{\text{blend}}/\partial x > 1/2 - 4/20 = 3/10 > 0$ everywhere inside the blend band.

![Figure 2. Dimensionless side-orifice rating curve across the crown at r = 0.50, 0.835, and 0.97: unpatched weir and orifice branches against the 0.25 D_eff linear blend](figures/fig2_crown_blend.svg)

*Figure 2.* Unpatched rating curve (orange; weir branch for $x < 1$, orifice branch dashed for $x \ge 1$) against the $0.25\,D_{\text{eff}}$ linear blend (blue) at $r = 0.50$ (step up $+18.3\%$), the crossover $r = 0.8350$ (no step), and the Issue `#248` tailwater $r = 0.97$ (step down $-18.9\%$). Closed-form evaluation; no measured points.

### 3.2 C Implementation in `src/solver/link.c`

We prototyped the $C^0$ linear blend (`Q_blend` only) in `src/solver/link.c` against `USEPA/Stormwater-Management-Model` commit `07c371f8` (`+42 / -7` lines in a single file; C89-compatible block declarations). Six implementation details and boundary behaviors are critical:

1. **Explicit `isWeir` flag in `orifice_getFlow` (`link.c:117–118, 1971–2039`):** Unpatched `orifice_getFlow` inferred weir vs. orifice regime from `f < 1.0`. Evaluating the left-hand weir limit *at* the crown requires `f = 1.0` in the weir branch (including inside the recursive ARMCO flap-gate call at `link.c:2036`). Adding an explicit `int isWeir` parameter keeps the weir and orifice branches unambiguous at `f = 1.0`.
2. **Gated effective height `D_eff = y1` (`link.c:1910, 1938`):** Using `y1 = Link[j].xsect.yFull * Link[j].setting` ensures `blendSpan = 0.25 * y1` scales cleanly with any active gate setting $s \in (0, 1]$, matching `hcrown = hcrest + y1`. (When `setting == 0`, `link_getInflow` returns $0$ at `link.c:550` before reaching `orifice_getInflow`.)
3. **Exact guard and flap-gate disclosure (`link.c:1935–1939`):** The blend block executes only when
   `Orifice[k].type == SIDE_ORIFICE && f == 1.0 && y1 > 0.0 && h2 < hcrown && (Link[j].hasFlapGate || h2 > hcrest)`
   and `h1 < hcrown + blendSpan`. Thus bottom orifices (`BOTTOM_ORIFICE`), crown-submerged tailwater ($h_2 \ge h_{\text{crown}}$), and non-flap free flow ($h_2 \le h_{\text{crest}}$, including non-flap kinematic-wave routing) bypass the blend completely and remain bit-identical to EPA SWMM 5.2.4. **Important disclosure for flap-gated orifices (`hasFlapGate == TRUE`):** in unpatched SWMM, ARMCO flap-gate head loss is applied to $f$ in the weir branch and to `head` in the orifice branch, creating a pre-existing crown discontinuity even under free flow (e.g., a $+3.3\%$ relative upward jump, or $0.0227$ normalized, for $C_d = 0.65, D = 2\text{ ft}$). Including `Link[j].hasFlapGate` in the guard removes this jump across both dynamic-wave and kinematic-wave routing (`RouteModel != DW` sets $h_2 \le h_{\text{crest}}$), lowering free-flow flap-gated discharge by **$\sim 3.2\%$** at the crown (e.g., $0.7041 \to 0.6815$ normalized, fading linearly to zero at $1.25\,D_{\text{eff}}$). Gating on `h2 > hcrest` alone would be strictly worse—creating a *new* $h_2$-jump of $\sim 3\% \cdot \text{weight}$ at $h_2 = h_{\text{crest}}$ because the flap-gate $\Delta Q$ does not vanish as $r \to 0^+$. Section 6.1 details the alternative of excluding flap gates altogether.
4. **Consistent `Link[j].dqdh` for surcharged `sumdqdh` (`link.c:1941, 1962–1963`):** The initial orifice slope `dqdh = Link[j].dqdh` is saved *before* the helper calls to `orifice_getFlow` (which overwrite `Link[j].dqdh`), and then updated to `Link[j].dqdh = dqdh - deltaQ / blendSpan`, followed by a defensive non-negativity guard `if (Link[j].dqdh < 0.0) Link[j].dqdh = 0.0`. For all non-flap side orifices in exact arithmetic, our Lean proof (Theorem `T12.8`) guarantees this guard is dead code; empirically it never triggered across all tested flap-gated configurations either.
5. **Reverse-flow symmetry (`link.c:1843–1853, 1925, 1966`):** Because `dir` is factored out and applied only at the final `return dir * q`, the swap of `h1` and `h2` makes reverse flow obey the exact antisymmetric counterpart of the forward blended curve.
6. **Residual `FUDGE = 1e-4 ft` strip (`link.c:1891`):** The pre-existing early return `if (head <= FUDGE) return 0.0` precedes the blend block. Whenever tailwater lies within `FUDGE = 1e-4 ft` of the crown ($h_{\text{crown}} - h_2 \le 10^{-4}\text{ ft}$), flow still drops from the weir value to $0$ at the crown and jumps back up once $h_1 - h_2 > \texttt{FUDGE}$ (with the re-entry step slightly larger under the blend, e.g., $0.097$ vs. $0.071$ normalized for a cracked $0.02\text{ ft}$ opening at $r = 0.999$). This narrow strip is negligible for full openings but grows proportionally for very small gate openings (e.g., $0.06\text{ ft}$ cracked gates).

### 3.3 Unimplemented Optional Cubic Smoothstep Alternative ($C^1$ at $x = 5/4$ Only)

The shipped C patch implements **only** the $C^0$ linear blend `Q_blend` above, which leaves slope discontinuities at both $x = 1$ and $x = 5/4$. As an **unimplemented optional alternative** analyzed purely in mathematics and Lean (`Q_smooth`, not present in `src/solver/link.c`), replacing the linear weight $1 - t$ (where $t = 4(x - 1) \in [0, 1]$) with the cubic Hermite smoothstep
$$
w_{\text{smooth}}(t) = (1 - t)^2 (1 + 2t), \qquad w_{\text{smooth}}(0) = 1,\; w_{\text{smooth}}(1) = 0,\; w_{\text{smooth}}'(0) = w_{\text{smooth}}'(1) = 0,
$$
defines $Q_{\text{smooth}}(x, r) = Q_{\text{orif}}(x, r) + \Delta Q(r)\,w_{\text{smooth}}(4(x - 1))$ on $[1, 5/4]$, whose $x$-derivative is
$$
\frac{\partial Q_{\text{smooth}}}{\partial x} = \frac{1}{2\sqrt{x - \max(r, \tfrac{1}{2})}} - 24\,t(1 - t)\,\Delta Q(r).
$$
Because $\max_{t \in [0,1]} 24\,t(1 - t) = 6$ and $\Delta Q(r) < 1/20$, `Q_smooth` remains strictly increasing everywhere on $(1, 5/4)$ (slope $> 1/2 - 6/20 = 1/5 > 0$) while matching both value and first derivative of $Q_{\text{orif}}$ at the **band top $x = 5/4$ only**. At the crown $x = 1$, $w_{\text{smooth}}'(0) = 0$ leaves the right-hand slope equal to the orifice slope, so a slope jump against the weir slope still persists at $x = 1$.

---

## 4. Formal Verification in Lean `v4.36.0`

### 4.1 Architecture and Frozen Theorem Inventory (13 Frozen Theorems)

We formalized the exact real-arithmetic, no-flap-gate mathematical model of the unpatched side orifice, the $C^0$ linear blend (`Q_blend`), its dimensional scaling, and the unimplemented optional cubic smoothstep variant (`Q_smooth`) in Lean `v4.36.0` (de Moura & Ullrich, 2021) using Mathlib (The mathlib Community, 2020). Following FloodLean's separation between trusted specifications and prover code, definitions live in `domains/swmm/FloodLeanSwmm/Spec/T12_SwmmSideOrifice.lean` (151 lines), frozen theorem statements in `domains/swmm/Challenge/T12_SwmmSideOrifice.lean` (98 lines), complete proofs in `domains/swmm/FloodLeanSwmm/Proof/T12_SwmmSideOrifice.lean` (1,397 lines), and the non-vacuity witness in `domains/swmm/FloodLeanSwmm/Witness/T12_SwmmSideOrifice.lean` (31 lines), all in the public repository `gpt-cmdr/floodlean`.

Table 1 lists all **13 frozen theorems** in namespace `FloodLeanSwmm.SwmmSideOrifice` plus the non-vacuity witness `W12`. In `T12.8`, `SideOrificeParams` treats effective area $A_{\text{eff}} > 0$ abstractly and does not depend on `OrificeShape`; thus dimensional scale invariance is **shape-independent** (covering both `CIRCULAR` and `RECT_CLOSED` algebraically, without claiming geometric verification of `xsect_getAofY`).

| ID | Frozen Declaration (`FloodLeanSwmm.SwmmSideOrifice.*`) | Mathematical Property Proved (No-Flap Real-Arithmetic Model) |
|---|---|---|
| T12.1 | `unpatched_crown_drop` | At $r = 97/100$, $Q_{\text{weir}}(1, 97/100) > Q_{\text{orif}}(1, 97/100)$ (unpatched drop). |
| T12.2 | `unpatched_crown_jump_up` | At $r = 1/2$, $Q_{\text{weir}}(1, 1/2) < Q_{\text{orif}}(1, 1/2)$ (unpatched upward jump). |
| T12.3 | `blend_free_flow_exact` | For $r \le 0$: $\Delta Q(r) = 0$ and $Q_{\text{blend}}(x, r) = Q_{\text{orif}}(x, r)$ for all $x \ge 1$. |
| T12.4 | `blend_submerged_exact` | For $r \ge 1$: $\Delta Q(r) = 0$, $Q_{\text{blend}}(x, r) = Q_{\text{orif}}(x, r)$ for $x \ge 1$, and $Q_{\text{blend}}(x, x) = 0$ for $x \ge 0$. |
| T12.5 | `blend_continuous_in_x` | For every $r \in \mathbb{R}$, $x \mapsto Q_{\text{blend}}(x, r)$ is continuous on $[0, \infty)$ with exact endpoint matching at $x = 1$ and $x = 5/4$. |
| T12.6a | `blend_deriv_x_pos` | For $r \in (0, 1)$, $x \in (1, 5/4)$: exact `HasDerivAt` equal to $\frac{1}{2\sqrt{x - \max(r, 1/2)}} - 4\,\Delta Q(r) > 0$, matching SWMM's stored `Link[j].dqdh` (summed into `Xnode[i].sumdqdh`). |
| T12.6b | `blend_strictMonoOn_x` | For every $r \in \mathbb{R}$, $x \mapsto Q_{\text{blend}}(x, r)$ is strictly increasing on $[\max(0, r), \infty)$. |
| T12.7a | `blend_deriv_r_nonpos` | For $x \in [1, 5/4]$: exact $r$-derivative is $\le 0$ on $(0, 1/2)$ and strictly $< 0$ on $(1/2, 1)$. |
| T12.7c | `blend_continuous_in_r` | For $x \in [1, 5/4]$: $r \mapsto Q_{\text{blend}}(x, r)$ is continuous on $[0, 1]$ (including $r = 0, 1/2, 1$). |
| T12.7b | `blend_antitoneOn_r` | For $x \in [1, 5/4]$: $r \mapsto Q_{\text{blend}}(x, r)$ is antitone on $[0, 1]$. |
| T12.8 | `blend_dimensional_scale_invariance` | For any valid `SideOrificeParams` ($C_d, A_{\text{eff}}, g, D_{\text{full}} > 0$, $s \in (0, 1]$, shape-independent): exact scaling $Q_{\text{blend,dim}} = C_{\text{orif}}\sqrt{D_{\text{eff}}}\,Q_{\text{blend}}$, $h_1$-continuity, free-flow/submerged exactness, strict $h_1$-monotonicity, $h_2$-antitonicity on $[h_{\text{crest}}, h_{\text{crown}}]$, and exact positive `dqdh_blend_dim` (SWMM stored `Link[j].dqdh`). |
| T12.9a | `smoothstep_deriv_x_pos` | Unimplemented cubic alternative (`Q_smooth`, not in C patch): for $r \in (0, 1)$, $x \in (1, 5/4)$, exact `HasDerivAt` equal to `dQ_smooth_dx x r > 0`. |
| T12.9b | `smoothstep_c1_at_top` | Unimplemented cubic alternative (`Q_smooth`, not in C patch): for $r < 5/4$, matches value and two-sided derivative of `Q_orif` at $x = 5/4$ only (not at $x = 1$). |
| W12 | `sideOrificeParams_witness` | Non-vacuity witness instantiating `SideOrificeParams.Valid` for a partially gated circular ($s = 1/2$) and full-open rectangular ($s = 1$) side orifice. |

### 4.2 Proof Structure: Quartic SOS Bound, Sextic AM-GM Reduction, and Tailwater Continuity

Two analytical inequalities and a direct tailwater-continuity theorem carry the technical core of the proof without relying on numerical lookup tables or interval-arithmetic tactics:

1. **Uniform Crown-Mismatch Bound via Quartic Sum-of-Squares (`deltaQ_lt_one_twentieth`, `domains/swmm/FloodLeanSwmm/Proof/T12_SwmmSideOrifice.lean:196–274`):**  
   To prove $\Delta Q(r) < 1/20$ for all $r \in (0, 1)$, the case $r \le 1/2$ is immediate since $\Delta Q(r) < 0$. For $r \in (1/2, 1)$, set $u = 1 - r \in (0, 1/2)$. The algebraic convexity lemma $1 - r^{3/2} \le \frac{3}{2}u$ (proved from $r^3 - (\frac{3r-1}{2})^2 = \frac{1}{4}(4r - 1)(r - 1)^2 \ge 0$) and the exponent bound $77/200 > 3/8$ yield
   $$
   \Delta Q(r) \le c\,s^3 - s^4, \qquad s = u^{1/8}, \quad c = \frac{1}{\sqrt{2}}\left(\frac{3}{2}\right)^{3/8}.
   $$
   An exact quartic sum-of-squares factorization then yields
   $$
   \frac{27}{256}\,c^4 - (c\,s^3 - s^4) = \left(s - \frac{3}{4}c\right)^2\left(s^2 + \frac{1}{2}cs + \frac{3}{16}c^2\right) \ge 0.
   $$
   Since $c^4 = \frac{1}{4}(3/2)^{3/2} < \frac{15}{32}$ (verified via squaring $(3/2)^3 = 27/8 < 225/64 = (15/8)^2$), we obtain $\Delta Q(r) < \frac{27}{256}\cdot\frac{15}{32} = \frac{405}{8192} < \frac{1}{20}$. Combined with $\frac{1}{2\sqrt{x - \max(r, 1/2)}} > \frac{1}{2}$ on $(1, 5/4)$, this directly closes both `blend_deriv_x_pos` (slope $> 3/10$) and `smoothstep_deriv_x_pos` (slope $> 1/5$).

2. **Tailwater Continuity (`T12.7c`, `FloodLeanSwmm/Proof/T12_SwmmSideOrifice.lean:991–1032`) and Antitonicity via Sextic AM-GM Reduction (`r_deriv_crown_mismatch_lt`, lines 336–511):**  
   For $x \in [1, 5/4]$, `blend_continuous_in_r` establishes continuity of $r \mapsto Q_{\text{blend}}(x, r)$ across the full closed interval $[0, 1]$ (including the endpoints $r = 0, 1$ and midpoint kink $r = 1/2$) by composing `Real.continuous_sqrt` on `Q_orif` with `Real.continuous_rpow_const` on $r \mapsto \frac{1}{\sqrt{2}}(1 - r^{3/2})^{77/200}$ and verifying exact endpoint agreement at $r = 0$ and $r = 1$. On $(1/2, 1)$, $\partial Q_{\text{blend}}/\partial r = -\frac{1}{2\sqrt{x-r}} + (1 - 4(x-1))\bigl(\frac{1}{2\sqrt{1-r}} + Q_{\text{weir},r}(1, r)\bigr)$. Because $x - r < 3/4 \implies \frac{1}{2\sqrt{x-r}} > \frac{1}{\sqrt{3}}$ and $1 - 4(x-1) \in [0, 1]$, proving $\partial Q_{\text{blend}}/\partial r < 0$ reduces to the uniform 1D inequality
   $$
   \frac{1}{2\sqrt{1-r}} + Q_{\text{weir},r}(1, r) < \frac{1}{\sqrt{3}}, \qquad r \in \left(\tfrac{1}{2}, 1\right).
   $$
   Using $1 - r^{3/2} \le \frac{3}{2}u$, $\sqrt{r} \ge 1 - \frac{3}{5}u$, the rational coefficient lower bound $c_0 \ge 63/100$ (verified via 8th powers), $2/\sqrt{3} \ge 23/20$, and $u^{77/200 - 1/2} = u^{-23/200} \ge u^{-1/10}$ on $(0, 1/2)$, substituting $t = u^{1/10}$ (so $t^4 \le 19/25$ via 5th powers) reduces the bound to $t < \frac{63}{100}(1 - \frac{3}{5}t^{10}) + \frac{23}{20}t^6$. Setting $c = 18/25$, this follows from the exact sextic AM-GM factorization
   $$
   t^6 + 5c^6 - 6c^5 t = (t - c)^2\bigl(t^4 + 2ct^3 + 3c^2 t^2 + 4c^3 t + 5c^4\bigr) \ge 0.
   $$
   Combining `blend_continuous_in_r` with mean-value integration on $[0, 1/2]$ and $[1/2, 1]$ (`antitoneOn_Icc_of_hasDerivAt_nonpos`) yields `blend_antitoneOn_r`. Note that while $r \mapsto Q_{\text{blend}}(x, r)$ is continuous and antitone on $[0, 1]$, the Villemonte exponent $0.385 < 1$ induces a non-Lipschitz boundary line at $r = 1$ inside the blend band ($\Delta Q(r) \sim (1 - r)^{0.385} \implies \partial Q_{\text{blend}}/\partial r \to -\infty$ as $r \to 1^-$).

### 4.3 Scope Boundary and Public Tier A Verification Status (`KERNEL-VERIFIED (EXACT ARITHMETIC)`)

**Explicit scope boundary:** Following formal-verification discipline for numerical hydraulic codes (Boldo et al., 2013; Dickinson, 2026; Tong et al., 2026), the Lean 4 `T12` theorems prove exact **real-arithmetic** properties of the mathematical rating curve of a **no-flap-gate** (`hasFlapGate = FALSE`), **positive fixed-setting** ($s \in (0, 1]$) side orifice in forward flow (reverse flow follows from the C code's exact `h1`/`h2` swap antisymmetry), bound by line references to `src/solver/link.c` (EPA SWMM 5.2.4). The Lean proofs explicitly do **not** cover: (i) `hasFlapGate = TRUE` (ARMCO head-loss recursion), (ii) the `FUDGE = 1e-4 ft` cut-off strip (`link.c:1891`), (iii) C compilation or IEEE-754 double-precision rounding, (iv) `setting = 0`, time-varying gate openings (`orate > 0`), bottom orifices, or kinematic-wave/steady routing, (v) joint 2D continuity in $(x, r)$ beyond the 1D continuity theorems `T12.5` ($x \in [0, \infty)$) and `T12.7c` ($r \in [0, 1]$ for $x \in [1, 5/4]$; outside $[0, 1]$, `Q_blend` reduces to constant/pure orifice flow), or (vi) full dynamic-wave solver convergence, stability, or mass conservation.

**Public Tier A verification of `domains/swmm`.** The `domains/swmm` package freezes 29 theorems (13 `T12` side-orifice theorems plus 16 `T13` theorems for a separate SLOT/`VARIABLE_STEP` topic) and is checked by FloodLean's 7-step `GATE_SH_VERSION=2` gate: (1) toolchain pin, with a frozen-file hash check against `spec/SHA256SUMS.txt`; (2) banned-construct scan (`axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, and similar); (3) every headline theorem frozen in `comparator.json`; (4) `lake build --wfail` (warnings are errors); (5) axiom allow-list (`propext`, `Quot.sound`, `Classical.choice` only) plus non-vacuity witnesses; (6) `leanchecker` replay of every project module; (7) `lake comparator` of the frozen statements, run with `--paranoid` inside `bubblewrap`. Evidence that can be checked independently:

- **Public GitHub Actions run (Tier A, `domain=swmm`, `GATE_PARANOID=1`, `bubblewrap 0.9.0`):** run `48227602088` on commit `8531916`, conclusion `success`, log line `GATE PASS` (https://github.com/gpt-cmdr/floodlean/actions/runs/48227602088). The log reports `audited 417 declarations in FloodLeanSwmm, 10 headline theorems, 0 failures` and `replayed 9 modules`.
- **Frozen-tree integrity:** `FORMAL_TREE_SHA256 = bcb29c0254371ab8076bac250022965386d926e72d7d5527f02914d2d9b87342` and `COMPARATOR_THEOREMS_SHA256 = b835be3200e50c7c8ea6b073b06537c576dd7022b9f2605676272dd9883e1b33`. The tree hash recomputes to the same value on the current `main`, because the domain tree is unchanged since that run.
- **SLSA Build Provenance attestation** over the Tier A receipt and gate log (Sigstore, Rekor log index `4304032315`): https://github.com/gpt-cmdr/floodlean/attestations/78464457. The downloaded `tier-a-receipt-swmm.json` passes `gh attestation verify` against `gpt-cmdr/floodlean`.

#### What Lean Does NOT Prove

| Aspect | Covered by `L1`? | Companion evidence in this note |
| :--- | :---: | :--- |
| IEEE-754 floating-point rounding | No | `L2` finite-difference and dense-harness runs on compiled SWMM 5.2.4 (Sections 5.1 and 5.2) |
| `FUDGE = 1e-4 ft` cut-off strip and gate-setting extremes | No | Explicit residual-strip disclosure (Section 3.2, item 6) and `L2` harness |
| `hasFlapGate = TRUE` (ARMCO head-loss recursion) | No | `L2`-only results and the guard discussion (Sections 3.2 and 6.1); open items in Section 6.3 |
| Bottom orifices, kinematic-wave routing, time-varying openings | No | Bit-identity checks only (Section 5.1, cases 3, 4, 9) |
| Dynamic-wave solver convergence on real networks | No | `nrtest`-rule impact accounting (Section 5.3), not a convergence proof |
| Physical validation or regulatory acceptance | No | Out of scope for code verification |

The Tier A receipt covers the whole `domains/swmm` package (29 theorems); this note relies only on its 13 `T12` theorems. `KERNEL-VERIFIED (EXACT ARITHMETIC)` is code-verification evidence in the sense of ASME V&V 20-2009 (R2021) and NASA-STD-7009B. It is not solution verification, physical validation, a Professional Engineer seal, or regulatory approval.

---

## 5. Empirical Verification on Live EPA SWMM 5.2.4

We compiled paired unpatched and patched `runswmm` executables from `USEPA/Stormwater-Management-Model` commit `07c371f8` (v5.2.4 `link.c`) and evaluated the patch across three test tiers, supplemented by an independent dense C harness audit.

### 5.1 Nine Synthetic Side- and Bottom-Orifice Benchmarks (and Dense C Harness Check)

Using the author's `verify_pr248.py` harness (not yet part of this review package; see Data and Code Availability), we ran 9 dynamic-wave test decks (`ROUTING_STEP = 1 s`, `VARIABLE_STEP = 0`, storage area $5000\text{ ft}^2$, fixed tailwater outfall) covering the Issue `#248` high-tailwater drop, moderate-tailwater upward jump, free-flow and submerged boundary invariants, gated control ($s = 0.50$), reverse flow, rectangular geometry (`RECT_CLOSED`), ARMCO flap gate (`Gated = YES`), and a bottom-orifice control.

| # | Synthetic Case | Crown Drops (Base $\to$ Patched) | Max Step $|\Delta Q|$ (cfs) (Base $\to$ Patched) | $\max|Q_{\text{base}} - Q_{\text{patch}}|$ (cfs) | Binary `.out` Equal? |
|---|---|---:|---:|---:|---|
| 1 | `1_issue248_r097_circ` ($r = 0.97$, `CIRCULAR`) | $1 \to 0$ | $0.1337 \to 0.0794$ | $0.165001$ | No (fixed) |
| 2 | `2_mod_tw_r050_circ` ($r = 0.50$, `CIRCULAR`) | $0 \to 0$ | **$0.4512 \to 0.0084$** ($54\times$ smaller) | $0.444280$ | No (blended) |
| 3 | `3_free_flow_r000` ($r \le 0$, free flow) | $0 \to 0$ | $0.0069 \to 0.0069$ | $0.000000$ | **Yes (bit-identical)** |
| 4 | `4_submerged_r110` ($r = 1.10$, submerged) | $0 \to 0$ | $0.0242 \to 0.0242$ | $0.000000$ | **Yes (bit-identical)** |
| 5 | `5_gated_setting050` ($s = 0.50$, $r = 0.97$) | $1 \to 0$ | $0.0500 \to 0.0231$ | $0.058337$ | No (fixed) |
| 6 | `6_reverse_flow_r097` (reverse flow, $r = 0.97$) | $1 \to 0$ | $0.1499 \to 0.0508$ | $0.165001$ | No (fixed) |
| 7 | `7_rect_r097` (`RECT_CLOSED` $1 \times 1\text{ ft}$, $r = 0.97$) | $2 \to 0$ | $0.0837 \to 0.0719$ | $0.204081$ | No (fixed) |
| 8 | `8_flap_yes_r097` (`CIRCULAR`, `Flap = YES`, $r = 0.97$) | $1 \to 0$ | $0.1196 \to 0.0497$ | $0.134445$ | No (fixed) |
| 9 | `9_bottom_orif` (`BOTTOM`, $r = 0.50$) | $47 \to 47$ | $0.1057 \to 0.1057$ | $0.000000$ | **Yes (bit-identical)** |

*Note on Case 9:* The 47 non-monotone steps in `9_bottom_orif` arise from SWMM's separate, untouched bottom-orifice regime switching; bit-identical output confirms zero unintended perturbation to `BOTTOM` orifices.

On the Issue `#248` benchmark (`1_issue248_r097_circ`, 20-s reporting step), unpatched SWMM drops by $-15.8\%$ between $t = 140\text{ s}$ and $t = 160\text{ s}$ while upstream depth rises monotonically past the $1.00\text{ ft}$ crown; the patched engine rises monotonically through the crown:

| Time (s) | Base Depth $d$ (ft) | Base Flow $Q$ (cfs) | Patched Depth $d$ (ft) | Patched Flow $Q$ (cfs) |
|---:|---:|---:|---:|---:|
| 120 | $0.9951$ | $0.8120$ | $0.9951$ | $0.8120$ |
| 140 | $0.9978$ | **$0.8468$** | $0.9978$ | **$0.8468$** |
| 160 | $1.0004$ | **$0.7131$** ($\downarrow 15.8\%$) | $1.0003$ | **$0.8781$** |
| 180 | $1.0035$ | $0.7485$ | $1.0027$ | **$0.9046$** |
| 200 | $1.0064$ | $0.7808$ | $1.0051$ | $0.9291$ |
| 240 | $1.0119$ | $0.8381$ | $1.0095$ | $0.9728$ |

**Observed step versus instantaneous crown jump.** The $-15.8\%$ above is the change between two 20-s reporting intervals of the `#248` deck ($0.8468 \to 0.7131\text{ cfs}$) while depth rises through the crown; it is not the instantaneous analytical jump. At $r = 0.97$ the instantaneous base jump is $-18.9\%$ (Section 2.2), and it tends to $-100\%$ as $r \to 1^-$. The observed $-15.8\%$ is therefore not a bound.

Similarly, on `2_mod_tw_r050_circ` ($r = 0.50$, 10-s reporting step), unpatched SWMM leaps from $Q = 2.4472\text{ cfs}$ ($d = 0.9997\text{ ft}$, $t = 290\text{ s}$) to $2.8984\text{ cfs}$ ($d = 1.0006\text{ ft}$, $t = 300\text{ s}$)—a single-step jump of $+0.4512\text{ cfs}$—whereas the patched engine progresses continuously from $2.4472$ to $2.4541\text{ cfs}$ (`max_step_dQ` reduced from $0.4512$ to $0.0084\text{ cfs}$, a $53.7\times$ reduction).

To probe regimes beyond these 9 decks (including free-flow flap gates, kinematic-wave routing, band edges, reverse-flow antisymmetry, and tiny settings down to $10^{-6}$), an independent dense C harness audit evaluated both unpatched and patched `link.c` object files across 224 configurations (`CIRCULAR` and `RECT_CLOSED`, settings $\{1, 0.5, 0.01, 10^{-6}\}$, flap gate on/off, dynamic and kinematic wave, 13 tailwater ratios from $-0.5$ to $1.0$, 24,000 upstream heads each). Base flagged 132 of 224 configurations for crown jumps or decreases; patched flagged 16, **all** confined to the residual `FUDGE = 1e-4 ft` strip (`link.c:1891`), with zero decreases in $h_1$ and zero increases in $h_2$ outside that strip, exact reverse-flow antisymmetry ($\max|q_{\text{rev}} + q_{\text{fwd}}| = 0$), zero NaNs, and zero `dqdh` clamp activations—including across all flap-gated configurations.

### 5.2 224-Point C `Link[j].dqdh` Finite-Difference Probe

To verify consistency of SWMM's stored `Link[j].dqdh` slope directly against the compiled C solver inside the blend band, we linked a standalone C harness (`test_dqdh_probe.c`) against the patched SWMM object files (`libswmm5` objects) and compared `Link[0].dqdh` against centered finite differences $(Q(h_1 + \varepsilon) - Q(h_1 - \varepsilon))/(2\varepsilon)$ with $\varepsilon = 10^{-6} D_{\text{eff}}$ across a full factorial grid of 224 dynamic-wave forward-flow points: 2 shapes (`CIRCULAR`, `RECT_CLOSED`) $\times$ 2 settings ($0.50, 1.00$) $\times$ 2 flap-gate states (`FALSE`, `TRUE`) $\times$ 4 tailwater ratios ($r \in \{0.10, 0.50, 0.80, 0.97\}$) $\times$ 7 interior blend positions ($t \in \{0.05, 0.15, 0.30, 0.50, 0.70, 0.85, 0.95\}$).

Key findings:

- **Strict positivity everywhere:** $0$ of $224$ probes returned `dqdh <= 0.0` (global minimum `dqdh = 4.827605 cfs/ft`, confirming that the defensive floor never activated).
- **Machine-precision agreement without flap gate (`hasFlapGate = FALSE`, 112 probes):** Maximum relative error across all shapes, settings, and tailwater ratios is **$8.54 \times 10^{-10}$** (`8.540278e-10`, at `RECT_CLOSED`, $s = 0.50$, $r = 0.10$), confirming exact consistency between `Link[j].dqdh` and the blended flow in C double precision.
- **Pre-existing ARMCO chain-rule discrepancy with flap gate (`hasFlapGate = TRUE`, 112 probes):** Maximum relative error is **$9.83 \times 10^{-3}$** (`9.825284e-03`, at $r = 0.97$). A diagnostic probe *above* the blend band ($h_1 = h_{\text{crown}} + 0.5\,D_{\text{eff}}$, pure unmodified orifice flow, `CIRCULAR`, $s = 1.0$, $r = 0.80$) yields relative error $2.33 \times 10^{-10}$ with `hasFlapGate = FALSE` versus **$8.46 \times 10^{-3}$** (`dqdh = 6.95411032` vs. `fd = 6.89576930`) with `hasFlapGate = TRUE`. This isolates the $\sim 1\%$ discrepancy to unmodified `orifice_getFlow` (`link.c:2010–2037`), whose recursive ARMCO call sets `Link[j].dqdh` at the reduced head $H - h_{\text{loss}}$ without multiplying by the chain-rule factor $1 - \partial h_{\text{loss}} / \partial H$.

### 5.3 Regression Impact on Archived `USEPA/swmm-nrtestsuite v2.5.0-dev` and Active `pyswmm/swmm-nrtestsuite v3.3.0` Accounting

**Comparison method:** All regression comparisons in this section come from **local MinGW base-vs.-patched builds** checked with re-implemented `nrtest-swmm` rules (`--rtol 0.01 --atol 1.E-6` for `swmm allclose` via NumPy `assert_allclose` across every element and reporting period of `.out`, and exact line equality on `.rpt` after dropping 4 header and 4 footer lines for `swmm report`, tolerances ignored). These are **not** MSVC builds compared against published CI benchmark archives and **not** executions of `nrtest` itself.

**Distinction between archived USEPA and active `pyswmm` CI suites:** `USEPA/swmm-nrtestsuite` (tag `v2.5.0-dev`, commit `d23f9d6`, 71 `.json` descriptors) is itself archived (read-only). It contains 7 orifice `.inp` models: **6 models with `.json` descriptors executed by USEPA CI** (`extran3`, `extran5`, `extran9`, `gate_control_3`, `Storage_Shape_Test`, `control_rules_test`) and `gate_control_2.inp`, which has **no `.json` descriptor** in archived `USEPA v2.5.0-dev`. By contrast, the workflow of `pyswmm/Stormwater-Management-Model` runs **`pyswmm/swmm-nrtestsuite v3.3.0`** (34 `.json` descriptors in total), which **does include `public/update_v5111/gate_control_2.json`** alongside `gate_control_3.json`, `extran5.json`, `extran3.json`, and `extran9.json` (while omitting `Storage_Shape_Test` and `control_rules_test`, verified directly against the GitHub tree for tag `v3.3.0`). We did **not** download or execute `pyswmm/swmm-nrtestsuite v3.3.0` itself, so its `.inp` files or published baselines may differ further from `USEPA v2.5.0-dev`. Separately, `HydroCouple/openswmm.engine` uses its own `ctest` unit and regression labels rather than `nrtest`.

| Model (evaluated on `USEPA/swmm-nrtestsuite v2.5.0-dev`) | Orifice Type(s) | USEPA `v2.5.0-dev` `.json`? / `pyswmm v3.3.0` `.json`? | `.out` `allclose` vs. Base | `.rpt` Exact-Line Diffs | Max $|\Delta Q|$ (cfs) | Flow Routing Continuity Error (Base $\to$ Patched) | Flagged under local MinGW base-vs-patched check (re-implemented nrtest rules; not MSVC CI) |
|---|---|---|---:|---:|---:|---|---|
| `public/extran/extran3.inp` | 1 `BOTTOM` | Yes / Yes | **Bit-identical** ($0$) | $0$ | $0$ | Unchanged | No |
| `public/extran/extran9.inp` | 1 `SIDE` | Yes / Yes | **Bit-identical** ($0$) | $0$ | $0$ | Unchanged | No |
| `public/update_v52/Storage_Shape_Test.inp` | 4 `SIDE` | Yes / Not in `v3.3.0` | **Bit-identical** ($0$) | $0$ | $0$ | Unchanged | No |
| `public/update_v52/control_rules_test.inp` | 1 `SIDE` | Yes / Not in `v3.3.0` | **Bit-identical** ($0$) | $0$ | $0$ | Unchanged | No |
| `public/extran/extran5.inp` | 1 `SIDE` | Yes / Yes | **Pass** ($0$ violations) | **2 / 226 lines** | $0.0059$ (`1030`) | $-0.205\% \to -0.205\%$ | **Yes (`swmm report`)** |
| `public/update_v5111/gate_control_3.inp` | 1 `SIDE` (gated) | Yes / Yes | **951 violations** | **125 / 633 lines** | $0.097$ | $4.074\% \to 4.078\%$ | **Yes (both rules)** |
| `public/update_v5111/gate_control_2.inp` | 1 `SIDE` (gated) | **No / Yes** | **987,802 violations** | **64 / 1,223 lines** | $22.47$ (`OF1`) | $1.617\% \to 1.615\%$ | **Yes (both rules; not in USEPA CI, present in `pyswmm v3.3.0`)** |

Three findings govern upstream PR integration:

1. **Four of six CI-executed orifice models in archived `USEPA v2.5.0-dev` are bit-identical** on both `.out` and `.rpt` (`extran3`, `extran9`, `Storage_Shape_Test`, `control_rules_test`).
2. **Two CI-executed models in archived `USEPA v2.5.0-dev` (`gate_control_3` and `extran5`)—and three expected CI-executed models in active `pyswmm/swmm-nrtestsuite v3.3.0` (adding `gate_control_2`)—require upstream `nrtest` benchmark baseline regeneration:**
   - In **`gate_control_3`**, the gated side orifice crosses the crown under submergence, producing expected shifts that trigger **951 `allclose` violations** (concentrated in depth at two near-dry nodes, e.g., $9.98 \times 10^{-5}$ vs. $9.72 \times 10^{-5}\text{ ft}$, across 476 of 540 periods) and **125 of 633 `.rpt` line diffs**.
   - In **`extran5`**, `.out` passes `allclose` cleanly ($0$ violations; $\max|\Delta Q| = 0.0059\text{ cfs}$ on link `1030`, $\max|\Delta d| = 0.00026\text{ ft}$ at node `82308`), but **2 of 226 `.rpt` lines** change in the third decimal place of node flow-balance rounding (`-0.207 -> -0.208`, `0.301 -> 0.302`), triggering `swmm report`'s exact-line check.
3. **`gate_control_2` is absent from archived USEPA CI (`v2.5.0-dev` has no `.json`) but *is* executed by active `pyswmm/swmm-nrtestsuite v3.3.0` (`gate_control_2.json` present):** In local base-vs.-patched execution of the `USEPA v2.5.0-dev` `.inp` across its 100,799 periods, the storage unit draws down through the $1.5\text{ ft}$ blend band of fully open $6\text{ ft}$ side orifice `OF1` under partial tailwater ($\Delta Q < 0$), producing the intended blend reduction ($\max|\Delta Q| = 22.47\text{ cfs}$ at period 665, `365.46 -> 342.98 cfs`, $-6.1\%$; `OF1` has $|\Delta Q| > 10^{-3}\text{ cfs}$ in $0.15\%$ and $> 10^{-6}\text{ cfs}$ in $1.09\%$ of periods; global continuity error improves slightly from $1.617\%$ to $1.615\%$; because the two trajectories do not re-converge bitwise after period 665, local re-implemented `nrtest` rules flag 987,802 `allclose` violations and 64 of 1,223 `.rpt` line diffs). Because `pyswmm/swmm-nrtestsuite v3.3.0` was not executed directly, maintainers must confirm exact `v3.3.0` diffs under MSVC CI before regenerating all three baselines.

---

## 6. Limitations, Implementation Trade-Offs, and Conclusions

### 6.1 Implementation Trade-Offs, Scope Boundaries, and Upstream Targets

1. **$C^0$ linear fade-out vs. unimplemented cubic smoothstep (`Q_smooth`):** The shipped C patch implements only the $C^0$ linear blend (`+42 / -7` lines), which preserves strict $h_1$-monotonicity, $h_2$-continuity, and $h_2$-antitonicity (Theorems `T12.5`, `T12.6b`, `T12.7c`, `T12.7b`) with a constant derivative offset $-\Delta Q/\text{blendSpan}$. The unimplemented cubic smoothstep `Q_smooth` eliminates the slope kink at the band top $x = 5/4$ only (`T12.9b`) while keeping $\partial Q/\partial x > 0$ (`T12.9a`), at the cost of a $1.5\times$ steeper mid-band correction ($6\,\Delta Q$ vs. $4\,\Delta Q$) while still leaving a slope kink at $x = 1$. For a minimal upstream C patch, the $C^0$ linear blend is the stronger default.
2. **Flap-gate guard choice (`hasFlapGate || h2 > hcrest`):** As disclosed in Section 3.2, blending flap-gated side orifices whenever $h_2 < h_{\text{crown}}$ removes both their submerged `#248` drop (Case 8: drops $1 \to 0$) and their pre-existing free-flow ARMCO crown jump, lowering free-flow and kinematic-wave flap-gated crown discharge by $\sim 3.2\%$ while remaining empirically continuous, monotone, NaN-free, and positive in `dqdh`. However, flap-gated orifices lie outside the Lean formalization and are untested by the current `nrtest` suite. If upstream maintainers prefer zero perturbation to free-flow or kinematic-wave flap-gated models, replacing the guard with `!Link[j].hasFlapGate && h2 > hcrest` keeps all flap-gated orifices bit-identical to v5.2.4 (and 100% within Lean scope) while leaving their `#248`-type drop to a separate flap-gate PR; gating on `h2 > hcrest` alone should *not* be used because it introduces a new $h_2$-jump at $h_{\text{crest}}$.
3. **Residual `FUDGE = 1e-4 ft` strip and non-Lipschitz tailwater edge:** When $h_{\text{crown}} - h_2 \le 10^{-4}\text{ ft}$, the pre-existing `head <= FUDGE` early return (`link.c:1891`) precedes the blend and retains a narrow crown drop/re-entry step. Separately, the Villemonte exponent $0.385$ produces $\partial Q_{\text{blend}}/\partial h_2 \to -\infty$ as $h_2 \to h_{\text{crown}}^-$ inside the blend band (continuous and antitone, but non-Lipschitz). Both effects are explicitly documented rather than masked.
4. **Separate upstream cleanup items (crediting OpenSWMM Engine, developed by HydroCouple):** Unmodified `orifice_getInflow` (`link.c:1928–1932`) applies the below-crown Villemonte factor without updating `Link[j].dqdh`, and unmodified `orifice_getFlow` (`link.c:2010–2037`) omits the ARMCO chain-rule factor $1 - \partial h_{\text{loss}} / \partial H$ ($\sim 1\%$ `dqdh` discrepancy both inside and above the band). OpenSWMM Engine, developed by HydroCouple (`HydroCouple/openswmm.engine`, v6, commit `5b2b673e72`; Buahin, 2025; Buahin & HydroCouple Contributors, 2026) had already documented and addressed, for the non-flap case, bottom-orifice jumps and below-crown submerged-weir `dqdh` under `SEMI_IMPLICIT` node continuity. Bottom orifices (`BOTTOM_ORIFICE`) and surcharge-capable weirs (`SURCHARGE YES`, which exhibit an analogous crown switch in `weir_getInflow`) are intentionally kept outside this minimal `#248` patch.

5. **Upstream targets, C++ parity, and test requirements:** `USEPA/Stormwater-Management-Model` is archived (read-only), so the fix was submitted and **merged as a contribution into OpenSWMM Engine, developed by HydroCouple** (`HydroCouple/openswmm.engine#244`, `swmm6_rel` commit `6113691f`, `2026-12-09`, merged by `@cbuahin`). That repository carries both the legacy `src/legacy/engine/link.c` (which contains an orifice trace logging block between the Villemonte factor and `return q;`, so a blend hunk sits above the trace block) and the v6 C++ engine `src/engine/hydraulics/HydStructures.cpp` (which re-implements the side-orifice crown branch and therefore required a matching port so legacy and v6 do not diverge), alongside `ctest` unit/regression tests and a contributor license agreement. The maintained fork `pyswmm/Stormwater-Management-Model` remains an alternative target for a SWMM 5 C-only patch. Before such a merge it would require MSVC compilation, a dedicated regression test covering both the `#248` $r = 0.97$ drop and the $r = 0.50$ upward jump, execution against `pyswmm/swmm-nrtestsuite v3.3.0`, and maintainer regeneration of `nrtest` baselines for **3 CI-executed models** (`extran5`, `gate_control_3`, and `gate_control_2`).

### 6.2 Conclusions

EPA SWMM 5.2.4 exhibits a structural crown-transition discontinuity on side orifices for every intermediate tailwater ratio $0 < r < 1$, producing upward jumps (up to $+18.3\%$ at $r = 0.50$) and non-physical discharge drops (peak absolute mismatch $-23.4\%$ at $r = 0.9814$; $-18.9\%$ instantaneous analytical jump at $r = 0.97$, tending to $-100\%$ as $r \to 1^-$; and $-15.8\%$ observed between two 20-s reporting intervals of the Issue `#248` reproducer at $r = 0.97$). The $0.25\,D_{\text{eff}}$ $C^0$ linear fade-out blend proposed by Caleb Buahin (`@cbuahin`), prototyped in `src/solver/link.c` (`+42 / -7` lines) and subsequently **merged as contribution `#244` (`6113691f`, `2026-12-09`) into OpenSWMM Engine, developed by HydroCouple** (alongside companion merged contribution `#245` at `swmm6_rel @ b0d6bb6e`), resolves both discontinuities while keeping non-flap free-flow, crown-submerged, and bottom-orifice regimes bit-identical. The Lean `v4.36.0` formalization (`FloodLeanSwmm.SwmmSideOrifice`, 13 frozen theorems, public `gpt-cmdr/floodlean`, `KERNEL-VERIFIED (EXACT ARITHMETIC)` under the Tier A `bubblewrap --paranoid` gate) establishes exact continuity, strict $h_1$-monotonicity, $h_2$-continuity and antitonicity, and positive `Link[j].dqdh` for the no-flap real-arithmetic rating (`L1`), complemented by synthetic, dense-harness, finite-difference, and `nrtest`-rule verification on compiled EPA SWMM 5.2.4 (`L2`) and post-merge legacy-C/v6-C++ parity verification on OpenSWMM Engine, developed by HydroCouple (`swmm6_rel @ b0d6bb6e`).

### 6.3 Relation to Merged Contribution `HydroCouple/openswmm.engine#244`, Post-Merge `b0d6bb6e` Verification, and Independent Cross-Engine Corroboration

**Scope separation.** Sections 2 to 5 describe the frozen *EPA SWMM 5.2.4 C benchmark*: the `07c371f8` `link.c`, a $C^0$ blend prototype that guards flap-gated orifices with `(hasFlapGate || h2 > hcrest)`, and the measurements above. `HydroCouple/openswmm.engine#244` is a distinct upstream contribution merged into **OpenSWMM Engine, developed by HydroCouple** (Buahin, 2025; Buahin & Horsburgh, 2018), porting the same law to both its legacy C engine (`src/legacy/engine/link.c`) and its v6 C++ engine (`src/engine/hydraulics/HydStructures.cpp`). Numbers in this subsection come from the merged `#244`/`#245` OpenSWMM Engine line of work or from attributed third-party public GitHub observations and must not be conflated with the frozen EPA SWMM 5.2.4 (`07c371f8`) benchmarks in Sections 2 to 5.

**Merge status on OpenSWMM Engine, developed by HydroCouple.** Pull request `#244` (`fix/side-orifice-crown-transition` into `swmm6_rel`) was **merged onto `swmm6_rel` at commit `6113691f` on `2026-12-09` by `@cbuahin`** after all seven review requests were addressed or deferred by agreement: (1) fixing the flap-gate jump at its source in `orifice_getFlow` via a regime-independent constant-$K$ Armco loss rather than through the blend guard; (2) tracking surcharged weirs (`weir_getInflow`, `canSurcharge`) as a dedicated follow-up (`HydroCouple/openswmm.engine#248`); (3) factoring shared weir-regime flow helpers across legacy C and v6 C++; (4) taking analytical `max(|dQ/dh1|, |dQ/dh2|)` for `dqdh` in the band under `SEMI_IMPLICIT`; (5) adding `SideOrificeCrownTransition.*` unit tests (including a hand-calculated in-band check) and the `side_orifice_crown_transition.inp` parity corpus deck; (6) updating `Chapter6-PumpsRegulators.md` documentation; and (7) documenting before/after benchmark behavior on `extran5` and `gate_control_2/3`. Companion contribution `HydroCouple/openswmm.engine#245` (`T13` `SLOT` variable-step pressure limiter) was also **merged onto `swmm6_rel` at commit `b0d6bb6e` (`2026-12-10` UTC / `2026-12-09` EST) by `@cbuahin`**, confirming that both Lean-backed SWMM contributions coexist cleanly in OpenSWMM Engine, developed by HydroCouple.

**Post-merge `L2` verification on compiled OpenSWMM Engine (`swmm6_rel @ b0d6bb6e`).** Comparing compiled Release binaries of OpenSWMM Engine, developed by HydroCouple (MinGW GCC 16.2.0 / Ninja), at `pre-#244` (`ec9f139f`) versus `merged #244 + #245` (`b0d6bb6e`) on 100%-public EPA SWMM (`USEPA/swmm-nrtestsuite v2.5.0-dev`, commit `d23f9d6`) and OpenSWMM Engine parity decks confirms **exact legacy-C (`5.3.0-beta.3`) / v6-C++ (`6.0.0-alpha.4`) parity** across all three decks:

| Public Side-Orifice Deck (`L2` on OpenSWMM Engine, developed by HydroCouple) | Engine Parity | Pre-`#244` (`ec9f139f`) Cont% / NC% / $\Delta t_{\text{avg}}$ | Merged (`b0d6bb6e`) Cont% / NC% / $\Delta t_{\text{avg}}$ | Crown-Transition Smoothness & Parity |
|---|---|---|---|---|
| `side_orifice_crown_transition.inp` ($r = 0.97$, `REP 20 s`) | v6 C++ = legacy C | $+0.000\%$ / $0.00\%$ / $5.00\text{ s}$ | $+0.000\%$ / $0.00\%$ / $5.00\text{ s}$ | Rising-head crown drop eliminated: **$-0.1954\text{ cfs}$ ($-4.07\%$, $4.7986 \to 4.6032\text{ cfs}$ as $h_1$ rises $1.9956 \to 2.0189\text{ ft}$) $\to$ $0.0000\text{ cfs}$ ($4.7986 \to 5.4621 \to 5.9929\text{ cfs}$, strictly monotone)** |
| `extran/extran5.inp` (Storage `82309` + Side Orifice `90010`, `REP 1 min`) | v6 C++ = legacy C | $-0.205\%$ / $7.85\%$ / $20.00\text{ s}$ | $-0.205\%$ / $7.85\%$ / $20.00\text{ s}$ | Continuity (`-0.205%`), `.rpt` summary peak (`61.21 cfs`; 1-min `.out` peak `60.817 cfs`), and overall max step (`14.940 cfs`) preserved identically; within the crown-band window (upstream depth within $\pm 0.6\text{ ft}$ of the $2.0\text{ ft}$ crown at node `82309`, 14 report steps on 1-min `.out` samples), max 1-min report-step $\Delta Q$ smooths **$9.864 \to 9.362\text{ cfs}$ ($-5.1\%$)** |
| `update_v5111/gate_control_3.inp` (CSO flushing gate, verbatim) | v6 C++ = legacy C | $+4.074\%$ / $0.00\%$ / $1.00\text{ s}$ | $+4.078\%$ / $0.00\%$ / $1.00\text{ s}$ | Peak depth `26.600 ft` preserved identically; matches EPA SWMM 5.2.4 `nrtest` shift (`+4.074% -> +4.078%`) reported in Section 5.3 |

**Independent Cross-Engine Corroboration (Third-Party Public Observations by `@dickinsonre`).** In public comments on `HydroCouple/openswmm.engine#248` (`2026-12-10`, referencing `dickinsonre/swmm5-xsect-lean`, branch `stage1-dynwave-order-independence`; Dickinson, 2026; gpt-cmdr, 2026c), Robert Dickinson (`@dickinsonre`) reported independent cross-engine observations corroborating both the defect and the follow-up scope *(these are third-party public GitHub observations attributed to `@dickinsonre` and were not re-run by us)*:

- **Independent Lean 4 proof and EPA SWMM 5.2.4 crown-chatter runs (Finding 13, 9 Dec, following the 8 Dec `USEPA#248` report):** On a side orifice with tailwater $0.16\text{ m}$ above crest at a $1\text{ s}$ time step, EPA SWMM 5.2.4 crossed the crown **635 times** and spent **37.5 min** within $2\text{ mm}$ of the crown (versus **1** crossing and **4.4 min** in the control); a surcharging transverse weir crossed **555 times** and spent **32.8 min** within $2\text{ mm}$ (versus **1** crossing and **4.0 min** in the control), directly reinforcing the need for the follow-up surcharged-weir pull request tracked under `#248`.
- **Independent corroboration in SWMM5+ (Ben Hodges' Fortran finite-volume engine):** `@dickinsonre` reported the same side-orifice crown flow drop in SWMM5+, beginning above $\sim 84\%$ tailwater ($-2\%$ at $86\%$, $-14\%$ at $95\%$, and $-23\%$ at $98\%$), matching this note's analytical $r > 0.835$ crossover threshold and $-23.4\%$ peak drop (Section 2.2).
- **Pre-`#244` OpenSWMM Engine (v6) `SEMI_IMPLICIT` confirmation:** Prior to `#244`, OpenSWMM Engine (v6), developed by HydroCouple, exhibited **747** (side orifice) and **628** (surcharging weir) crown crossings even under `SEMI_IMPLICIT` (`SI_SMOOTH_HEAD` does not smooth the crown switch), confirming that `#244` was required in the v6 C++ engine as well as in EPA SWMM 5.2.4.
- **Independent threshold check and related `EXPLICIT` bottom-orifice note:** `@dickinsonre` independently verified the `SEMI_IMPLICIT` small-opening threshold $y_{\text{open}} < 0.0111\text{ ft}$ ($1/\sqrt{2\,y_{\text{open}}} > 6.708$) where $\partial Q/\partial h_1$ turns negative (Item 2 below), and additionally noted a related `EXPLICIT` bottom-orifice double-tailwater defect (**470** flow reversals $> 1\text{ L/s}$ in $6\text{ h}$, absent under `SEMI_IMPLICIT`).

**Engine-side review findings and follow-up items tracked in `HydroCouple/openswmm.engine#248`.** The following technical items arose during `#244` review and remain tracked in `HydroCouple/openswmm.engine#248` (attribution of engine-side review findings is held under `MAINTAINER-ATTRIBUTION-HOLD` pending alignment with `@cbuahin`):

1. **Regime-independent constant-$K$ Armco loss (merged in `#244` as a deliberate trade-off).** `@cbuahin`'s review suggested computing the Armco loss from the pre-loss flow and the head above the crest ($h_1 - h_{\text{crest}}$), and selecting the regime from the reduced head. The merged `#244` implementation keeps the regime-independent idea but uses a constant-$K$ $H_{\text{eq}}$ form, $dH = K\,U^2$ with $K$ depending only on $C_d$, because the literal head-above-crest form creates a submerged dead zone (for example $h_1 = 3.0$, $h_2 = 2.9$, $D = 2$ gives a loss of $0.113 > $ head $0.1$). **That substitution, not the suggestion itself,** is what changes weir-regime results. SWMM 5 evaluated the loss in the weir regime with a head-dependent exponent, and the head-above-crest form would have left the weir regime at SWMM 5 values; the constant-$K$ form instead reduces weir-regime head loss by one to two orders of magnitude ($7\times$ to $139\times$ across the Table 2 rows) and moves flap-gated flow in the *weir regime* relative to SWMM 5 and to the `#244` base by up to about $8\%$, tending to zero at shallow heads, not just at the crown. Measured on the real engines for a circular $D = 2\text{ ft}$, $C_d = 0.65$ flap-gated side orifice with free outflow, the change from base to merged `#244` is listed in Table 2 ($+5.71\%$, $+7.94\%$, $+5.85\%$, $+3.62\%$ at $h_1 = 0.5, 1.0, 1.5, 1.9\text{ ft}$; largest at $h_1 = 1.0\text{ ft}$). Replica sweeps give up to $+6.7\%$ ($C_d = 0.4$) and $+7.4\%$ ($C_d = 0.8$) for side orifices and up to $+8.1\%$ for bottom orifices. `@cbuahin` wrote on `#244`: *"I'm not worried about moving results away from 5.2.4 here. Correctness comes first"* and merged the constant-$K$ implementation onto `swmm6_rel`. None of this is within the Lean model (flap gates are excluded).
2. **`SEMI_IMPLICIT` non-monotone corner for very small openings.** In the blend band with $y_{\text{open}} < 0.05\text{ ft}$, $dQ/dh_1 = c_{\text{orif}}\,[4.472 - 4(1-r)(1/\sqrt{2\,y_{\text{open}}} - 4.472)]$, which becomes negative near $r = 0.5$ once $y_{\text{open}} < 0.0111\text{ ft}$ (independently checked by `@dickinsonre` as $1/\sqrt{2\,y_{\text{open}}} > 6.708$). On the patched v6 engine, a `RECT_CLOSED` $0.005 \times 1\text{ ft}$ opening at $r = 0.55$ falls from $0.000587$ to $0.000408\text{ cfs}$ ($-30\%$) across the band, where the base had a $-53\%$ jump at the crown, so this is an improvement, and the stored `dqdh` stays non-negative through the `max()`. The documentation claim "strictly positive across the band" therefore holds only for `EXPLICIT` or for openings above roughly $0.012\text{ ft}$, and the large grid sweeps in `#244` cover $y_{\text{open}} \in \{1, 2\}\text{ ft}$ only. A gate closing at `GATE_RATE` passes through this corner; tracked in `HydroCouple/openswmm.engine#248`.
3. **Pre-existing `SEMI_IMPLICIT` small-opening edge cases (not introduced by `#244`).** On the base commit, a bottom orifice with `hCrit < 0.05 ft` drops at `hCrit` (the weir branch is not ramped while the orifice branch is), and a side orifice with $D/2 < 0.05\text{ ft}$ jumps at $h_2 = h_{\text{midpt}}$; documented in `HydroCouple/openswmm.engine#248` and flagged by `@cbuahin` for a separate tracking issue with reproducers.
4. **Surcharged weirs.** `weir_getInflow` with `canSurcharge` has the analogous crown switch (Villemonte below the crown, midpoint rule above it), independently corroborated by `@dickinsonre`'s 555-crossing EPA SWMM 5.2.4 and 628-crossing v6 `SEMI_IMPLICIT` runs above. It is outside this note's formal and empirical scope and is tracked in `HydroCouple/openswmm.engine#248` as a follow-up.
5. **Stored `dqdh` and the flap-gate chain factor.** As in SWMM 5, the flap-gated stored `dqdh` omits the factor $1 - d(h_{\text{loss}})/dh_1$; stored over true slope is $1.003\text{--}1.013$ at $C_d = 0.65$ (up to $1.05$ at $C_d = 0.4$), erring high (stable). The finite-difference relative error of $8.5 \times 10^{-10}$ quoted for the blend applies to the non-flap case only.

**Table 2.** Flap-gated circular side orifice, $D = 2\text{ ft}$, $C_d = 0.65$, free outflow: flow in the `#244` base versus merged `#244` (`6113691f`, regime-independent constant-$K$ Armco loss) in OpenSWMM Engine, developed by HydroCouple.

| $h_1$ (ft) | Base $Q$ (cfs) | Merged `#244` $Q$ (cfs) | Change |
|---:|---:|---:|---:|
| 0.5 | 1.937048 | 2.047601 | $+5.71\%$ |
| 1.0 | 5.359035 | 5.784657 | $+7.94\%$ |
| 1.5 | 10.019733 | 10.606184 | $+5.85\%$ |
| 1.9 | 14.560630 | 15.087619 | $+3.62\%$ |
| $\ge 2.1$ | | | $0.00\%$ |

Items 1 to 5 are engine-side discussion and follow-up points on OpenSWMM Engine, developed by HydroCouple (`#244`/`#248`); they are not claims of the Lean proof or of the frozen EPA SWMM 5.2.4 benchmark in Sections 2 to 5.

### 6.4 Honest Limits and Pre-Submission Checklist

Outstanding before any external submission (this draft is strictly held under `MAINTAINER-ATTRIBUTION-HOLD`):

- **`MAINTAINER-ATTRIBUTION-HOLD` release.** Written alignment with the OpenSWMM Engine maintainer (`@cbuahin`) on attribution of `#244`/`#245` engine-side review findings, co-authorship/acknowledgment wording, and venue consent.
- **`AI_DISCLOSURE.md`.** A standalone disclosure naming the exact public model families and versions used, the tasks they performed, and the human review applied. The declaration below names no tool, model, or version yet; the FloodLean v2.0 `AGENTS.md` requires this file.
- **Raw-log `SHA256SUMS.txt`.** Checksums for the raw harness logs and outputs behind Section 5, so the author-reported `L2` numbers can be tied to retained artifacts, as the FloodLean v2.0 `AGENTS.md` requires.
- **Empirical harness in the package.** `verify_pr248.py`, `test_dqdh_probe.c`, and the prototype patch against commit `07c371f8` (see Data and Code Availability), so Section 5 can be replayed independently.
- **Live citation verification.** `verify_citations.py --live` checks Crossref/DataCite/arXiv identifiers cleanly; URL-only entries remain manually audited.
- **Author list, affiliations, funding, competing interests, and venue,** all open until `@cbuahin` has reviewed and consented.
- **Follow-up items 2 to 5 of Section 6.3,** tracked in `HydroCouple/openswmm.engine#248` and outside the claims of this note.

---

## Declarations

- **Declaration of Generative AI and AI-Assisted Technologies:** During the preparation of this work, generative AI and agentic coding/proof-assistant tools were used to assist with SWMM source forensics, Lean 4 proof drafting, verification harness scripting, and manuscript editing. All C patches, mathematical derivations, Lean 4 statements and proofs (checked by the Lean kernel through the FloodLean gate), and empirical SWMM 5.2.4 benchmarks were reviewed and executed by the preparers, who take responsibility for the content. This disclosure will be finalized with any co-authors before submission.
- **Author list, affiliation, funding, and competing interests:** To be finalized with all consenting contributors before any submission. Nothing in this draft implies that any named person has agreed to authorship.

---

## Data and Code Availability

- **Lean `v4.36.0` formalization (public):** `https://github.com/gpt-cmdr/floodlean`, directory `domains/swmm` (`Spec` 151 lines, `Challenge` 98 lines, `Proof` 1,397 lines, `Witness` 31 lines for `T12`), license MIT with DCO. Reproduce with `bash gate/gate.sh --domain domains/swmm` (see `REVIEW_GUIDE.md`).
- **Public Tier A evidence:** GitHub Actions run `48227602088` (https://github.com/gpt-cmdr/floodlean/actions/runs/48227602088) and SLSA Build Provenance attestation https://github.com/gpt-cmdr/floodlean/attestations/78464457.
- **Upstream records:** Issue `USEPA/Stormwater-Management-Model#248` (https://github.com/USEPA/Stormwater-Management-Model/issues/248, read-only archived repository); merged contributions `HydroCouple/openswmm.engine#244` (`swmm6_rel` commit `6113691f`, `2026-12-09`, https://github.com/HydroCouple/openswmm.engine/pull/244) and `#245` (`swmm6_rel` commit `b0d6bb6e`, `2026-12-10` UTC / `2026-12-09` EST, https://github.com/HydroCouple/openswmm.engine/pull/245) into OpenSWMM Engine, developed by HydroCouple; and follow-up issue `HydroCouple/openswmm.engine#248` (https://github.com/HydroCouple/openswmm.engine/issues/248).
- **Empirical harness (not yet in this package):** the SWMM 5.2.4 prototype patch, the 9-deck driver `verify_pr248.py`, and the 224-point finite-difference probe `test_dqdh_probe.c` behind Section 5 are not yet included in this review package. They will be added here after review of the files, and before any submission, so that Section 5 can be replayed independently. Until then the Section 5 numbers are author-reported (`L2`) and are the part of this note a reviewer cannot yet replay.
- **Claim traceability:** claim-to-evidence bindings are in the companion [`CLAIM_MAP.md`](./CLAIM_MAP.md). Figures are regenerated by [`figures/make_figures.py`](./figures/make_figures.py).

---

## References

See companion BibTeX file `references.bib` for full records and DOIs.

- Balmforth, D. (2009). *User Note 27: Modelling Ancillaries: Weir Coefficients*. CIWEM Urban Drainage Group (WaPUG). https://www.ciwem.org/assets/pdf/Special%20Interest%20Groups/Urban%20Drainage%20Group/WAPUG_User_Note_27.pdf
- Bentley Systems (2015). *Bentley SewerCAD Help: A Note on Weir to Orifice Transition*. https://docs.bentley.com/LiveContent/web/Bentley%20SewerCAD%20SS5-v1/en/GUID-6A1586C8A98B49C995D8D72388890CA5.html
- Boldo, S., Clément, F., Filliâtre, J.-C., Mayero, M., Melquiond, G., & Weis, P. (2013). Wave equation numerical resolution: A comprehensive mechanized proof of a C program. *Journal of Automated Reasoning*, 50(4), 423–456. https://doi.org/10.1007/s10817-012-9255-4
- Buahin, C. (2025). *Open-Source SWMM (SWMM2D): Reimagining the Stormwater Management Model for the Digital Water Transformation* (OpenSWMM Engine, developed by HydroCouple, Version 6.0.0-alpha.3, ORCID `0000-0002-9859-2264`, released 2025-01-06; `CITATION.cff` references Buahin & Horsburgh, 2018). https://github.com/hydrocouple/openswmm.engine
- Buahin, C. A., & Horsburgh, J. S. (2018). Advancing the Open Modeling Interface (OpenMI) for integrated water resources modeling. *Environmental Modelling & Software*, 108, 133–153. https://doi.org/10.1016/j.envsoft.2018.07.015
- Buahin, C. A., & HydroCouple Contributors (2026). Give regulators a fixed point under semi-implicit node continuity (OpenSWMM Engine, developed by HydroCouple, `HydroCouple/openswmm.engine`, commit `5b2b673e72`, November 19, 2026). https://github.com/HydroCouple/openswmm.engine/commit/5b2b673e7232f47644a1d190c02e5ce09a2dcd25
- Carneiro, M. (2024). Lean4Lean: Verifying a typechecker for Lean, in Lean. *arXiv preprint* arXiv:2403.14064. https://arxiv.org/abs/2403.14064
- Casulli, V., & Stelling, G. S. (2013). A semi-implicit numerical model for urban drainage systems. *International Journal for Numerical Methods in Fluids*, 73(6), 600–614. https://doi.org/10.1002/fld.3817
- Casulli, V., & Zanolli, P. (2012). Iterative solutions of mildly nonlinear systems. *Journal of Computational and Applied Mathematics*, 236(16), 3937–3947. https://doi.org/10.1016/j.cam.2012.02.042
- de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. In *Automated Deduction – CADE 28* (LNCS 12699, pp. 625–635). Springer. https://doi.org/10.1007/978-3-030-79876-5_37
- Dickinson, R. E. (2026). `swmm5-xsect-lean`: EPA SWMM 5.2.4 cross-section geometry checked in Lean 4. https://github.com/dickinsonre/swmm5-xsect-lean
- Federal Highway Administration (2024). *Urban Drainage Design Manual: Hydraulic Engineering Circular No. 22 (HEC-22)*, 3rd ed. (FHWA-NHI-10-009, 2009/2013) and 4th ed. (FHWA-HIF-24-006, 2024). U.S. Department of Transportation. https://www.fhwa.dot.gov/engineering/hydraulics/pubs/hif24006.pdf
- Geller, V. G., Tao, Y., Lokhandwala, A., Vasconcelos, J. G., Wright, D. B., & Hodges, B. R. (2025). Evaluating SWMM modeling performance for rapid flows on tunnels with geometric discontinuities. *Journal of Hydraulic Engineering*, 151(1), 04024052. https://doi.org/10.1061/jhend8.hyeng-14107
- gpt-cmdr (2026a). Pull request #244 (merged `6113691f`, 2026-12-09 by `@cbuahin`): *Fix submerged side-orifice crown-transition discontinuity (USEPA#248) via 0.25\*D_eff linear blend* (contribution merged into OpenSWMM Engine, developed by HydroCouple, `HydroCouple/openswmm.engine`). https://github.com/HydroCouple/openswmm.engine/pull/244
- gpt-cmdr (2026b). Pull request #245 (merged `b0d6bb6e`, 2026-12-10 UTC / 2026-12-09 EST by `@cbuahin`): *fix(hydraulics): add SLOT + VARIABLE_STEP surcharged pressure-step limiter (legacy C and v6 C++)* (contribution merged into OpenSWMM Engine, developed by HydroCouple, `HydroCouple/openswmm.engine`). https://github.com/HydroCouple/openswmm.engine/pull/245
- gpt-cmdr (2026c). Issue #248: *Follow-up to #244: Surcharged-weir scope, pre-existing SEMI_IMPLICIT small-opening notes, and companion Technical Note / Lean 4 proof for review* (OpenSWMM Engine, developed by HydroCouple, `HydroCouple/openswmm.engine`; includes canonical naming/attribution feedback by `@cbuahin` and independent cross-engine corroboration by `@dickinsonre`). https://github.com/HydroCouple/openswmm.engine/issues/248
- Katzenmeyer, W. M. (2026). *FloodLean: engine-agnostic Lean 4 formal verification framework for computational hydraulics and hydrology* (`ORCID: 0009-0009-3288-8204`, `domains/swmm`, Tier A run 48227602088, commit `8531916`). https://github.com/gpt-cmdr/floodlean
- Open Water Analytics / PySWMM Contributors (2026). OWA Storm Water Management Model (`pyswmm/Stormwater-Management-Model`). https://github.com/pyswmm/Stormwater-Management-Model
- Pachaly, R. L., Vasconcelos, J. G., Allasia, D. G., Tassi, R., & Bocchi, J. P. P. (2020). Comparing SWMM 5.1 calculation alternatives to represent unsteady stormwater sewer flows. *Journal of Hydraulic Engineering*, 146(7), 04020046. https://doi.org/10.1061/(ASCE)HY.1943-7900.0001762
- Rossman, L. A. (2009). Orifice vs weir stability. *OpenSWMM Knowledge Base*, Topic 4036 (November 26, 2009). https://www.openswmm.org/Topic/4036/orifice-vs-weir-stability
- Rossman, L. A. (2017). *Storm Water Management Model Reference Manual, Volume II – Hydraulics* (EPA/600/R-17/111). U.S. Environmental Protection Agency.
- Rossman, L. A., Dickinson, R. E., Schade, T., Chan, C. C., Burgess, E., Sullivan, D., & Lai, F.-H. (2004). SWMM 5 - the next generation of EPA's Storm Water Management Model. *Journal of Water Management Modeling*. https://doi.org/10.14796/jwmm.r220-16
- The mathlib Community (2020). The Lean mathematical library. In *Proceedings of CPP 2020* (pp. 367–381). ACM. https://doi.org/10.1145/3372885.3373824
- Tong, H., Hao, R., Ju, L., & Xin, L. (2026). Machine-checked equivalence and network compression for structure-preserving compilation: A Lean 4 formalization of the Xinanjiang model. *Preprints.org* (MDPI AG; posted 2026-12-02, preprint, not peer-reviewed). https://doi.org/10.20944/preprints202612.0183.v1
- Tryby, M. E., Buahin, C. A., McDonnell, B. E., Knight, W. J., Fortin-Flefil, J., VanDoren, M., Eckenwiler, S., & Boyer, H. (2024). Intelligent control of combined sewer systems using PySWMM—A Python wrapper for EPA's Stormwater Management Model. *Environmental Modelling & Software*, 179, 106114. https://doi.org/10.1016/j.envsoft.2024.106114
- U.S. Army Corps of Engineers, Hydrologic Engineering Center (2026). *HEC-RAS 1D Technical Reference: Hydraulic Computations through Gated Spillways* and *Pipe Network Hydraulic Structures*. https://www.hec.usace.army.mil/confluence/rasdocs/ras1dtechref/latest/modeling-gated-spillways-weirs-and-drop-structures/hydraulic-computations-through-gated-spillways
- U.S. Environmental Protection Agency (2023). *Storm Water Management Model (SWMM), Version 5.2.4* (`USEPA/Stormwater-Management-Model`, commit `07c371f8`; repository now archived read-only). https://github.com/USEPA/Stormwater-Management-Model
- U.S. Environmental Protection Agency (2024). *SWMM Numerical Regression Test Suite (`USEPA/swmm-nrtestsuite`)*, tag `v2.5.0-dev` (commit `d23f9d6`; repository archived read-only). https://github.com/USEPA/swmm-nrtestsuite
- USEPA/Stormwater-Management-Model Contributors (2026). Issue #248: *[BUG] Submerged side orifice: discharge decreases as upstream head rises past the crown* (repository now archived read-only). https://github.com/USEPA/Stormwater-Management-Model/issues/248
- Villemonte, J. R. (1947). Submerged-weir discharge studies. *Engineering News-Record*, 139(26), p. 54 (running volume p. 866 as cited in Rossman, 2017; end page not independently verified).
