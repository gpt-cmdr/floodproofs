# FloodLean Domain: `domains/subdomain_interface` (`FloodLeanSubdomainInterface`)

Standalone Lean `v4.36.0` + Mathlib `v4.36.0` package and paired standalone `L1` model-level probe suite for **2D hydraulic domain decomposition / subdomaining**: conservative interface exchange across subdomain partitions, monotone (M-matrix) one-way breakout validity, and alternating-Schwarz overlap contraction together with the `C5` flow-reversal / backwater counterexample to one-way (non-iterated) breakout. The package is isolated with its own `lakefile.toml`, `lake-manifest.json`, `comparator.json`, `spec/headline.txt`, and `spec/SHA256SUMS.txt`.

> **Epistemic status: `HYPOTHESIS` (analytical `L1` model pack; local compile only; exploratory compiled-engine `L2` ledger exercised for `InterfaceFluxConservation` on `ras-commander-fast-unsteady @ 25f84f70`; full Track 2/3 gate and Tier A CI pending).**
> All modules were compiled locally on a Windows authoring host with Lean `v4.36.0` (`lake build --wfail`, `0` errors, `0` warnings), audited by `gate/AxiomAudit.lean` (143 declarations, 31 headline triples, `0` failures; standard three axioms only), and replayed through `lake env leanchecker`. Each of the 12 leaf modules (3 Spec, 3 Proof, 3 Witness, 3 Challenge) plus the `Solution` root passes when checked on its own, and `leanchecker --fresh Challenge` and `leanchecker --fresh Solution` both pass as full replays (Mathlib included). On this host, a non-fresh `leanchecker` call naming several modules at once, or naming the declaration-free `Challenge` root, crashes with an access violation; trivial synthetic modules reproduce the crash, so it is a host-tool defect rather than a property of this package. `lake comparator --paranoid` was not run locally. Exploratory compiled-engine `L2` interface/storage ledgers have been run for `InterfaceFluxConservation` against `ras-commander-fast-unsteady main @ 25f84f70` (see [`docs/KERNEL_ACCEPTANCE_VS_STATEMENT_FIDELITY.md`](../../docs/KERNEL_ACCEPTANCE_VS_STATEMENT_FIDELITY.md)), while compiled `L2` parity for `OneWaySubdomainMonotonicity`, `SchwarzOverlapContraction`, multi-mesh coupling, and full Track 2/3 gate closure remains pending. **Status stays `HYPOTHESIS` until Linux Tier A CI (`bubblewrap --paranoid` + `lake comparator --paranoid` + SLSA attestation) runs on this package and a fresh-context cross-family audit closes with `0` Blockers and `0` Majors.** The public `KERNEL-VERIFIED (EXACT ARITHMETIC)` label is not attached yet.

**Author & Attribution:** William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation (ORCID: [`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204)).
**Dual Licensing:** Lean specifications, proofs, witnesses, and Python probes are **MIT** (`LICENSE`); this documentation is **CC-BY-4.0** (`LICENSE-DOCS`).

---

## Frozen Theorem Suites (37 Theorems, 6 Hypothesis Bundles, 6 Witnesses)

| Module | Theorems | `L1` Exact Arithmetic | Standalone `L1` model probes | Compiled-engine `L2` | `L3` / `L4` |
| :--- | :---: | :--- | :--- | :---: | :---: |
| **`InterfaceFluxConservation`** (skew-symmetric interface flux → exact discrete global and per-subdomain mass balance) | **10** | Compiled locally; Tier A pending | 4/4 PASS | **Exercised on `ras-commander-fast-unsteady main @ 25f84f70`** (2-cell & 4-cell 2-subdomain compiled `L2` ledger; see [`docs/KERNEL_ACCEPTANCE_VS_STATEMENT_FIDELITY.md`](../../docs/KERNEL_ACCEPTANCE_VS_STATEMENT_FIDELITY.md)) | Not yet attempted |
| **`OneWaySubdomainMonotonicity`** (discrete maximum principle, comparison & perturbation bound, zero-backwater one-way decoupling) | **10** | Compiled locally; Tier A pending | 4/4 PASS | Pending | Not yet attempted |
| **`SchwarzOverlapContraction`** (`ρ = a(1 − b) / (b(1 − a))`, geometric decay, overlap monotonicity, `C5` flow-reversal counterexample) | **17** | Compiled locally; Tier A pending | 4/4 PASS | Pending | Not yet attempted |

### Theorem families

- **Interface-flux conservation (`IF.1`–`IF.10`).** Under `SkewInterfaceExchange q dt` (`q i j = -q j i`): the double face-flux sum vanishes (`flux_double_sum_zero`); total volume change equals `dt` times external forcing (`global_mass_conservation`); interface fluxes are antisymmetric (`interfaceFlux_antisymm`) with zero self-exchange (`interfaceFlux_self_zero`); every subdomain balance closes using only its own forcing and its fluxes to the *other* subdomains (`subdomain_balance`); all interface fluxes cancel (`interface_fluxes_cancel`); subdomain balances sum to the global balance (`partition_global_conservation`). Without a named hypothesis bundle: `subdomain_sum_volume`, `netOutflow_fiberwise`, and the counterexample `nonskew_interface_creates_mass` showing that a one-sided interface hand-off can destroy one unit of volume (breaking the conservation guarantee; skew-symmetry is necessary for pairwise face cancellation, though aggregate global mass can still balance on three or more cells if mismatched face errors cancel).
- **Monotone one-way breakout (`OW.1`–`OW.10`).** For a Z-matrix interior operator with row sums `≥ γ > 0` (`MonotoneSubgridOperator`): inverse positivity (`monotone_operator_nonneg`), `l_inf` stability `|x i| ≤ M / γ` (`monotone_operator_sup_bound`), injectivity. With non-negative interface coupling (`OneWayBreakoutValid`): comparison `δhΓ ≥ 0 → δh ≥ 0` (`breakout_comparison`) paired with the exact magnitude bound `0 ≤ δh ≤ β δ / γ` (`breakout_perturbation_bound`), and uniqueness. Zero backwater coupling gives exact one-way decoupling at fixed `A` and `r` (`zero_backwater_decoupling`); with the directional negative-characteristic model weight `κ * max 0 (c − u)` (`c > 0`, `κ ≥ 0`), `u ≥ c` (`SupercriticalOutflow`, including the critical endpoint `u = c` where one characteristic is stationary) makes the weight vanish (`supercritical_backwater_zero`, `supercritical_one_way_exact` at fixed `A`, `r`, and coupling inputs), whereas for strictly positive scale `κ > 0` any `u < c` keeps it strictly positive (`subcritical_backwater_active`).
- **Alternating Schwarz and `C5` (`SC.1`–`SC.12`, `C5.1`–`C5.5`).** For `0 < a < b < 1` (`OverlapValid`): `0 < ρ < 1`, one sweep is `g ↦ ρ g`, `g_k = ρ^k g₀`, `|g_k| ≤ ρ^k |g₀|`, strict decrease, the field error on both subdomains is bounded by `ρ^k |g₀|`, the error falls below any tolerance in finitely many sweeps, and moving either endpoint outward or strictly widening the overlap by nested inclusion (`[a, b] ⊂ [a', b']`) strictly reduces `ρ` (`schwarzRho_strictAnti_right`, `schwarzRho_strictMono_left`, `schwarzRho_overlap_monotone`); zero overlap at an interior point gives `ρ = 1` (`schwarzRho_no_overlap`). Under `FlowReversalScenario` (design tailwater below the upstream stage, actual tailwater above it) the interface flux reverses sign (`flow_reversal_flux_sign`), the one-way interface stage error is exactly `xΓ (hT − hT₀)` and strictly exceeds the explicit lower bound `xΓ (hT − hU) > 0` (`one_way_stage_error_exact`, `one_way_stage_error_lower_bound`); the explicit instance `hU = 1, hT₀ = 0, hT = 2, xΓ = 1/2` gives stage `1/2` vs exact `3/2` and flux `+1` vs `−1` (`one_way_breakout_fails_explicit`); and overlapping Schwarz drives the Schwarz interface trace error at `x = b` (`|schwarzIter a b g₀ k|`, and hence the reconstructed field error everywhere via `SC.7`) below that irreducible one-way stage error at `xΓ` (`schwarz_beats_one_way_breakout`).

### Package layout

- `FloodLeanSubdomainInterface/Spec/` — Frozen trusted definitions, each with a FloodLean v2.2 **Abstraction & Placeholder Ledger**.
- `Challenge/` & `Challenge.lean` — Frozen theorem statements (`sorry` stubs) checked by `lake comparator`.
- `FloodLeanSubdomainInterface/Proof/` — Zero-`sorry` proofs with proof-plan headers and `first_unjustified_step:` lines.
- `FloodLeanSubdomainInterface/Witness/` — Non-vacuity witnesses for all six hypothesis bundles (2-cell skew interface flux `3/2`; operator `[[2, −1], [−1, 2]]` with `γ = 1`; breakout solution `h = (1/3, 2/3)`; Froude-2 interface; overlap `[1/3, 2/3]` with `ρ = 1/4`; `C5` instance with stage error `1`).
- `probes/probe_subdomain_interface.py` — Standalone deterministic `L1` model-level probes (exact `fractions.Fraction` arithmetic plus labelled float magnitude probes). **These are not compiled-engine `L2` tests.**
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifest (`SHA256SUMS.txt` also pins `lean-toolchain` and `lake-manifest.json`).

---

## Abstraction & Placeholder Ledger Summary (FloodLean v2.2 §1 Rule 8)

Every abstract parameter, skipped branch, and boundary override declared in the three `Spec/*.lean` headers is paired with a standalone `L1` model probe in `probes/probe_subdomain_interface.py`. Rows for `InterfaceFluxConservation` also record exploratory compiled-engine `L2` observations against `ras-commander-fast-unsteady main @ 25f84f70`; compiled-engine `L2` verification for the remaining rows (`OneWaySubdomainMonotonicity`, `SchwarzOverlapContraction`, and multi-mesh/async coupling) remains pending, and full Track 2/3 engine gate closure is not claimed.

| Module | Placeholder / Omitted Mechanism | Kind | Paired `L1` model probe | Observed `L1` outcome | Compiled-engine `L2` status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `InterfaceFluxConservation` | Exact face flux `q i j`, external forcing `b` | `abstract-input` | `probe_if_skew_conservation_exact` | 30-cell mesh, 3 strip subdomains: global defect `0`, subdomain-balance defect `0`, `Q_st + Q_ts = 0`, `∑ Q = 0` (exact) | **Compiled `25f84f70` (`faer`):** shared-face orientation check `\|Q(S0→S1) + Q(S1→S0)\| = 0.0` (single stored `discharge[face]` read with opposite orientation signs `+1`/`-1`, not an independent two-sided flux calculation); matched 20-step zero-forcing control has `0.0 ft³` defect. **New boundary:** at `theta = 0.6`, `dw.rs:2020-2035` reports `FaceTerm::Interior` at end-of-step `z_final` rather than theta-weighted flux, giving exact equal-and-opposite per-subdomain offsets on `nd4` (`-1.072176 / +1.072176 ft³` with `-7.00e-14 ft³` global closure) and asymmetric offsets on `strict_v0p001_ref` (`-6.795040 / +6.856343 ft³`, combining with `+0.061304 ft³` global error) |
| `InterfaceFluxConservation` | Skew-symmetric interface (one shared flux value per face) | `abstract-input` | `probe_if_nonskew_interface_mass_creation` | `IF.10` replica gives `−1`; lagged interface estimate on the mesh gives nonzero defect `−dt ∑ (q_A − q_B)` | **Compiled `25f84f70` (`faer`):** single-mesh interior faces store one shared `discharge[face]` per face (opposite cell orientation signs `+1`/`-1`); multi-mesh lagged coupling remains pending |
| `InterfaceFluxConservation` | Asynchronous / sub-cycled subdomain time steps | `skipped-branch` | `probe_if_async_dt_interface_defect` | Defect `−1/2 = dt/2 (q0 − q1)` without a flux register; `0` when separately booked `in_B` matches time-integrated `out_A` | Pending (single-`dt` mesh only) |
| `InterfaceFluxConservation` | Post-update dry-cell positivity clamp (plus pass-0 wetting bypass & `Fenchel G1` skip) | `skipped-branch` | `probe_if_dry_clamp_mass_defect` | Exact skew update leaves `V0 = −1/5`; clamp creates `1/5` of mass | **Compiled `25f84f70` (`faer`, 20-step wet+drain `Suite C`, `θ=0.6`):** default accumulates `+5.284523 ft³` (`+110.1%`, step-priority attribution: `+0.394283` pass-0 bypass + `+4.890240` bed clamp); `fenchel_g1` drops `-0.60 ft³` (`-100%`) over 20 trickle steps (`Suite B1`, fixed on `908b4bbd`); `ND-4` (`conserve_drying = true`) closes global mass to `-7.00e-14 ft³` (`0.00%`) while introducing `38.7%–82.0%` max interface head-discharge mismatch `\|Q_rep - k*Δz_final\|` across Suites A, B1, and C |
| `OneWaySubdomainMonotonicity` | Frozen-coefficient interior operator `A` | `abstract-input` | `probe_ow_mmatrix_comparison_exact` | 20 random 8×8 monotone Z-matrices: `0 ≤ δh ≤ β δ / γ` in every trial (max ratio `0.628`) | Pending |
| `OneWaySubdomainMonotonicity` | Interface coupling `B ≥ 0`, row sums `≤ β` | `abstract-input` | `probe_ow_perturbation_magnitude_bound` | Bound attained exactly (`ratio == 1` asserted) and scales as `1/γ` down to `γ = 1e-6` | Pending |
| `OneWaySubdomainMonotonicity` | M-matrix sign structure | `abstract-input` | `probe_ow_nonmonotone_operator_falsifier` | `A = [[1, 1/2], [0, 1]]`: interface rise `+1` lowers cell 0 by `1/2` (comparison fails) | Pending |
| `OneWaySubdomainMonotonicity` | Characteristic speeds `u ± c` as given data | `abstract-input` | `probe_ow_froude_threshold_sweep` | At fixed `κ = 1, c = 1`, upstream sensitivity to a 3 m downstream change is `0` iff `u ≥ c` (`1.695` at `Fr = 0.5`, `0.076` at `Fr = 0.99`) | Pending |
| `OneWaySubdomainMonotonicity` / `SchwarzOverlapContraction` | Zero-backwater branch; `C5` design tailwater frozen by one-way breakout | `skipped-branch` / `startup-override` | `probe_c5_flow_reversal_backwater_counterexample` | Stage `1/2` vs exact `3/2`, flux `+1` vs `−1`; FD reach error `1 > 1/2` lower bound at `xΓ = 1/2`; overlapping Schwarz reaches `4.3e-13` in 23 sweeps | Pending |
| `SchwarzOverlapContraction` | 1D linear error equation, exact subdomain solves | `abstract-input` | `probe_sc_discrete_schwarz_rate_exact` | Discrete FD Laplace, overlap `[10/30, 20/30]`: every sweep ratio is exactly `1/4 = ρ` | Pending |
| `SchwarzOverlapContraction` | Overlap interval choice (centered nested sweep) | `abstract-input` | `probe_sc_overlap_width_sweep` | Centered overlaps at `x = 1/2`: width `0` gives `ρ = 1` (no contraction); nested widths `2..24/40` drop `ρ` `0.819 → 0.0625`, sweeps to `1e-10` fall `116 → 9` | Pending |
| `SchwarzOverlapContraction` | Nonlinear diffusive-wave conductance `K(h) = h^(5/3)` | `skipped-branch` | `probe_sc_nonlinear_diffusive_wave_rate` | Float implicit step (Picard convergence & assembled residual checked `< 1e-12`): observed sweep rate `≈ 0.200` vs linear `ρ = 0.444`; converges to `7.8e-15` (rate not covered by `L1`) | Pending |

---

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **IEEE-754 rounding, cancellation, and float accumulation of interface fluxes** | No | Exact real arithmetic (`ℝ`) only. `L4` float bounds not attempted. |
| **Asynchronous / sub-cycled subdomain time stepping and flux registers** | No (outside modelled branch) | `IF.*` assume one shared `dt` and one shared flux value per interface face; `probe_if_async_dt_interface_defect` shows the defect without a flux register. |
| **Wet/dry positivity clamps and guard tolerances** | No (outside modelled branch) | `probe_if_dry_clamp_mass_defect` quantifies clamp-created mass. |
| **Nonlinear conveyance, Picard/Newton outer loops, non-orthogonal-mesh corrections** | No | `OW.*` assume a frozen-coefficient monotone Z-matrix; `probe_ow_nonmonotone_operator_falsifier` shows comparison fails without the Z-sign. |
| **2D geometry, nonlinear diffusive-wave or full shallow-water Schwarz rates, inexact inner solves** | No | `SC.*` treat the 1D linear (Laplace) error equation with exact subdomain solves; `probe_sc_nonlinear_diffusive_wave_rate` reports the observed nonlinear rate as a float magnitude probe only. |
| **Real-world backwater, transcritical, or dry interfaces** | No | `C5` is an idealised steady linear reach; the characteristic-split backwater coupling `κ max(0, c − u)` is a modelling choice, not an engine-source anchor. |
| **Full engine-source parity for breakout / Schwarz / multi-mesh implementations** | No | Only exploratory single-mesh `InterfaceFluxConservation` ledgers against `ras-commander-fast-unsteady main @ 25f84f70` have been exercised; `OneWaySubdomainMonotonicity`, `SchwarzOverlapContraction`, multi-mesh coupling, and Stage 2 blind back-translation remain pending. |
| **Convergence on arbitrary real-world meshes, physical validation, or PE seal** | No | Code-verification support only (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B); never solution verification, physical validation, regulatory approval, or a Professional Engineer seal. |

---

## Literature context (public sources only)

- H. A. Schwarz (1870), *Ueber einen Grenzübergang durch alternirendes Verfahren*, Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich, 15, 272–286.
- P.-L. Lions (1988), *On the Schwarz alternating method. I*, in R. Glowinski, G. H. Golub, G. A. Meurant, and J. Périaux (eds.), First International Symposium on Domain Decomposition Methods for Partial Differential Equations, Society for Industrial and Applied Mathematics (SIAM), Philadelphia, PA, pp. 1–42, ISBN `0-89871-220-3` (no registered chapter DOI verified).
- V. Casulli (2009), *A high-resolution wetting and drying algorithm for free-surface hydrodynamics*, International Journal for Numerical Methods in Fluids, 60(4), 391–408, DOI [`10.1002/fld.1896`](https://doi.org/10.1002/fld.1896) (background on subgrid wetting and drying; positive row-sum and frozen-operator conditions in `OW.*` are this pack's own hypotheses).
- D. Yu (2010), *Parallelization of a two-dimensional flood inundation model based on domain decomposition*, Environmental Modelling & Software, 25(8), 935–945, DOI [`10.1016/j.envsoft.2010.03.003`](https://doi.org/10.1016/j.envsoft.2010.03.003).
- S. Hariri, S. Weill, J. Gustedt, and I. Charpentier (2022), *A balanced watershed decomposition method for rain-on-grid simulations in HEC-RAS*, Journal of Hydroinformatics, 24(2), 315–332, DOI [`10.2166/hydro.2022.078`](https://doi.org/10.2166/hydro.2022.078) (balanced watershed decomposition combining 2D subunit meshes with 1D channels and passing outflow from upstream to downstream units).
- W. L. Oberkampf and C. J. Roy (2010), *Verification and Validation in Scientific Computing*, Cambridge University Press, DOI [`10.1017/CBO9780511760396`](https://doi.org/10.1017/CBO9780511760396); ASME VVUQ 1-2022; NASA-STD-7009B (standards vocabulary).

Journal DOIs and Oberkampf & Roy (2010) were verified against Crossref during Audit 34; no `.bib` file is shipped with this domain.

---

## Verification Commands

```bash
# Standalone L1 model probes (zero bytecode pollution):
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/subdomain_interface/probes/probe_subdomain_interface.py

# Local Lean build and audits (from domains/subdomain_interface after `lake exe cache get`):
lake build --wfail FloodLeanSubdomainInterface Solution
lake build Challenge
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanSubdomainInterface
sha256sum --check --strict spec/SHA256SUMS.txt

# Public Tier A (GitHub Actions Linux + bubblewrap --paranoid + SLSA Build Provenance):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/subdomain_interface
```
