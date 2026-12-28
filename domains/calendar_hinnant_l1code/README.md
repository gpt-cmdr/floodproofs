# FloodLean Domain: `domains/calendar_hinnant_l1code` (`FloodLeanCalendarHinnant`)

> **Epistemic status: `HYPOTHESIS` (local Tier B + WSL2 `bubblewrap --paranoid` witness; Tier A CI and cross-family audit pending).**
> All 23 frozen theorems compiled locally with Lean `v4.36.0` on WSL2 Linux (`lake build --wfail`, and `GATE_PARANOID=1 bash gate/gate.sh` under `bubblewrap` with `lake comparator --paranoid`), and `scripts/regen_extract.py` verified byte-identical extraction on Linux from two separate scratch directories. **Status stays `HYPOTHESIS` until (a) Linux Tier A CI (`verify-domain.yml`: clean-room `git archive` + `bubblewrap --paranoid` + SLSA attestation) and `verify-l1code-calendar-hinnant.yml` pass on this package, and (b) the cross-family adversarial audit closes with `0` Blockers and `0` Majors.**
>
> **Target public status label (NOT attached until the gates above pass):** **`KERNEL-VERIFIED (EXTRACTED SAFE-RUST, INTEGER SEMANTICS, nightly MIR)`** for the 23 frozen statements below. That label covers only the extracted Lean definitions of the functions listed below, through the trust base listed below. It **never** upgrades any `L2`–`L4` claim, it is **not** a statement that "fast-dss" or "fast-hdf" "is formally verified", and it says nothing about any function outside the extracted closure (in particular not about `CivilTimestamp::new`, `from_ms_since_epoch`, the stamp parsers or any HDF5/DSS reader).

FloodLean's second live **`L1-code`** domain pack: Lean `v4.36.0` theorems about **machine-extracted
Rust**, not about a hand-written model. Howard Hinnant's proleptic-Gregorian civil-date algorithms
as they ship in two engines — the HEC time base of `ras-commander-fast-dss`
(`crates/dss-core/src/time.rs`, `i64`/`u32`) and the civil timestamp core of
`ras-commander-fast-hdf` (`src/hdf/time.rs`, `i32`/`u8`) — are translated by **Charon `0.1.338` →
Aeneas `nightly-2026.12.10-0a8562f`** into Lean, and the theorems below are proved over that
generated code.

Attribution: William M. Katzenmeyer, P.E., C.F.M. (ORCID: [0009-0009-3288-8204](https://orcid.org/0009-0009-3288-8204)), CLB Engineering Corporation.

## How the `L1-code` rung is reached

| Step | What happens | Trust |
| :--- | :--- | :--- |
| `rust_src/src/time.rs` | byte-identical copy of `fast-dss` `crates/dss-core/src/time.rs` at `b0615c40` (SHA-256 `b1f68b06…`) | the copy is checked by hash, CI-enforced |
| `rust_src/src/hdf_civil.rs` | verbatim line ranges `20`, `43-54`, `61-93`, `132-138`, `156` of `fast-hdf` `src/hdf/time.rs` at `7e9428b3` (file SHA-256 `0d1ca90b…`), between marker lines | each segment hash pinned in `spec/extract.lock` and checked by `scripts/check_l1code_hygiene.py` (line-by-line against upstream with `--upstream-hdf`) |
| `rustc nightly-2026-11-25` → MIR | Charon reads the compiler's MIR of the crate | **trusted** (rustc) |
| Charon `0.1.338` (`3f69bd9f`, the copy bundled in the Aeneas tarball) | MIR → `.llbc`, from the roots `calendar_hinnant::{time,hdf_civil}`, with the nine `#[derive]` impls of `CivilTimestamp` excluded | **trusted** (translator) |
| Aeneas `nightly-2026.12.10-0a8562f` | `.llbc` → `FloodLeanCalendarHinnant/Extracted/{Types,Funs}.lean` + `spec/generated/FunsExternal_Template.lean` | **trusted** (translator + its `Std` library models of `i64`/`i32` `+ - * / %`, `as` casts, `i64::from(i32)`, `i64::from(bool)`) |
| `FloodLeanCalendarHinnant/Extracted/FunsExternal.lean` | the **Trusted Core Model Surface**: 5 hand-written *definitions* (no axioms) for the `core` items Aeneas leaves external (`<i64 as From<u8>>`, `<i64 as From<u16>>`, `<i64 as From<u32>>`, `i64::div_euclid`, `i64::rem_euclid`) | **trusted**, reviewed as a model file; name/pattern parity with the template is checked by `scripts/check_l1code_hygiene.py` |
| `Proof/`, `Witness/` | hand-written proofs over the extracted definitions | **checked** by the Lean kernel (`lake build --wfail`, `leanchecker`, `lake comparator --paranoid` in Tier A) |

`Types.lean` and `Funs.lean` are **never hand-edited**: `scripts/regen_extract.py` re-runs the
pinned extractor and requires a byte-identical result, and
`.github/workflows/verify-l1code-calendar-hinnant.yml` does so on every PR touching this pack.

## Frozen theorem suite (13 headline + 10 point checks)

Every statement except H3/H13 is an Aeneas Hoare triple `f x ⦃ r => P r ⦄`, which **includes**
`f x = ok _`: no panic, no `i64` overflow trap, no division by zero, termination. H3/H13 are stated
for the results of calls that returned `ok`. Notation: `ValidDate y m d` = year `1..=9999`, month
`1..=12`, day `1..=` Gregorian month length; `InDayRange z` = `-719162 ≤ z ≤ 2932896` (the day
counts of `0001-01-01` and `9999-12-31`); `ValidTimestamp t` = valid date plus `hour ≤ 23`,
`minute ≤ 59`, `second ≤ 59`, `millisecond ≤ 999` (what `CivilTimestamp::new` accepts).

| # | Theorem (`FloodLeanCalendarHinnant.`) | Extracted function(s) | Statement |
| :-: | :--- | :--- | :--- |
| H1 | `civil_from_days_days_from_civil` | `time::days_from_civil`, `time::civil_from_days` | `ValidDate y m d ⇒` the day count `z` is in range and `civil_from_days z = ok (y, m, d)` |
| H2 | `days_from_civil_civil_from_days` | same | `InDayRange z ⇒` `civil_from_days z` is a `ValidDate` whose `days_from_civil` is `ok z` (onto the range) |
| H3 | `days_from_civil_strict_mono` | `time::days_from_civil` | on valid dates: lexicographic `DateLt ⇔ z₁ < z₂` (strict order isomorphism) |
| H4 | `ymd_to_julian_julian_to_ymd` | `time::ymd_to_julian`, `time::julian_to_ymd` | HEC julian round trip (offset `25_568`, day 1 = 1900-01-01) |
| H5 | `split_hec_seconds` | `time::hec_seconds`, `time::split` | `|j| ≤ 10^12`, `0 ≤ s < 86400 ⇒ split (hec_seconds j s) false = (j, s)`, and also with `end_of_day` when `s ≠ 0` |
| H6 | `hec_seconds_24h` | same | HEC `24:00`: `hec_seconds j 86400 = hec_seconds (j+1) 0`; `split` gives `(j, 86400)` with `end_of_day`, `(j+1, 0)` without |
| H7 | `hdf_days_from_civil_agrees` | `hdf_civil::days_from_civil`, `time::days_from_civil` | cross-engine: on valid dates both succeed with the SAME day count |
| H8 | `hdf_civil_from_days_days_from_civil` | `hdf_civil::{days_from_civil,civil_from_days}` | `fast-hdf` round trip on valid dates |
| H9 | `leap_spec` | `hdf_civil::leap` | for EVERY `i32` year: `leap y = true ⇔` Gregorian leap year (century rule) |
| H10 | `days_in_month_spec` | `hdf_civil::days_in_month` | for every `i32` year and month `1..=12`: the Gregorian month length |
| H11 | `ms_since_epoch_spec` | `CivilTimestamp::ms_since_epoch` | on valid timestamps: no overflow, `= days·86_400_000 + ((h·3600 + mi·60 + s)·1000 + ms)` |
| H12 | `ms_since_epoch_roundtrip` | `ms_since_epoch`, `hdf_civil::civil_from_days` | the integer core of `from_ms_since_epoch` (`/`, `%` by `86_400_000`, `civil_from_days`, field split) recovers every field |
| H13 | `ms_since_epoch_strict_mono` | `ms_since_epoch` | on valid timestamps: lexicographic 7-field order `⇔ ms_a < ms_b` |
| P1 | `days_from_civil_epoch_zero` | `time::days_from_civil` | `1970-01-01 ↦ 0` |
| P2 | `days_from_civil_hec_epoch` | `ymd_to_julian`, `days_from_civil` | `1900-01-01 ↦` HEC julian `1` and day `-25567` |
| P3 | `leap_year_1900_false` | `hdf_civil::leap` | `leap 1900 = false` |
| P4 | `leap_year_2000_true` | `hdf_civil::leap` | `leap 2000 = true` |
| P5 | `feb28_to_mar1_1900` | `time::days_from_civil` | `1900-02-28 → 1900-03-01` is 1 day |
| P6 | `feb28_to_mar1_2000` | `time::days_from_civil` | `2000-02-28 → 2000-03-01` is 2 days |
| P7 | `ms_since_epoch_point_0001` | `ms_since_epoch` | `0001-01-01T00:00:00.000 ↦ -62_135_596_800_000` |
| P8 | `ms_since_epoch_point_1970` | `ms_since_epoch` | `1970-01-01T00:00:00.000 ↦ 0` |
| P9 | `ms_since_epoch_point_2000_leap_day` | `ms_since_epoch` | `2000-02-29T23:59:59.999 ↦ 951_868_799_999` |
| P10 | `ms_since_epoch_point_9999` | `ms_since_epoch` | `9999-12-31T23:59:59.999 ↦ 253_402_300_799_999` (largest valid timestamp) |

Hypothesis bundles (`spec/headline.txt`, audited by `gate/AxiomAudit.lean`): `ValidDate` (witness
`validDate_witness`: `2000-02-29`, a Feb 29 that exists only by the 400-year rule), `InDayRange`
(witness `inDayRange_witness`: both ends of the range) and `ValidTimestamp` (witness
`validTimestamp_witness`: `9999-12-31T23:59:59.999`, every field at its bound). The point checks are
derived from the Part B/C theorems, because the extracted globals `time::DAY` and
`hdf_civil::MS_PER_DAY` are `irreducible` and the kernel does not evaluate the extracted bodies by
`rfl`.

How the proofs work (`Proof/CalendarHinnant.lean`, `Proof/Hinnant.lean`): Part B shows, by
Aeneas `step*`, that each extracted function computes an exact-integer model (`Hinnant.dfc`,
`Hinnant.cfdY/cfdM/cfdD`); Rust's truncating `/` and `%` are identified with `Int` `/` and `%`
through the nonnegativity of their dividends, and the casts `as u32` / `as u8` are discharged with
the model facts `Hinnant.cfd_dec` / `Hinnant.month_dec`. `Proof/Hinnant.lean` proves the model
theorems over `Int` (era decomposition, `F (y) = 365y + ⌊y/4⌋ − ⌊y/100⌋ + ⌊y/400⌋`, month tables)
with no reference to the extracted code.

`#print axioms` on all 23 frozen theorems (`spec/PrintAxioms.lean`) lists only `propext`,
`Classical.choice`, `Quot.sound`; `0` `sorry` outside `Challenge/`, `0` `native_decide`,
`0` `axiom` in the library (Aeneas-emitted or in `FunsExternal.lean`).

## Trust Base & What Lean Does NOT Prove (`domains/calendar_hinnant_l1code`)

| Aspect | Covered? | Scope Note |
| :--- | :---: | :--- |
| The stable release binaries of `fast-dss` / `fast-hdf` compute these functions | No | The theorems are about the `rustc nightly-2026-11-25` **MIR** of the pinned sources as translated by Charon/Aeneas. Codegen, LLVM, the stable toolchain the engines ship with, and the release profile are outside. The upstream unit tests (`epoch_and_known_dates`, `twenty_four_hundred_round_trips`, the `fast-hdf` time-axis tests) are `L2`-style evidence on the shipping toolchain. |
| Charon and Aeneas translate the MIR faithfully | No (trusted) | Translator correctness is assumed. Mitigations: deterministic byte-identical regeneration in CI, and fail-closed rejection of any `Generated the partial file` / `Ignoring the body of` / `[Error]` output. |
| Aeneas `Std` models (`i64`/`i32` arithmetic and `/` `%` semantics, `as` casts, `From<i32>`, `From<bool>`) | No (trusted) | Part of the pinned Aeneas Lean library (`lake-manifest.json`, rev `0a8562fa`). |
| The five `core` models in `Extracted/FunsExternal.lean` | No (trusted) | Hand-written definitions mirroring `core` docs (`From<u8/u16/u32> for i64` is zero-extension; `div_euclid`/`rem_euclid` are `Int.ediv`/`Int.emod`, failing on a zero divisor and on `i64::MIN` by `-1`); they add no axiom. Their names and `@[rust_fun]` patterns must match the machine-generated template. |
| The nine derived impls of `CivilTimestamp` (`Debug`, `Clone`, `Copy`, `PartialEq`, `StructuralPartialEq`, `Eq`, `Hash`, `PartialOrd`, `Ord`) | No | Excluded from the translation (`--exclude`, `spec/extract.lock`); in particular the derived `Ord` (field-lexicographic) is not proved to agree with `ms_since_epoch` order — H13 proves the order isomorphism for the *specification* `TimestampLt`, which states the same lexicographic order. |
| `CivilTimestamp::new` (validation), `from_ms_since_epoch` (its `Result`/`Error` wrapping), `Display`, the stamp parsers, `TimeEpoch` handling and every HDF5 / DSS reader | No | Outside the verbatim segments. `ValidTimestamp` is a *hypothesis* mirroring what `new` accepts; H12 proves only the integer core of `from_ms_since_epoch`. |
| Dates outside `0001..=9999` and `|julian| > 10^12` | No | Out of the stated hypotheses (H9 `leap_spec` and H10 `days_in_month_spec` hold for every `i32` year). |
| Time zones, DST, leap seconds | Not applicable | The modules are zone-less civil time by design; no such rule exists in the code or the theorems. |
| Floating-point behaviour | Not applicable | The modules and the extracted files contain no `f32`/`f64`/`Float` (checked by `scripts/check_l1code_hygiene.py`). |
| `L2`–`L4` claims, solution verification, physical validation, engineering approval | No | `L1-code` never upgrades `L2`–`L4`, and never supports the sentence "the engine is formally verified". |

## Package layout

- `rust_src/` — pinned crate `calendar_hinnant` (`src/time.rs` byte-identical to `fast-dss` `b0615c40`; `src/hdf_civil.rs` verbatim segments of `fast-hdf` `7e9428b3`; `src/lib.rs`, `Cargo.toml`, `Cargo.lock` harness; `README.md`).
- `spec/extract.lock` — every extraction pin: source and segment SHA-256, Aeneas release + tarball SHA-256, bundled Charon `0.1.338 3f69bd9f`, `rustc nightly-2026-11-25`, exact command lines, roots and excludes, fail-closed patterns, expected SHA-256 of `.llbc`, `Types.lean`, `Funs.lean`, template.
- `spec/generated/FunsExternal_Template.lean` — Aeneas's template of external functions (machine output, outside the Lean library, frozen).
- `FloodLeanCalendarHinnant/Extracted/{Types,Funs}.lean` — machine output, unedited; `FunsExternal.lean` — Trusted Core Model Surface.
- `FloodLeanCalendarHinnant/Spec/CalendarHinnant.lean` — `IsLeapYear`, `monthLength`, `ValidDate`, `DateLt`, `minDay`/`maxDay`, `InDayRange`, `ValidTimestamp`, `TimestampLt`, `ts`, and the Abstraction & Placeholder Ledger.
- `Challenge/CalendarHinnant.lean`, `Challenge.lean` — frozen statements with `sorry`, checked by `lake comparator`.
- `FloodLeanCalendarHinnant/Proof/Hinnant.lean` — exact-integer model theorems; `FloodLeanCalendarHinnant/Proof/CalendarHinnant.lean` — extraction-to-model lemmas and the 13 headline proofs (proof-plan header, `first_unjustified_step:`); `FloodLeanCalendarHinnant/Witness/CalendarHinnant.lean` — bundle witnesses and point checks; `Solution.lean` — import root.
- `comparator.json`, `spec/headline.txt`, `spec/PrintAxioms.lean`, `spec/SHA256SUMS.txt` — frozen manifest (LF-only, enforced by `.gitattributes`).
- `scripts/regen_extract.py` — Linux regeneration check; `scripts/check_l1code_hygiene.py` — stdlib hygiene checks.

`Spec/CalendarHinnant.lean` and `Proof/Hinnant.lean` are Lean `module` files (the latter imports
`Mathlib.Tactic.IntervalCases`, which Lean `v4.36.0` only imports warning-free from a module).

## Reproduce

```bash
# Linux x86_64 only (no Windows build of Charon/Aeneas exists):
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src
curl -fsSLO https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.10-0a8562f/aeneas-linux-x86_64.tar.gz
echo "d6234cb3ce6ed4e634c6983e45defbc9f78003665d1f3a073e0c8428ef3f64c8  aeneas-linux-x86_64.tar.gz" | sha256sum -c
mkdir aeneas && tar -xzf aeneas-linux-x86_64.tar.gz -C aeneas
python3 -I -B domains/calendar_hinnant_l1code/scripts/regen_extract.py --aeneas-bin "$PWD/aeneas"

# Any OS with Lean v4.36.0 (elan):
cd domains/calendar_hinnant_l1code
lake exe cache get && lake build --wfail FloodLeanCalendarHinnant Solution
lake env lean spec/PrintAxioms.lean > print-axioms.log
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/check_l1code_hygiene.py --axioms-from print-axioms.log
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanCalendarHinnant

# Optional: re-check the verbatim upstream segments against checkouts at the locked commits:
python -I -B scripts/check_l1code_hygiene.py \
  --upstream-hdf <fast-hdf>/src/hdf/time.rs --upstream-dss <fast-dss>/crates/dss-core/src/time.rs
```

## Verification record (local, 2026-12-11; not a registry receipt)

Local gate runs on the introducing working tree. WSL2 Ubuntu, Lean 4.36.0, bubblewrap 0.9.0:

| Gate | Result |
|---|---|
| `scripts/regen_extract.py` (two independent temp dirs) | `regen-extract: PASS (byte-identical .llbc, Types.lean, Funs.lean, FunsExternal_Template.lean; 0 fail-closed messages)` (both runs) |
| `GATE_PARANOID=1 bash gate/gate.sh` | `GATE PASS`: build 3627 jobs `--wfail`; AxiomAudit `audited 1391 declarations in FloodLeanCalendarHinnant, 3 headline theorems, 0 failures`; `replayed 7 modules`; `lake comparator` in bwrap: con-leche, con-ron and Lean default kernel accept the solution (7492 declarations) |
| `#print axioms` (23 frozen theorems) | each `[propext, Classical.choice, Quot.sound]` |
| `scripts/check_l1code_hygiene.py` (static + `--axioms-from`) | `PASS (i-vii)` |
| `sha256sum --check --strict spec/SHA256SUMS.txt` | all entries `OK` |

`COMPARATOR_THEOREMS_SHA256=ed653cb6ea7d234e2eba3dadf3c6c0e3625d8cac6e4ce888eac0dff3fc717cd1`.
`FORMAL_TREE_SHA256` covers this README, so it cannot be recorded here. It is in the introducing
commit message.
Tier A in CI
(`verify-domain.yml`: `git archive` source, SLSA attestation) and the
`verify-l1code-calendar-hinnant.yml` jobs have not run yet. This pack remains **`HYPOTHESIS`** with
no Tier A registry receipt until those gates and the cross-family audit pass.
