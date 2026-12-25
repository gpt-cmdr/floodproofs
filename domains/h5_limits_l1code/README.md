# FloodLean Domain: `domains/h5_limits_l1code` (`FloodLeanH5Limits`)

FloodLean's first live **`L1-code`** domain pack: Lean `v4.36.0` theorems about **machine-extracted
Rust**, not about a hand-written model. The pure integer limit checks of the `fast-unsteady` HDF5
writer (`crates/fast-unsteady-h5/src/limits.rs`) are translated by **Charon `0.1.338` → Aeneas
`nightly-2026.12.10-0a8562f`** into Lean, and the theorems below are proved over that generated
code.

> **Epistemic status: `HYPOTHESIS` (local Tier B + WSL2 `bubblewrap --paranoid` witness; Tier A CI and upstream merge pending).**
> All 16 frozen theorems compiled locally with Lean `v4.36.0` (both native Windows and WSL2 Linux `bubblewrap --paranoid` with `lake comparator --paranoid`), and `scripts/regen_extract.py` verified byte-identical extraction on Linux. **Status stays `HYPOTHESIS` until (a) upstream `fast-unsteady` branch `refactor/h5-limits-aeneas-extractable` (`697dcfc9`) is merged, (b) Linux Tier A CI (`verify-domain.yml`: clean-room `git archive` + `bubblewrap --paranoid` + SLSA attestation) and `verify-l1code-h5-limits.yml` pass on this package, and (c) the cross-family adversarial audit closes with `0` Blockers and `0` Majors.**
>
> **Target public status label (not attached until the gates above pass):** **`KERNEL-VERIFIED (EXTRACTED SAFE-RUST, INTEGER SEMANTICS, nightly MIR)`** for the 16 frozen statements below. That label covers only the extracted Lean definitions of six functions of one module through the trust base listed below. It **never** upgrades any `L2`–`L4` claim, it is **not** a statement that "the engine is formally verified", and it says nothing about any function outside the extracted closure.

## How the `L1-code` rung is reached

| Step | What happens | Trust |
| :--- | :--- | :--- |
| `rust_src/src/limits.rs` | byte-identical copy of upstream branch `refactor/h5-limits-aeneas-extractable` (`697dcfc9`, shipping source once merged upstream; SHA-256 `0c41790e…`, pinned in `spec/extract.lock`) | the copy is checked by hash, CI-enforced |
| `rustc nightly-2026-11-25` → MIR | Charon reads the compiler's MIR of the crate | **trusted** (rustc) |
| Charon `0.1.338` (`3f69bd9f`, the copy bundled in the Aeneas tarball) | MIR → `.llbc`, restricted with `--start-from` to the six proved functions and what they call | **trusted** (translator) |
| Aeneas `nightly-2026.12.10-0a8562f` | `.llbc` → `FloodLeanH5Limits/Extracted/{Types,Funs}.lean` + `spec/generated/FunsExternal_Template.lean` | **trusted** (translator + its `Std` library models of `checked_*`, `saturating_add`, `Slice`, `usize`) |
| `FloodLeanH5Limits/Extracted/FunsExternal.lean` | the **Trusted Core Model Surface**: 4 hand-written *definitions* (no axioms) for `core` items Aeneas leaves external (`<usize as TryFrom<u64>>::try_from`, `Option::branch` for `?`, `FromResidual`, `Result::ok`) | **trusted**, reviewed as a model file; name/pattern parity with the template is checked by `scripts/check_l1code_hygiene.py` |
| `Proof/`, `Witness/` | hand-written proofs over the extracted definitions | **checked** by the Lean kernel (`lake build --wfail`, `leanchecker`, `lake comparator --paranoid` in Tier A) |

`Types.lean` and `Funs.lean` are **never hand-edited**: `scripts/regen_extract.py` re-runs the
pinned extractor and requires a byte-identical result, and `.github/workflows/verify-l1code-h5-limits.yml`
does so on every PR touching this pack.

## Frozen theorem suite (9 headline + 7 point checks)

Every statement is an Aeneas Hoare triple `f x ⦃ r => P r ⦄`, which **includes** `f x = ok _`:
no panic, no overflow trap, termination. `P` is exact (`⇔` where stated), so a weakened program
does not satisfy it.

| # | Theorem (`FloodLeanH5Limits.`) | Extracted function | Statement |
| :-: | :--- | :--- | :--- |
| H1 | `header_body_add_spec` | `header_body_add acc len` | `some v ⇒ v = acc + len + 6 ∧ v ≤ u32::MAX`; `none ⇔ acc + len + 6 > u32::MAX` (exact integers) |
| H2 | `heap_objects_add_spec` | `heap_objects_add t a` | result `= min (t + a) usize::MAX`, `t ≤ r`, `a ≤ r` (saturating, monotone, never wraps) |
| H3 | `heap_objects_exceed_spec` | `heap_objects_exceed t` | `true ⇔ t ≥ 65535` |
| H4 | `heap_guard_cannot_be_defeated` | `heap_objects_add` ; `heap_objects_exceed` | under `HeapSumAtLimit total added` (exact sum `≥ 65535`, even if it wraps `usize`) the combined guard returns `true` |
| H5 | `allocatable_len_spec` | `allocatable_len bytes` | `some n ⇒ n = bytes ≤ isize::MAX`; `none ⇔ bytes > isize::MAX` with `isize::MAX = 2^(w-1) - 1` for both pointer widths `w ∈ {32, 64}` |
| H6 | `element_count_spec` | `element_count shape` (2 loops) | `some n ⇒ n = ∏ shape ≤ u64::MAX`; `none ⇔ ∏ shape > u64::MAX`, for every slice |
| H7 | `element_count_zero_extent` | `element_count shape` | under `HasZeroExtent shape` (a zero extent at any position) the result is exactly `some 0` |
| H8 | `shape_byte_len_spec` | `shape_byte_len w shape` | `some n ⇒ n = w · ∏ shape ≤ u64::MAX`; `none ⇔ w · ∏ shape > u64::MAX`; scalar shape `None` has `∏ = 1` |
| H9 | `shape_byte_len_zero_elem_size` | `shape_byte_len 0 shape` | `some 0` for every shape, even one whose product overflows |
| P1 | `header_body_add_point_fits` | `header_body_add 0 0` | `= some 6` |
| P2 | `header_body_add_point_limit` | `header_body_add (u32::MAX − 6) 0` | `= some u32::MAX` |
| P3 | `header_body_add_point_reject` | `header_body_add (u32::MAX − 5) 0` | `= none` |
| P4 | `element_count_point_overflow` | `element_count [2^32, 2^32]` | `= none` |
| P5 | `element_count_point_exact` | `element_count [2^32 − 1, 2^32 + 1]` | `= some u64::MAX` |
| P6 | `element_count_point_zero_wins` | `element_count [u64::MAX, 0, u64::MAX]` | `= some 0` |
| P7 | `heap_guard_point` | guard on `40000 + 40000` | `= true` |

Hypothesis bundles (`spec/headline.txt`, audited by `gate/AxiomAudit.lean`): `HasZeroExtent`
(witness `hasZeroExtent_witness`: `[u64::MAX, 0, u64::MAX]`, whose nonzero extents overflow
together) and `HeapSumAtLimit` (witness `heapSumAtLimit_witness`: `40000 + 40000`, neither count
alone at the limit). The point checks are derived from the headline triples, because the
extracted globals are `irreducible` and do not reduce by `rfl`; together they show that both the
`some` and the `none` branch of every `⇔` statement is reachable through the extracted code.

`#print axioms` on all 16 frozen theorems (`spec/PrintAxioms.lean`) lists only `propext`,
`Classical.choice`, `Quot.sound`; `0` `sorry`, `0` `native_decide`, `0` `axiom` in the library
(Aeneas-emitted or in `FunsExternal.lean`).

## Trust Base & What Lean Does NOT Prove (`domains/h5_limits_l1code`)

| Aspect | Covered? | Scope Note |
| :--- | :---: | :--- |
| The stable `1.99.1` release binary of the engine computes these functions | No | The theorems are about the `rustc nightly-2026-11-25` **MIR** of `rust_src/src/limits.rs` as translated by Charon/Aeneas. Codegen, LLVM, the stable toolchain the engine ships with, and `overflow-checks` settings of the release profile are outside. The upstream unit tests and `tests/limits_refactor_equivalence.rs` (`L2`-style evidence) run on the shipping toolchain. |
| Charon and Aeneas translate the MIR faithfully | No (trusted) | Translator correctness is assumed. Mitigations: deterministic byte-identical regeneration in CI, and fail-closed rejection of any `Generated the partial file` / `Ignoring the body of` / `[Error]` output. |
| Aeneas `Std` models (`checked_add`, `checked_mul`, `saturating_add`, `Slice`, `usize` width, casts) | No (trusted) | Part of the pinned Aeneas Lean library (`lake-manifest.json`, rev `0a8562fa`). |
| The four `core` models in `Extracted/FunsExternal.lean` | No (trusted) | Hand-written definitions mirroring `core` docs; they add no axiom. Their names and `@[rust_fun]` patterns must match the machine-generated template. |
| Functions outside the extracted closure: `chunk_grid_count`, `chunk_ends_fit`, `btree_node_size`, `btree_total_bytes`, `dataspace_message_len`, `attribute_message_len`, `link_message_len`, `header_total_len`, `group_reserve`, `materialized_chunk_payload_len`, `file_offset_add`, `attr_value_len`, `attr_bytes_values_len`, `record_array_len` | No | Not extracted into this pack (`--start-from`). `btree_total_bytes` does not extract at all (`?` inside a `loop`); every other function of the module does, but has no theorem here. |
| The HDF5 writer, the encoder's `expect`, or any caller of these helpers uses them correctly | No | Only the helpers are in scope; their use by `writer::validate` / the encoder is upstream code, covered by upstream tests. |
| Floating-point behaviour | Not applicable | The module and the extracted files contain no `f32`/`f64`/`Float` (checked by `scripts/check_l1code_hygiene.py`). |
| `L2`–`L4` claims, solution verification, physical validation, engineering approval | No | `L1-code` never upgrades `L2`–`L4`, and never supports the sentence "the engine is formally verified". |

## Package layout

- `rust_src/` — pinned crate `h5_limits` (`src/limits.rs` byte-identical to upstream `697dcfc9`; `src/lib.rs`, `Cargo.toml`, `Cargo.lock` harness; `README.md`).
- `spec/extract.lock` — every extraction pin: source SHA-256, Aeneas release + tarball SHA-256, bundled Charon `0.1.338 3f69bd9f`, `rustc nightly-2026-11-25`, exact command lines, `--start-from` closure, fail-closed patterns, expected SHA-256 of `.llbc`, `Types.lean`, `Funs.lean`, template.
- `spec/generated/FunsExternal_Template.lean` — Aeneas's template of external functions (machine output, outside the Lean library, frozen).
- `FloodLeanH5Limits/Extracted/{Types,Funs}.lean` — machine output, unedited; `FunsExternal.lean` — Trusted Core Model Surface.
- `FloodLeanH5Limits/Spec/H5Limits.lean` — `prodOf`, `shapeProd`, the two hypothesis bundles, `rank2`/`rank3` shape literals, and the Abstraction & Placeholder Ledger.
- `Challenge/H5Limits.lean`, `Challenge.lean` — frozen statements with `sorry`, checked by `lake comparator`.
- `FloodLeanH5Limits/Proof/H5Limits.lean` — proofs (proof-plan header, `first_unjustified_step:`); `FloodLeanH5Limits/Witness/H5Limits.lean` — bundle witnesses and point checks; `Solution.lean` — import root.
- `comparator.json`, `spec/headline.txt`, `spec/PrintAxioms.lean`, `spec/SHA256SUMS.txt` — frozen manifest (LF-only, enforced by `.gitattributes`).
- `scripts/regen_extract.py` — Linux regeneration check; `scripts/check_l1code_hygiene.py` — stdlib hygiene checks.

## Reproduce

```bash
# Linux x86_64 only (no Windows build of Charon/Aeneas exists):
rustup toolchain install nightly-2026-11-25 --profile minimal -c rustc-dev,llvm-tools,rust-src
curl -fsSLO https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.10-0a8562f/aeneas-linux-x86_64.tar.gz
echo "d6234cb3ce6ed4e634c6983e45defbc9f78003665d1f3a073e0c8428ef3f64c8  aeneas-linux-x86_64.tar.gz" | sha256sum -c
mkdir aeneas && tar -xzf aeneas-linux-x86_64.tar.gz -C aeneas
python3 -I -B domains/h5_limits_l1code/scripts/regen_extract.py --aeneas-bin "$PWD/aeneas"

# Any OS with Lean v4.36.0 (elan):
cd domains/h5_limits_l1code
lake exe cache get && lake build --wfail FloodLeanH5Limits Solution
lake env lean spec/PrintAxioms.lean > print-axioms.log
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/check_l1code_hygiene.py --axioms-from print-axioms.log
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanH5Limits
```

On native Windows the Aeneas Lean library has no release archive, so Lake builds it from source
and a cold `lake build --wfail` exits 1 solely on the upstream `aeneas:extraDep` warning
(`building from source; failed to fetch GitHub release`); the warm re-run exits 0. Linux CI fetches
the archive and does not hit this.

## Verification record (local, 2026-12-11; not a registry receipt)

| Check | Host | Result |
| :--- | :--- | :--- |
| `scripts/regen_extract.py` (pinned Aeneas tarball, `rustc nightly-2026-11-25`) | Linux x86_64, Ubuntu 24.04 (WSL2) | PASS: `.llbc` `8b9a5b37…`, `Types.lean` `d5bb71ef…`, `Funs.lean` `6b91dd64…`, template `1d54d4a9…` byte-identical; 0 fail-closed messages; a second extraction from another directory gave the same bytes |
| Negative control: same script on the pre-refactor `limits.rs` (`d1d1cc50`) | same | FAIL as required: `Breaks to outer loops are not supported yet`, `Ignoring the body of 'h5_limits::limits::element_count'`, `Generated the partial file`, hash mismatches |
| `bash gate/gate.sh --domain domains/h5_limits_l1code` with `GATE_PARANOID=1`, bubblewrap | same | `GATE PASS` (`GATE_SH_VERSION=3`, `mode=bubblewrap rebuilt=1`): `lake build --wfail` 3623 jobs; `AxiomAudit` 246 declarations, 2 headline triples, 0 failures; `leanchecker` 6 modules; `lake comparator --paranoid` accepted by the Lean paranoid and default kernels, `lean4lean`, `nanoda`, `con-leche`, `con-ron` (official kernel + 5 external checkers) |
| `lake build --wfail`, `Solution`, `Challenge`; `#print axioms` (16 theorems); `AxiomAudit`; `leanchecker` | native Windows, Lean `v4.36.0` `x86_64-w64-windows-gnu` | cold `--wfail` exit 1 solely on `aeneas:extraDep` (`building from source; failed to fetch GitHub release`); warm `--wfail` exit 0 (3623 jobs); all 16 `[propext, Classical.choice, Quot.sound]`; 246 declarations, 0 failures; 6/6 modules replayed |
| `scripts/check_l1code_hygiene.py --axioms-from <log>` | Windows and Linux logs | PASS (i–vi); 7/7 seeded violations (a `sorry`, an `axiom` in `FunsExternal.lean`, a `Float`, a byte edit of `Funs.lean`, CRLF in `limits.rs`, a theorem dropped from `PrintAxioms.lean`, `sorryAx` in the log) each rejected |

Tier A in CI (`verify-domain.yml`: `git archive` source, SLSA attestation) and the
`verify-l1code-h5-limits.yml` jobs have not run yet, and upstream commit `697dcfc9` is pending
merge. This pack remains **`HYPOTHESIS`** with no Tier A registry receipt until those gates pass.
