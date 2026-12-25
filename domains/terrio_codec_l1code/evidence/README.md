# Evidence for `domains/terrio_codec_l1code`

> **Epistemic status: `HYPOTHESIS`.** These are records of the author's own local runs. They let you
> check what the README says and repeat it. None of them is an attestation: nothing ran under
> `bubblewrap`, on GitHub Actions, or in the hands of anyone else.

## Records of the extraction

These files are listed in `../spec/SHA256SUMS.txt`, and `../scripts/check_l1code_hygiene.py` checks
that the first three are about the inputs and outputs pinned in `../spec/extract.lock`.

| File | What it is | How to get it again |
| :--- | :--- | :--- |
| `external_calls.txt` | the `core` and `alloc` functions behind the extracted code: called directly, and declared by Charon in all; `*` marks the two without a model | `regen_extract.py --keep`, then `external_calls.py <kept>/rust_src/terrio_codec.llbc --check` |
| `extraction_1.txt`, `extraction_2.txt` | two runs of `regen_extract.py` on Linux x86_64, at the same time and from different directories, on the first version of this pack. Each prints the digests of the `.llbc` file and of the three generated Lean files. The files that enter the extraction have not changed since; their digests are in the header | `regen_extract.py --aeneas-bin <aeneas>` |
| `upstream_text_probes.txt` | Charon and Aeneas on eight functions of terrio, one at a time. Six are terrio's text. Two, `float_planes` and `unpredict`, are an older text; the file prints how it differs | the two commands in its header, in a crate with the function's text. The probe crate is not published; its digests are in the header |

## Logs of the checks

`runs/*.log` were written on Windows x86-64 on the files of the commit before the one that added them.
Each starts with the commit, the tools and the command.

| File | Check |
| :--- | :--- |
| `runs/gate.log` | `gate/gate.sh`, steps 1 to 7, not sandboxed |
| `runs/axioms.log` | `lake env lean spec/PrintAxioms.lean` |
| `runs/hygiene.log` | `scripts/check_l1code_hygiene.py` with the axiom log and with terrio's public files; the unit tests of the scripts |
| `runs/rust-tests.log` | `cargo test`: debug; release; release without overflow checks; `wasm32-unknown-unknown` |
| `runs/mutation.log` | `scripts/mutation_check.py` |

**Do they belong to the files here?** `gate.log` prints `FORMAL_TREE_SHA256`, a digest over every file
of this package except build products and `*.log` files (so the logs can be added without changing it).
It must equal what this prints in the root of the repository:

```bash
python -B -c "import sys; sys.path.insert(0, 'scripts'); import registry_lib; print(registry_lib.formal_tree_hash('domains/terrio_codec_l1code'))"
```

After any later change to the package, also to this text, the two differ, and the gate has to run again.

## What was changed in the logs

Colour codes and progress bars were taken out. Local directories were replaced by names in angle
brackets such as `<pack>` and `<work>`. Nothing else was changed or left out, except where a line says
so. The header gives the SHA-256 of the raw log. The raw logs are not published, because they contain
local paths.

## What these records do not show

- The compiled Mathlib that Lean used was downloaded or copied, not rebuilt from source. The gate
  replays the modules of this package, not Mathlib's.
- The times in the logs are those of one desktop with other work on it. They are not measurements of
  performance.
- The two extraction runs used the first version of `regen_extract.py`. The present one works in a
  directory of its own and prints more; it has been tested with stand-ins for the tools, not with them.
- Earlier versions of the README gave more numbers. Those without a record here have been removed.
