// Runs a Rust test binary built for `wasm32-unknown-unknown`, a target with a 32-bit `usize`:
//
//   cd rust_src
//   CARGO_TARGET_WASM32_UNKNOWN_UNKNOWN_RUNNER="node ../scripts/run_wasm_tests.mjs" \
//     cargo test --release --lib --target wasm32-unknown-unknown
//
// That target has no arguments, no output and no unwinding. A test that fails therefore stops the
// module with a trap, and this script exits 1 without a name; `main` returns only if every test that
// is not `ignore`d has passed. Needs Node.js; no packages.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const bytes = readFileSync(process.argv[2]);
const module = await WebAssembly.compile(bytes);
const imports = WebAssembly.Module.imports(module);
if (imports.length > 0) throw new Error(`unexpected imports: ${JSON.stringify(imports)}`);
const { exports } = await WebAssembly.instantiate(module, {});
let code;
try {
  code = exports.main(0, 0);
} catch (e) {
  if (!(e instanceof WebAssembly.RuntimeError)) throw e;
  console.error(`wasm32: FAIL, a test panicked (${e.message})`);
  process.exit(1);
}
if (code !== 0) {
  console.error(`wasm32: FAIL, main returned ${code}`);
  process.exit(1);
}
console.log(`wasm32: PASS (32-bit usize; module of ${bytes.length} bytes, sha256 ${createHash("sha256").update(bytes).digest("hex")})`);
