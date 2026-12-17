#!/usr/bin/env bash
# FloodProofs L1.5 Code-Proof gate (opt-in, CODE_PROOF_GATE_VERSION=1).
#
# Strictly additive: this script never calls, sources, or changes gate/gate.sh, never reads or
# writes any domains/<name>/ tree except to hash files a binding manifest names, and is not wired
# into any existing workflow. It checks three things, each selectable:
#
#   --bindings [MANIFEST]  SHA-256 binding between the C99 Trust Core sources, their contract
#                          document, the L1 Lean statement they refine, and the ProofCert statement
#                          and proof that discharge them. Default manifest:
#                          code_proof/trust_core/BINDINGS.sha256
#   --compile              Strict C99 build of code_proof/trust_core/*.c
#                          (gcc -std=c99 -Wall -Wextra -Werror -pedantic) and run of the smoke tests.
#                          CODE_PROOF_SANITIZE=1 adds an -fsanitize=undefined,address build.
#   --receipt DIR --lane breeze|flight|cert
#                          Structural check of a code-proof run directory (.code-proof/<lane>/<name>/)
#                          against the artifacts the upstream lane documents promise.
#
# With no mode flag, runs --bindings and --compile.
#
# Exit codes: 0 pass, 1 check failed, 2 usage error.
# Pending bindings (rows whose hash is PENDING, e.g. an L1 domain not yet frozen on main) fail the
# gate unless --allow-pending is given, and are always listed: a pending row is never a pass.
set -euo pipefail

GATE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$GATE_DIR/.." && pwd)"
TRUST_CORE="$REPO_ROOT/code_proof/trust_core"
PINS="$REPO_ROOT/code_proof/PINS.toml"
CC="${CC:-gcc}"

DO_BINDINGS=0
DO_COMPILE=0
DO_RECEIPT=0
ALLOW_PENDING=0
MANIFEST="code_proof/trust_core/BINDINGS.sha256"
RECEIPT_DIR=""
LANE=""
PRINT_HASHES=0

usage() {
  cat <<'EOF' >&2
Usage: gate/code_proof_gate.sh [--bindings [MANIFEST]] [--allow-pending] [--print-hashes]
                               [--compile] [--receipt DIR --lane breeze|flight|cert]
EOF
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --bindings)
      DO_BINDINGS=1
      if [ "$#" -ge 2 ] && [ "${2#--}" = "$2" ]; then MANIFEST="$2"; shift; fi
      shift ;;
    --allow-pending) ALLOW_PENDING=1; shift ;;
    --print-hashes) PRINT_HASHES=1; DO_BINDINGS=1; shift ;;
    --compile) DO_COMPILE=1; shift ;;
    --receipt) [ "$#" -ge 2 ] || usage; DO_RECEIPT=1; RECEIPT_DIR="$2"; shift 2 ;;
    --lane) [ "$#" -ge 2 ] || usage; LANE="$2"; shift 2 ;;
    -h|--help) usage ;;
    *) echo "Unknown argument: $1" >&2; usage ;;
  esac
done
if [ "$DO_BINDINGS$DO_COMPILE$DO_RECEIPT" = 000 ]; then DO_BINDINGS=1; DO_COMPILE=1; fi
if [ "$DO_RECEIPT" = 1 ]; then
  case "$LANE" in breeze|flight|cert) ;; *) echo "--receipt needs --lane breeze|flight|cert" >&2; usage ;; esac
fi

CLEANUP_DIR=""
cleanup() { if [ -n "$CLEANUP_DIR" ]; then rm -rf -- "$CLEANUP_DIR"; fi; }
trap cleanup EXIT

step() { printf '\n== %s\n' "$*"; }
die()  { printf 'CODE-PROOF GATE FAIL: %s\n' "$*" >&2; exit 1; }
# LF-normalised SHA-256, identical to gate/gate.sh lfsum (CRLF checkouts hash the same as LF).
lfsum() { sed -z 's/\r\n/\n/g' -- "$1" | sha256sum | cut -d' ' -f1; }

sidecar_toolchain() {
  sed -n 's/^[[:space:]]*lean_toolchain[[:space:]]*=[[:space:]]*"\([^"]*\)".*/\1/p' "$PINS" | head -n 1
}

printf 'CODE_PROOF_GATE_VERSION=1\n'
[ -f "$PINS" ] || die "code_proof/PINS.toml missing"
SIDECAR="$(sidecar_toolchain)"
[ -n "$SIDECAR" ] || die "code_proof/PINS.toml has no lean_toolchain"
printf 'SIDECAR_LEAN_TOOLCHAIN=%s\n' "$SIDECAR"
printf 'L1_GATE_TOOLCHAIN=%s\n' "$(sed -n 's/^TOOLCHAIN="\(.*\)"$/\1/p' "$GATE_DIR/gate.sh" | head -n 1)"

# --------------------------------------------------------------------------------------------
# 1. Bindings
# --------------------------------------------------------------------------------------------
check_bindings() {
  step "1/3 SHA-256 bindings ($MANIFEST)"
  local mpath="$REPO_ROOT/$MANIFEST"
  [ -f "$mpath" ] || die "binding manifest not found: $MANIFEST"
  local bound=0 pending=0 bad=0 lineno=0 line hash role rel actual
  while IFS= read -r line || [ -n "$line" ]; do
    lineno=$((lineno + 1))
    line="${line%$'\r'}"
    case "$line" in ''|'#'*) continue ;; esac
    read -r hash role rel extra <<<"$line" || true
    [ -n "${rel:-}" ] && [ -z "${extra:-}" ] || die "$MANIFEST:$lineno: expected '<sha256|PENDING> <role> <path>'"
    case "$role" in
      c_source|c_header|c_test|contract|l1_spec|l1_challenge|proofcert_statement|proofcert_proof|receipt) ;;
      *) die "$MANIFEST:$lineno: unknown role '$role'" ;;
    esac
    case "$rel" in
      /*|*..*|*'\'*|.git/*) die "$MANIFEST:$lineno: path must be repo-relative POSIX without '..': $rel" ;;
    esac
    if [ "$hash" = PENDING ]; then
      pending=$((pending + 1))
      printf '[pending] %-20s %s\n' "$role" "$rel"
      continue
    fi
    printf '%s' "$hash" | grep -qxE '[0-9a-f]{64}' || die "$MANIFEST:$lineno: malformed sha256"
    if [ ! -f "$REPO_ROOT/$rel" ]; then
      printf '[MISSING] %-20s %s\n' "$role" "$rel"
      bad=$((bad + 1))
      continue
    fi
    actual="$(lfsum "$REPO_ROOT/$rel")"
    if [ "$PRINT_HASHES" = 1 ]; then
      printf '%s  %s  %s\n' "$actual" "$role" "$rel"
    fi
    if [ "$actual" = "$hash" ]; then
      bound=$((bound + 1))
      printf '[bound]   %-20s %s\n' "$role" "$rel"
    else
      bad=$((bad + 1))
      printf '[DRIFT]   %-20s %s (manifest %s, actual %s)\n' "$role" "$rel" "${hash:0:12}" "${actual:0:12}"
    fi
  done < "$mpath"
  printf 'BINDINGS_MANIFEST_SHA256=%s\n' "$(lfsum "$mpath")"
  printf 'BINDINGS bound=%d pending=%d bad=%d\n' "$bound" "$pending" "$bad"
  [ "$bad" -eq 0 ] || die "$bad binding(s) missing or drifted"
  [ "$bound" -gt 0 ] || die "no bound rows in $MANIFEST"
  if [ "$pending" -gt 0 ] && [ "$ALLOW_PENDING" != 1 ]; then
    die "$pending binding(s) PENDING (pass --allow-pending for a non-attesting development run)"
  fi
}

# --------------------------------------------------------------------------------------------
# 2. Strict C99 compile + smoke tests
# --------------------------------------------------------------------------------------------
check_compile() {
  step "2/3 strict C99 build and smoke tests ($CC)"
  command -v "$CC" >/dev/null 2>&1 || die "C compiler '$CC' not found (set CC=...)"
  printf 'CC_VERSION=%s\n' "$("$CC" --version | head -n 1)"
  local out
  out="$(mktemp -d)"
  CLEANUP_DIR="$out"
  local flags=(-std=c99 -Wall -Wextra -Werror -pedantic)
  local srcs=("$TRUST_CORE/rtz_q016_quantizer.c" "$TRUST_CORE/fenchel_zero_solve_checker.c")
  local s
  for s in "${srcs[@]}"; do
    "$CC" "${flags[@]}" -O2 -c "$s" -o "$out/$(basename "$s" .c).o" || die "C99 compile failed: $(basename "$s")"
    printf '[c99-ok]  %s\n' "$(basename "$s")"
  done
  "$CC" "${flags[@]}" -O2 -o "$out/test_trust_core" "$TRUST_CORE/test_trust_core.c" "${srcs[@]}" \
    || die "C99 build of test_trust_core failed"
  "$out/test_trust_core" || die "trust core smoke tests failed (-O2)"
  "$CC" "${flags[@]}" -O0 -o "$out/test_trust_core_O0" "$TRUST_CORE/test_trust_core.c" "${srcs[@]}" \
    || die "C99 -O0 build failed"
  "$out/test_trust_core_O0" > "$out/O0.txt" || die "trust core smoke tests failed (-O0)"
  tail -n 1 "$out/O0.txt" | sed 's/^/[-O0] /'
  # CODE_PROOF_SANITIZE=1: run the smoke tests under UBSan and, separately, ASan. Each sanitizer
  # is first probed with an empty program; if the runtime cannot link, or cannot even run an
  # empty program on this host (e.g. ASan under high-entropy ASLR), print an explicit [skip]
  # (never a pass). ASan is retried once with ASLR disabled (setarch -R) before skipping.
  # CODE_PROOF_SANITIZE=require turns every skip into a failure.
  local san="${CODE_PROOF_SANITIZE:-0}"
  if [ "$san" = 1 ] || [ "$san" = require ]; then
    printf 'int main(void){return 0;}\n' > "$out/probe.c"
    local kind
    for kind in undefined address; do
      local sf=(-O1 -g -fno-omit-frame-pointer "-fsanitize=$kind" -fno-sanitize-recover=all)
      local runner=()
      if ! "$CC" "${flags[@]}" "${sf[@]}" -o "$out/probe_$kind" "$out/probe.c" >/dev/null 2>&1; then
        [ "$san" = require ] && die "-fsanitize=$kind runtime cannot be linked by $CC"
        printf '[skip]    -fsanitize=%s: runtime not linkable by %s; NOT run\n' "$kind" "$CC"
        continue
      fi
      # ASan runtimes of older gcc releases crash intermittently at start-up (DEADLYSIGNAL) on
      # kernels with high-entropy ASLR; that is a runtime/kernel fault, not a finding. Run ASan
      # with ASLR disabled whenever setarch can do so, so the result is deterministic.
      if [ "$kind" = address ] && command -v setarch >/dev/null 2>&1 \
          && setarch "$(uname -m)" -R "$out/probe_$kind" >/dev/null 2>&1; then
        runner=(setarch "$(uname -m)" -R)
        printf '[note]    -fsanitize=address: run with ASLR disabled (setarch -R)\n'
      elif ! "$out/probe_$kind" >/dev/null 2>&1; then
        if command -v setarch >/dev/null 2>&1 \
            && setarch "$(uname -m)" -R "$out/probe_$kind" >/dev/null 2>&1; then
          runner=(setarch "$(uname -m)" -R)
          printf '[note]    -fsanitize=%s: empty program needs ASLR off on this host; using setarch -R\n' "$kind"
        else
          [ "$san" = require ] && die "-fsanitize=$kind cannot run an empty program on this host"
          printf '[skip]    -fsanitize=%s: runtime cannot run an empty program on this host; NOT run\n' "$kind"
          continue
        fi
      fi
      "$CC" "${flags[@]}" "${sf[@]}" -o "$out/test_trust_core_$kind" \
        "$TRUST_CORE/test_trust_core.c" "${srcs[@]}" || die "-fsanitize=$kind build failed"
      ${runner[@]+"${runner[@]}"} "$out/test_trust_core_$kind" > "$out/san_$kind.txt" 2>&1 \
        || { tail -n 20 "$out/san_$kind.txt" >&2; die "trust core smoke tests failed under -fsanitize=$kind"; }
      tail -n 1 "$out/san_$kind.txt" | sed "s/^/[sanitize=$kind] /"
    done
  fi
}

# --------------------------------------------------------------------------------------------
# 3. code-proof lane receipt structure
# --------------------------------------------------------------------------------------------
check_receipt() {
  step "3/3 code-proof $LANE receipt ($RECEIPT_DIR)"
  [ -d "$RECEIPT_DIR" ] || die "receipt directory not found: $RECEIPT_DIR"
  local d="$RECEIPT_DIR" f
  need() { [ -e "$d/$1" ] || die "$LANE receipt is missing $1"; printf '[present] %s\n' "$1"; }
  case "$LANE" in
    breeze)
      need INPUT.md
      need REPORT.md
      ls "$d"/Verify*.lean >/dev/null 2>&1 || die "breeze receipt has no Verify.lean / Verify_<sem>.lean"
      ls "$d"/LEDGER*.md >/dev/null 2>&1 || die "breeze receipt has no LEDGER.md / LEDGER_<sem>.md"
      for f in "$d"/LEDGER*.md; do
        grep -qE '^frozen: [0-9a-fA-F]+' "$f" || die "$(basename "$f") has no 'frozen: <hash>' line"
      done
      printf 'BREEZE_OUTCOME=%s\n' "$(head -n 1 "$d/REPORT.md" | sed -n 's/.*breeze lane: *//p')"
      printf '[note] breeze is a bug-finding lane: a clean report is HYPOTHESIS-level evidence, not a proof\n'
      ;;
    flight)
      need STATUS.md
      need TRUST.md
      local weak
      weak="$(grep -ciE '\b(unreviewed|agent-reviewed|unknown)\b' "$d/TRUST.md" || true)"
      printf 'FLIGHT_TRUST_ROWS_NOT_HUMAN_REVIEWED=%s\n' "$weak"
      [ "$weak" = 0 ] || printf '[warn] TRUST.md has %s row(s) not reviewed by a named human\n' "$weak"
      ;;
    cert)
      need check.sh
      if [ -f "$d/lean-toolchain" ]; then
        [ "$(tr -d '\r\n' < "$d/lean-toolchain")" = "$SIDECAR" ] \
          || die "cert receipt lean-toolchain is not the pinned sidecar $SIDECAR"
        printf '[pinned]  lean-toolchain = %s\n' "$SIDECAR"
      fi
      local banned='(^|[^A-Za-z0-9_.])sorry([^A-Za-z0-9_]|$)|native_decide|debug\.skipKernelTC|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]'
      if grep -rnE --include='*.lean' "$banned" "$d"; then
        die "cert receipt contains sorry / axiom / native_decide / skipKernelTC"
      fi
      printf '[clean]   no sorry, axiom, native_decide or skipKernelTC in receipt Lean files\n'
      if [ "${CODE_PROOF_RUN_CERT_CHECK:-0}" = 1 ]; then
        (cd "$d" && bash ./check.sh) || die "cert check.sh failed"
        printf '[replay]  check.sh passed under the sidecar toolchain\n'
      else
        printf '[skip]    check.sh not executed (set CODE_PROOF_RUN_CERT_CHECK=1 inside the sidecar image)\n'
      fi
      ;;
  esac
}

if [ "$DO_BINDINGS" = 1 ]; then check_bindings; fi
if [ "$DO_COMPILE" = 1 ]; then check_compile; fi
if [ "$DO_RECEIPT" = 1 ]; then check_receipt; fi
printf '\nCODE-PROOF GATE PASS\n'
