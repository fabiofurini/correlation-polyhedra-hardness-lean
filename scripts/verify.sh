#!/usr/bin/env bash
# Re-verify every result of the paper from scratch.
# Usage: ./scripts/verify.sh   (from anywhere; requires elan, see README.md)
set -euo pipefail
cd "$(dirname "$0")/.."

if ! command -v lake >/dev/null 2>&1; then
  echo "lake not found. Install elan first (see README.md, section 'Requirements')." >&2
  exit 1
fi

echo "[1/5] Scanning the Lean sources for sorry, admit, axiom, native_decide, implemented_by, extern"
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|native_decide|implemented_by)([^[:alnum:]_]|$)|^[[:space:]]*axiom[[:space:]]|@\[extern' \
     --include='*.lean' --exclude-dir=.lake .; then
  echo "FAIL: forbidden construct found (see above)." >&2
  exit 1
fi
echo "      none found"

echo "[2/5] Building the standard-library project"
lake build

cd certificates
echo "[3/5] Downloading precompiled mathlib (pinned in certificates/lake-manifest.json)"
lake exe cache get

echo "[4/5] Building the mathlib project (also rebuilds the standard-library modules it imports)"
lake build

echo "[5/5] Auditing the axioms of every declaration"
out=$(lake env lean AxiomCheck.lean 2>&1)
echo "$out" | grep 'AXIOMCHECK' || { echo "$out" >&2; echo "FAIL: axiom audit did not run." >&2; exit 1; }
if ! echo "$out" | grep -q 'bad_count=0'; then
  echo "FAIL: some declaration depends on a non-standard axiom." >&2
  exit 1
fi

echo
echo "OK: all modules build, and every declaration depends only on propext, Classical.choice and Quot.sound."
