#!/bin/sh
# Run from the package root. A log destination, if supplied, must be new.
set -eu
if [ "$#" -gt 1 ]; then printf '%s\n' "usage: sh verify.sh [new-log-directory]" >&2; exit 2; fi
if [ "$#" -eq 1 ]; then
  mkdir "$1"
  logs=$(cd "$1" && pwd)
else
  logs=$(mktemp -d "${TMPDIR:-/tmp}/mixed-lean.XXXXXXXX")
fi
printf 'Verification logs in %s\n' "$logs"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
pin=350d369fad576b68750587638eb0abd7b0d176e2
dep=.lake/packages/even_forest_lean
{
  lean --version
  lake --version
  printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS"
  if [ ! -e .lake/build ] && [ ! -e "$dep/.lake/build" ]; then
    echo 'Clean build directories for both projects.'
  else
    echo 'Existing build directory present. Lake will check inputs.'
  fi
} > "$logs/toolchain.log"
sha256sum MixedForest/*.lean MixedForest.lean Check.lean ProofTrace.lean lakefile.toml lake-manifest.json lean-toolchain > "$logs/sources.sha256"
lake build >"$logs/build.log" 2>&1 || { tail -40 "$logs/build.log"; exit 1; }
tail -1 "$logs/build.log"
rev=$(git -C "$dep" rev-parse HEAD)
test "$rev" = "$pin"
test -z "$(git -C "$dep" status --porcelain)"
printf 'EvenForest %s, clean working tree\n' "$rev" >> "$logs/toolchain.log"
lake env lean Check.lean >"$logs/audit.log" 2>&1 || { tail -40 "$logs/audit.log"; exit 1; }
grep -F 'Unexpected dependencies = 0.' "$logs/audit.log"
for name in antiRamsey_mixed mixedClassification classification_lower classification_upper mixed_forcing mixed_extremal manuscript_classification deletionTuran_mixed deletionTuran_spanning; do
  grep -F "'MixedForest.$name' depends on axioms:" "$logs/audit.log"
done
lake env lean ProofTrace.lean >"$logs/proof-trace.tsv" || exit 1
head -2 "$logs/proof-trace.tsv"
printf 'Replaying the root module and its imports in a fresh kernel.\n'
lake env leanchecker --fresh -v MixedForest >"$logs/kernel.log" 2>&1 || { tail -40 "$logs/kernel.log"; exit 1; }
echo 'Kernel replay exit 0' >>"$logs/kernel.log"
cat "$logs/kernel.log"
sha256sum -c --quiet "$logs/sources.sha256"
echo 'All input hashes rechecked.'
