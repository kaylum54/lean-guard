#!/bin/bash
# Fails on forbidden tactics/options in Lean sources, then prints the axiom census per headline theorem.
set -e
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")/.."
bad=$(grep -rnwE 'sorry|admit|native_decide|bv_decide|maxHeartbeats|maxRecDepth|axiom|implemented_by|extern' --include=*.lean LeanGuard LeanGuard.lean || true)
if [ -n "$bad" ]; then echo "FORBIDDEN:"; echo "$bad"; exit 1; fi
echo "hygiene: no sorry/admit/native_decide/bv_decide/maxHeartbeats/maxRecDepth/axiom/implemented_by/extern in LeanGuard/"
out=$(systemd-run --scope -p MemoryMax=5G -q env "PATH=$PATH" LEAN_NUM_THREADS=1 lake env lean scripts/Axioms.lean 2>&1)
echo "$out"
if echo "$out" | grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" >/dev/null; then echo "AXIOM CENSUS FAILED"; exit 1; fi
echo "axiom census: only propext / Classical.choice / Quot.sound (or none)"
