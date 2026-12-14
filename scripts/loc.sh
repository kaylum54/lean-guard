#!/bin/bash
# Non-blank line counts. Checker = code that runs in the executable (decoder + policy + check).
cd "$(dirname "$0")/.."
nb() { cat "$@" | grep -cv '^\s*$'; }
echo "checker (LeanGuard/Bytes,Instr,Message,Policy.lean; Bytes.lean includes 4 small lemmas): $(nb LeanGuard/Bytes.lean LeanGuard/Instr.lean LeanGuard/Message.lean LeanGuard/Policy.lean)"
echo "proofs (LeanGuard/Theorems.lean): $(nb LeanGuard/Theorems.lean)"
echo "kernel-checked controls (LeanGuard/Controls.lean generated, EscrowControls.lean hand-written): $(nb LeanGuard/Controls.lean LeanGuard/EscrowControls.lean)"
echo "CLI glue, unproved (Main.lean: JSON, base58, base64): $(nb Main.lean)"
echo "TypeScript harness (harness/*.ts): $(nb harness/*.ts)"
echo "theorem/lemma declarations: $(grep -cE '^theorem ' LeanGuard/*.lean | paste -sd' ')"
