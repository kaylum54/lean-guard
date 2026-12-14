#!/bin/bash
# The executable's contract: exit 0 accept, 1 reject, 2 bad input.
cd /mnt/c/Users/kaylu/Projects/lean-guard
B=.lake/build/bin/lean-guard
$B examples/policy.json "$(cat examples/accept.b64)"; echo "exit $?"
$B examples/policy.json < examples/overspend.b64; echo "exit $?"
$B examples/policy.json 'not base64!'; echo "exit $?"
$B examples/missing.json "$(cat examples/accept.b64)"; echo "exit $?"
