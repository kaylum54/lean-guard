#!/bin/bash
# Records the real demo run and the proof checks with util-linux `script` (run in WSL). media/render.mjs turns them into video.
set -e
cd "$(dirname "$0")/.."
export PATH=$HOME/node/bin:$HOME/.elan/bin:$PATH
[ -d node_modules/litesvm-linux-x64-gnu ] || npm install --no-save litesvm-linux-x64-gnu@1.6.4 >/dev/null
mkdir -p media
script -q -T media/timing.log -c 'echo "\$ node demo/run.ts"; node demo/run.ts' media/demo.typescript
script -q -T media/proof-timing.log -c 'echo "\$ bash scripts/build.sh"; bash scripts/build.sh; echo "\$ bash scripts/hygiene.sh"; bash scripts/hygiene.sh; echo "\$ bash scripts/loc.sh"; bash scripts/loc.sh' media/proof.typescript
