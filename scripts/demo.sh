#!/bin/bash
# Runs the LiteSVM demo inside WSL (litesvm ships Linux/macOS binaries only) with the WSL-built checker.
set -e
cd /mnt/c/Users/kaylu/Projects/lean-guard
export PATH=$HOME/node/bin:$PATH
[ -d node_modules/litesvm-linux-x64-gnu ] || npm install --no-save litesvm-linux-x64-gnu@1.6.4 >/dev/null
node demo/run.ts --log demo/DEMO-LOG.md
