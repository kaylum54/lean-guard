#!/bin/bash
# Build inside WSL under a 5 GB memory cap (cgroup via systemd-run, else ulimit), one Lean process at a time.
set -e
export PATH=$HOME/.elan/bin:$PATH
cd /mnt/c/Users/kaylu/Projects/lean-guard
if systemd-run --scope -p MemoryMax=5G -q true 2>/dev/null; then
  time systemd-run --scope -p MemoryMax=5G -q env "PATH=$PATH" LEAN_NUM_THREADS=1 lake build "$@" 2>&1
else
  ulimit -v 5242880
  time LEAN_NUM_THREADS=1 lake build "$@" 2>&1
fi
