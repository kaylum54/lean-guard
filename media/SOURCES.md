# Sources for the demo videos

Every line on screen in `lean-guard-demo-1920x1080.mp4` and `lean-guard-demo-1080x1350.mp4` is a recorded byte sequence from the files below. Nothing was typed by hand.

Repo HEAD when recorded: `9b91a2e` (G4: prove check rejects v0 transactions with lookup tables).

## How it was made

1. `wsl -d Ubuntu -- bash scripts/record-demo.sh` (util-linux 2.41.3 `script -q -T`):
   - `media/demo.typescript` + `media/timing.log`: `node demo/run.ts`, started 2026-12-14 08:34:37 UTC, exit code 0.
   - `media/proof.typescript` + `media/proof-timing.log`: `bash scripts/build.sh`, `bash scripts/hygiene.sh`, `bash scripts/loc.sh`, started 2026-12-14 08:34:46 UTC, exit code 0.
2. `node media/render.mjs` (Windows): reads the bytes the timing log points at, in order, and draws them in headless Chromium, one PNG per output line; ffmpeg joins the PNGs into H.264 (High, yuv420p, 30 fps).

What the renderer changes: pacing only (the 8.4 s node/LiteSVM start-up and other gaps are cut; key lines are held longer), line wrapping at the frame width, and colour (ACCEPT green, REJECT amber, the `unguarded:` line red). It hides the `Script started/done` header and footer that `script` adds. The closing card shows eight whole lines from `proof.typescript`, in recorded order, picked by regex in `render.mjs`; the build progress spinner before `Build completed` is dropped.

## Numbers on screen and where each comes from

| On screen | Source line (verbatim) | File |
|---|---|---|
| policy: System, SPL Token, Compute Budget; 1 SOL cap; one friend destination | `policy: programs System, SPL Token, Compute Budget; SOL cap 1 SOL per tx incl. worst-case fee; destinations [friend 5teiro5QRRmizuN57P2bNoLcahXiiSXmtJF2kvJ5AsiQ]` | demo.typescript |
| agent balance 10 SOL | `agent 6ftoFVJysN1uJe5AA7g238aro1RALAwh87EaaFcNaWUM (throwaway), balance 10 SOL` | demo.typescript |
| accept 0.5 SOL, fee bound 7000 | `lean-guard: ACCEPT  spends=[{"amount":"500000000","asset":"SOL"}] max_fee_lamports=7000` | demo.typescript |
| executed, signature (88 chars) | `signed and sent: executed  signature 4fKQsT4f2hGhc4EKsQRoo7Csw5tEiWg4AANXeHAatfMvT2X1PqCR7tDhSe92vikdQrxv4LZn62bPRKAsTDw2knvo` | demo.typescript |
| fee 5060, loss 500005060 | `friend balance now 0.5 SOL; agent lost 500005060 lamports = transfer + fee 5060 (guard's fee bound 7000, SOL cap 1000000000)` | demo.typescript |
| four rejections | `reason=over_spend`, `reason=forbidden_instruction`, `reason=program_not_allowed`, `reason=unknown_instruction` | demo.typescript |
| control drains 2 SOL | `unguarded: executed; stranger balance 0 -> 2 SOL` | demo.typescript |
| build | `Build completed successfully (27 jobs).` | proof.typescript |
| no sorry | `hygiene: no sorry/admit/native_decide/bv_decide/maxHeartbeats/maxRecDepth/axiom/implemented_by/extern in LeanGuard/` | proof.typescript |
| axioms | `axiom census: only propext / Classical.choice / Quot.sound (or none)` (22 per-theorem census lines above it, each within those three) | proof.typescript |
| checker 358 | `checker (LeanGuard/Bytes,Instr,Message,Policy.lean; Bytes.lean includes 4 small lemmas): 358` | proof.typescript |
| proofs 206 | `proofs (LeanGuard/Theorems.lean): 206` | proof.typescript |

The chain is a local LiteSVM instance. The agent, friend and stranger keys are throwaway keys generated in memory by `demo/run.ts`; only public addresses appear. No secret bytes are printed or stored.

## Output files

| File | Size | Duration |
|---|---|---|
| lean-guard-demo-1920x1080.mp4 | 3,292,478 bytes | 46.9 s |
| lean-guard-demo-1080x1350.mp4 | 3,138,214 bytes | 46.9 s |

Rebuild: `wsl -d Ubuntu -- bash scripts/record-demo.sh`, then `node media/render.mjs`. A new recording gives new addresses and a new signature.
