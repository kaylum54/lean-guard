// Writes examples/policy.json and examples/{accept,overspend}.b64 for the CLI smoke test.
import { writeFileSync } from 'node:fs';
import { getTransferSolInstruction } from '@solana-program/system';
import { world, wire, noop } from '../test/fixtures.ts';
const W = world();
writeFileSync(new URL('./policy.json', import.meta.url), JSON.stringify(W.policy, null, 2) + '\n');
const tx = (n: bigint) => wire(W.agent, [getTransferSolInstruction({ source: noop(W.agent), destination: W.friend, amount: n })]);
writeFileSync(new URL('./accept.b64', import.meta.url), tx(1000n) + '\n');
writeFileSync(new URL('./overspend.b64', import.meta.url), tx(2_000_000_000n) + '\n');
