// G8 and G9 on the real binary: SHA-256 against Node's crypto, the real mainnet escrow commit (2ms2oRP5) accepted
// with the record its own release (4g3BYBzr) revealed, and mutated records rejected.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { getAddressDecoder, getBase64Encoder, getCompiledTransactionMessageDecoder, getTransactionDecoder } from '@solana/kit';
import { checkMany, run, type Policy } from '../harness/guard.ts';

test('SHA-256 in Lean matches Node crypto on 300 inputs of 0 to 299 bytes', () => {
  const inputs = Array.from({ length: 300 }, (_, n) => randomBytes(n));
  const r = run(['--sha256'], inputs.map((b) => b.toString('base64')).join('\n') + '\n');
  const got = r.stdout.trim().split('\n');
  assert.equal(got.length, inputs.length, r.stderr);
  inputs.forEach((b, i) => assert.equal(got[i], createHash('sha256').update(b).digest('hex'), `length ${b.length}`));
});

const data = JSON.parse(readFileSync(new URL('./data/escrow-mainnet.json', import.meta.url), 'utf8'));
const by = (prefix: string) => data.txs.find((t: any) => t.signature.startsWith(prefix));
const commit = by('2ms2oRP5');
const release = by('4g3BYBzr');
const ESCROW = 'C8zpAU3bCSUz7koH7wr2nDpyekZtbkeX68vsyarkWgz3';
const PROGRAM = data.program;

// What the release revealed (data after tag 2: proof hash, payout, salt): the commit's record.
const msg = (b64: string) => getCompiledTransactionMessageDecoder().decode(getTransactionDecoder().decode(new Uint8Array(getBase64Encoder().encode(b64))).messageBytes) as any;
const rm = msg(release.base64);
const rel = rm.instructions.find((ix: any) => rm.staticAccounts[ix.programAddressIndex] === PROGRAM).data as Uint8Array;
const hex = (b: Uint8Array) => Buffer.from(b).toString('hex');
const record = {
  escrow: ESCROW,
  proofHash: hex(rel.slice(1, 33)),
  payTo: getAddressDecoder().decode(rel.slice(33, 65)),
  salt: hex(rel.slice(65, 97)),
  escrowData: data.escrows[ESCROW],
};
const policy = (c = record, solCap = '20000000'): Policy =>
  ({ agent: commit.feePayer, programs: [PROGRAM], solCap, destinations: [], maxCuPrice: '0', commits: [c] });

test('the real escrow commit is accepted with the record its release revealed; mutated records are rejected (G8)', () => {
  const flip = (h: string) => (h[0] === '0' ? '1' : '0') + h.slice(1);
  const cases: [string, Policy, string][] = [
    ['record as revealed', policy(), 'accept'],
    ['another payee', policy({ ...record, payTo: getAddressDecoder().decode(randomBytes(32)) }), 'commit_mismatch'],
    ['another salt', policy({ ...record, salt: flip(record.salt) }), 'commit_mismatch'],
    ['another proof hash', policy({ ...record, proofHash: flip(record.proofHash) }), 'commit_mismatch'],
    ['another escrow', policy({ ...record, escrow: getAddressDecoder().decode(randomBytes(32)) }), 'commit_mismatch'],
    ['no commit recorded', { ...policy(), commits: [] }, 'commit_mismatch'],
    ['bond and rent over the SOL cap (G2)', policy(record, '1000000'), 'over_spend'],
  ];
  for (const [name, p, want] of cases) {
    const [v] = checkMany(p, [commit.base64]);
    assert.equal(v.verdict === 'accept' ? 'accept' : v.reason, want, name);
  }
});
