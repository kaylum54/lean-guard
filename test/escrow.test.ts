// G6 / G7 on real mainnet bytes: every transaction of Lean Directory's bounty escrow (fetched read-only by
// scripts/fetch-escrow-txs.ts), run through the Lean binary with the payout record, plus mutated copies.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { randomBytes } from 'node:crypto';
import {
  getAddressDecoder, getBase64Decoder, getBase64Encoder, getCompiledTransactionMessageDecoder,
  getCompiledTransactionMessageEncoder, getTransactionDecoder,
} from '@solana/kit';
import { checkMany, type Policy } from '../harness/guard.ts';

const data = JSON.parse(readFileSync(new URL('./data/escrow-mainnet.json', import.meta.url), 'utf8'));
const PROGRAM = data.program;
const CB = 'ComputeBudget111111111111111111111111111111';
const by = (prefix: string) => data.txs.find((t: any) => t.signature.startsWith(prefix));
const release = by('4g3BYBzr'); // the only escrow payout on mainnet so far (b-rehearsal, 1 $LDR)
const commit = by('2ms2oRP5');
const open = by('4uCQigw4');
const deploy = by('656hacub');

// The payout record: escrow, winner and its Token-2022 account as the release's ldr_release_v1 event and token
// balances name them; amount 1 $LDR (6 decimals); escrow data read from chain. The commitment and its committer are
// the ones the real commit 2ms2oRP5 created and signed.
const ESCROW = 'C8zpAU3bCSUz7koH7wr2nDpyekZtbkeX68vsyarkWgz3';
const record = {
  escrow: ESCROW,
  commitment: 'YCw1m6GpJS2YYgAjiHi5pg25ZgmbUCMYLNqUSCJDuYY',
  committer: 'AkUpsGftCVBQQcqA4Lf5UPjoKEKpGEkQ8fUKcYQqscTG',
  payTo: '3f9MsMv3nbvQ1DX7K2ANkZWD174sc8LWRbpTasszkQsb',
  payToAccount: '8YfCBBz1QENARh2zGpJw3SjJ6jNppqBhFMcU9DMm5TVf',
  amount: '1000000',
  escrowData: data.escrows[ESCROW],
};
type Rec = typeof record;
const policyFor = (agent: string, payouts: Rec[] = [record], programs = [CB, PROGRAM]) =>
  ({ agent, programs, solCap: '10000000', destinations: [], maxCuPrice: '0', payouts } as Policy);
const P = policyFor(release.feePayer);

const randKey = () => getAddressDecoder().decode(randomBytes(32));
const bytes = (b64: string) => new Uint8Array(getBase64Encoder().encode(b64));
const b64 = (b: Uint8Array) => getBase64Decoder().decode(b);

/** Decode a wire tx, let `f` edit its compiled message, re-encode with one zero signature. */
function rewire(tx: string, f: (m: any) => void) {
  const m: any = structuredClone(getCompiledTransactionMessageDecoder().decode(getTransactionDecoder().decode(bytes(tx)).messageBytes));
  f(m);
  const msg = getCompiledTransactionMessageEncoder().encode(m);
  return b64(new Uint8Array([1, ...new Uint8Array(64), ...msg]));
}
const escrowIx = (m: any) => m.instructions.find((ix: any) => m.staticAccounts[ix.programAddressIndex] === PROGRAM);
const extra = (dataBytes: number[], accts?: number[]) => rewire(release.base64, (m) => {
  const r = escrowIx(m);
  m.instructions.push({ programAddressIndex: r.programAddressIndex, accountIndices: accts ?? r.accountIndices, data: new Uint8Array(dataBytes) });
});
const escData = (f: (d: Uint8Array) => Uint8Array) => b64(f(bytes(record.escrowData)));
const plusOne = (d: Uint8Array) => { const v = new DataView(d.buffer); v.setBigUint64(312, v.getBigUint64(312, true) + 1n, true); return d; };

type Case = [name: string, policy: Policy, tx: string, expect: string];
const otherProgram = randKey();
const cases: Case[] = [
  ['real release 4g3BYBzr with its record (G6 non-vacuity)', P, release.base64, 'accept'],
  ['same bytes, re-encoded unchanged', P, rewire(release.base64, () => {}), 'accept'],
  ['record names another payout wallet', policyFor(release.feePayer, [{ ...record, payTo: randKey() }]), release.base64, 'payout_mismatch'],
  ['release data pays another wallet', P, rewire(release.base64, (m) => { const d = new Uint8Array(escrowIx(m).data); d.set(randomBytes(32), 33); escrowIx(m).data = d; }), 'payout_mismatch'],
  ['release pays into another token account', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[5]] = randKey(); }), 'payout_mismatch'],
  ['release names another escrow', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[0]] = randKey(); }), 'payout_mismatch'],
  ['release names another commitment', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[1]] = randKey(); }), 'payout_mismatch'],
  ['release names another committer', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[2]] = randKey(); }), 'payout_mismatch'],
  ['release names another mint', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[4]] = randKey(); }), 'payout_mismatch'],
  ['release names another verifier', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[7]] = randKey(); }), 'payout_mismatch'],
  ['record names another commitment', policyFor(release.feePayer, [{ ...record, commitment: randKey() }]), release.base64, 'payout_mismatch'],
  ['record names another committer', policyFor(release.feePayer, [{ ...record, committer: randKey() }]), release.base64, 'payout_mismatch'],
  ['escrow data with another mint', policyFor(release.feePayer, [{ ...record, escrowData: escData((d) => { d.set(randomBytes(32), 36); return d; }) }]), release.base64, 'payout_mismatch'],
  ['escrow data with another verifier', policyFor(release.feePayer, [{ ...record, escrowData: escData((d) => { d.set(randomBytes(32), 248); return d; }) }]), release.base64, 'payout_mismatch'],
  ['release names another token program', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).accountIndices[6]] = randKey(); }), 'payout_mismatch'],
  ['escrow reward is record amount + 1 (record lowered)', policyFor(release.feePayer, [{ ...record, amount: '999999' }]), release.base64, 'payout_mismatch'],
  ['escrow reward is record amount + 1 (data raised)', policyFor(release.feePayer, [{ ...record, escrowData: escData(plusOne) }]), release.base64, 'payout_mismatch'],
  ['escrow data of the wrong length', policyFor(release.feePayer, [{ ...record, escrowData: escData((d) => d.slice(0, 479)) }]), release.base64, 'payout_mismatch'],
  ['escrow data with another vault', policyFor(release.feePayer, [{ ...record, escrowData: escData((d) => { d.set(randomBytes(32), 68); return d; }) }]), release.base64, 'payout_mismatch'],
  ['no payout recorded', policyFor(release.feePayer, []), release.base64, 'payout_mismatch'],
  ['release with one account more', P, rewire(release.base64, (m) => { escrowIx(m).accountIndices = [...escrowIx(m).accountIndices, 0]; }), 'payout_mismatch'],
  ['release data one byte short', P, rewire(release.base64, (m) => { escrowIx(m).data = escrowIx(m).data.slice(0, -1); }), 'unknown_instruction'],
  ['release data one byte long', P, rewire(release.base64, (m) => { escrowIx(m).data = new Uint8Array([...escrowIx(m).data, 0]); }), 'unknown_instruction'],
  ['extra escrow withdraw (G7)', P, extra([3]), 'forbidden_instruction'],
  ['extra escrow withdraw with a trailing byte (G7)', P, extra([3, 0]), 'unknown_instruction'],
  ['extra escrow close_commitment (G7)', P, extra([4], [5, 4, 2, 0]), 'forbidden_instruction'],
  ['extra escrow rotate_attestor to zero (G7)', P, extra([5, ...new Array(32).fill(0)], [0, 4]), 'forbidden_instruction'],
  ['extra escrow commit, no commit recorded (G8)', P, extra([1, ...randomBytes(32)], [0, 4, 5, 0, 0]), 'bad_accounts'],
  ['extra escrow open (G7)', P, extra([0, ...new Array(284).fill(0)]), 'forbidden_instruction'],
  ['extra escrow instruction with an unknown tag (G7)', P, extra([6]), 'unknown_instruction'],
  ['same instruction sent to a different program', P, rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).programAddressIndex] = otherProgram; }), 'program_not_allowed'],
  ['different program, allowlisted, has no decoder', policyFor(release.feePayer, [record], [CB, PROGRAM, otherProgram]), rewire(release.base64, (m) => { m.staticAccounts[escrowIx(m).programAddressIndex] = otherProgram; }), 'unknown_instruction'],
  ['escrow program not allowlisted', policyFor(release.feePayer, [record], [CB]), release.base64, 'program_not_allowed'],
  ['release signed by a key the policy does not name', policyFor(randKey()), release.base64, 'fee_payer'],
  ['real commit 2ms2oRP5 with no commit recorded (G8)', policyFor(commit.feePayer, [record], [PROGRAM, '11111111111111111111111111111111']), commit.base64, 'commit_mismatch'],
  ['real open 4uCQigw4 (CreateAccountWithSeed first)', { ...policyFor(open.feePayer, [record], [CB, '11111111111111111111111111111111', 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', PROGRAM]), maxCuPrice: '1000000' }, open.base64, 'unknown_instruction'],
  ['real program deploy 656hacub (two signers)', policyFor(deploy.feePayer), deploy.base64, 'header'],
];

test('escrow payouts: real mainnet transactions and mutations', () => {
  assert.equal(data.txs.length, 4, 'the escrow program has 4 mainnet transactions in the fixture');
  const got = cases.map(([, p, tx]) => checkMany(p, [tx])[0]);
  const bad = cases.flatMap(([name, , , expect], i) => {
    const v = got[i];
    const have = v.verdict === 'accept' ? 'accept' : v.reason;
    return have === expect ? [] : [`${name}: expected ${expect}, got ${JSON.stringify(v)}`];
  });
  const accepted = got.filter((v) => v.verdict === 'accept').length;
  console.log(`escrow: ${cases.length} cases (${accepted} accepted, ${cases.length - accepted} rejected), real txs ${data.txs.length}, mismatches ${bad.length}`);
  assert.deepEqual(bad, []);
});
