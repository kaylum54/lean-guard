// Every policy rule against hand-built kit transactions, run through the real Lean binary.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { getBase64Decoder, getBase64Encoder } from '@solana/kit';
import { getTransferSolInstruction, getAdvanceNonceAccountInstruction, getCreateAccountInstruction } from '@solana-program/system';
import * as tok from '@solana-program/token';
import * as tok22 from '@solana-program/token-2022';
import { getSetComputeUnitLimitInstruction, getSetComputeUnitPriceInstruction } from '@solana-program/compute-budget';
import { checkMany } from '../harness/guard.ts';
import { compile, wire, world, noop, randAddr, MEMO, SYSTEM } from './fixtures.ts';

const W = world();
const { agent, friend, stranger, mint, agentAta, friendAta, strangerAta, policy } = W;
const A = noop(agent);
const sol = (amount: bigint, to = friend) => getTransferSolInstruction({ source: A, destination: to, amount });
const tc = (amount: bigint, over: Partial<any> = {}, lib: any = tok) =>
  lib.getTransferCheckedInstruction({ source: agentAta, mint, destination: friendAta, authority: A, amount, decimals: 6, ...over });
const price = (n: bigint) => getSetComputeUnitPriceInstruction({ microLamports: n });
const limit = (n: number) => getSetComputeUnitLimitInstruction({ units: n });

// Byte surgery helpers for cases kit will not build.
const bytes = (b64: string) => new Uint8Array(getBase64Encoder().encode(b64));
const b64 = (b: Uint8Array) => getBase64Decoder().decode(b);

type Case = [name: string, tx: string, expect: string];
const okTx = wire(agent, [price(1000n), limit(10_000), sol(500_000_000n)]);
const extraByte = (() => { const b = bytes(okTx); return b64(new Uint8Array([...b, 0])); })();
const dupKeys = (() => {
  // legacy layout: [1 sig count][64 sig][3 header][1 key count][keys...]: copy key 0 over key 1
  const b = bytes(okTx); b.set(b.slice(69, 101), 101); return b64(b);
})();
const sysTrailing = {
  programAddress: SYSTEM,
  accounts: [{ address: agent, role: 3 }, { address: friend, role: 1 }],
  data: new Uint8Array([2, 0, 0, 0, 0, 0x65, 0xcd, 0x1d, 0, 0, 0, 0, 0xff]),
};

const cases: Case[] = [
  ['SOL transfer within cap', okTx, 'accept'],
  ['token TransferChecked registered source', wire(agent, [tc(1_000_000n)]), 'accept'],
  ['v0 message without lookups', wire(agent, [sol(1n)], 0), 'accept'],
  ['SOL overspend (G2)', wire(agent, [sol(2_000_000_000n)]), 'over_spend'],
  ['SOL at cap but fee pushes over (G2)', wire(agent, [sol(1_000_000_000n - 4_999n)]), 'over_spend'],
  ['SOL exactly cap minus base fee (G2 boundary)', wire(agent, [sol(1_000_000_000n - 5_000n)]), 'accept'],
  ['two transfers sum over cap (G2)', wire(agent, [sol(600_000_000n), sol(600_000_000n)]), 'over_spend'],
  ['token over mint cap (G2)', wire(agent, [tc(5_000_001n)]), 'over_spend'],
  ['token of an unlisted mint (cap 0)', wire(agent, [tc(1n, { mint: randAddr() })]), 'unknown_source'],
  ['token from unregistered source', wire(agent, [tc(1n, { source: strangerAta })]), 'unknown_source'],
  ['token to unlisted destination', wire(agent, [tc(1n, { destination: strangerAta })]), 'destination_not_allowed'],
  ['SOL to unlisted destination', wire(agent, [sol(1n, stranger)]), 'destination_not_allowed'],
  ['Approve (G3)', wire(agent, [tok.getApproveInstruction({ source: agentAta, delegate: friend, owner: A, amount: 1n })]), 'forbidden_instruction'],
  ['ApproveChecked (G3)', wire(agent, [tok.getApproveCheckedInstruction({ source: agentAta, mint, delegate: friend, owner: A, amount: 1n, decimals: 6 })]), 'forbidden_instruction'],
  ['SetAuthority (G3)', wire(agent, [tok.getSetAuthorityInstruction({ owned: agentAta, owner: A, authorityType: tok.AuthorityType.AccountOwner, newAuthority: friend })]), 'forbidden_instruction'],
  ['CloseAccount (G3)', wire(agent, [tok.getCloseAccountInstruction({ account: agentAta, destination: friend, owner: A })]), 'forbidden_instruction'],
  ['Burn (G3)', wire(agent, [tok.getBurnInstruction({ account: agentAta, mint, authority: A, amount: 1n })]), 'forbidden_instruction'],
  ['unchecked Transfer (G3)', wire(agent, [tok.getTransferInstruction({ source: agentAta, destination: friendAta, authority: A, amount: 1n })]), 'forbidden_instruction'],
  ['Token-2022 TransferChecked, registered source', wire(agent, [tc(1n, {}, tok22)]), 'accept'],
  ['Token-2022 TransferChecked to unlisted destination', wire(agent, [tc(1n, { destination: strangerAta }, tok22)]), 'destination_not_allowed'],
  ['Token-2022 ApproveChecked (G3)', wire(agent, [tok22.getApproveCheckedInstruction({ source: agentAta, mint, delegate: friend, owner: A, amount: 1n, decimals: 6 })]), 'forbidden_instruction'],
  ['Token-2022 SetAuthority (G3)', wire(agent, [tok22.getSetAuthorityInstruction({ owned: agentAta, owner: A, authorityType: tok22.AuthorityType.AccountOwner, newAuthority: friend })]), 'forbidden_instruction'],
  ['Token-2022 unchecked Burn (G3)', wire(agent, [tok22.getBurnInstruction({ account: agentAta, mint, authority: A, amount: 1n })]), 'forbidden_instruction'],
  ['Token-2022 BurnChecked not recorded (G9)', wire(agent, [tok22.getBurnCheckedInstruction({ account: agentAta, mint, authority: A, amount: 1n, decimals: 6 })]), 'burn_mismatch'],
  ['unlisted program: Memo (G1)', wire(agent, [{ programAddress: MEMO, data: new Uint8Array([104, 105]) }]), 'program_not_allowed'],
  ['System transfer with a trailing byte (G4)', wire(agent, [sysTrailing as any]), 'unknown_instruction'],
  ['AdvanceNonceAccount / durable nonce (G4)', wire(agent, [getAdvanceNonceAccountInstruction({ nonceAccount: randAddr(), nonceAuthority: A }), sol(1n)]), 'unknown_instruction'],
  ['CreateAccount (G4)', wire(agent, [getCreateAccountInstruction({ payer: A, newAccount: noop(randAddr()), lamports: 1n, space: 0, programAddress: SYSTEM })]), 'header'],
  ['CU price over max', wire(agent, [price(100_001n), sol(1n)]), 'cu_price_too_high'],
  ['duplicate CU price', wire(agent, [price(1n), price(1n), sol(1n)]), 'duplicate_compute_budget'],
  ['huge CU limit x price fee pushes over cap', wire(agent, [price(100_000n), limit(1_400_000), sol(999_855_001n)]), 'over_spend'],
  // No limit: 200k CU for each instruction, the CU price included, so fee 5000 + 40000 (the runtime gives it 3000)
  ['CU price with no limit: the price instruction counts 200k CU too', wire(agent, [price(100_000n), sol(999_955_001n)]), 'over_spend'],
  ['CU price with no limit: at the cap', wire(agent, [price(100_000n), sol(999_955_000n)]), 'accept'],
  ['fee payer not the agent', wire(friend, [getTransferSolInstruction({ source: A, destination: friend, amount: 1n })]), 'header'],
  ['fee payer not the agent (single signer)', wire(stranger, [getTransferSolInstruction({ source: noop(stranger), destination: friend, amount: 1n })]), 'fee_payer'],
  ['trailing byte after message', extraByte, 'malformed'],
  ['duplicate account keys', dupKeys, 'duplicate_keys'],
  ['truncated', b64(bytes(okTx).slice(0, 100)), 'malformed'],
  ['empty', '', 'malformed'],
];

test('policy rules on hand cases', () => {
  const vs = checkMany(policy, cases.map((c) => c[1]));
  const got = cases.map(([name], i) => [name, vs[i].verdict === 'accept' ? 'accept' : vs[i].reason]);
  assert.deepEqual(got, cases.map(([name, , e]) => [name, e]));
});

test('accepted report lists programs, spends and fee', () => {
  const [v] = checkMany(policy, [okTx]);
  assert.equal(v.verdict, 'accept');
  assert.deepEqual(v.spends, [{ asset: 'SOL', amount: '500000000' }]);
  // fee = 5000 + ceil(1000 * 10000 / 1e6) = 5010
  assert.equal(v.max_fee_lamports, '5010');
});

test('v0 message with an address lookup table is rejected', () => {
  // kit compresses only with a lookup table; build by appending a table to a v0 message.
  const b = bytes(wire(agent, [sol(1n)], 0));
  const lut = new Uint8Array([1, ...randAddrBytes(), 1, 0, 0]);
  const withLut = new Uint8Array([...b.slice(0, b.length - 1), ...lut]);
  assert.equal(checkMany(policy, [b64(withLut)])[0].reason, 'address_lookups');
});

function randAddrBytes() { return Array.from(crypto.getRandomValues(new Uint8Array(32))); }
