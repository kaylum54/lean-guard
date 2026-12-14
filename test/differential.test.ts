// Differential tests: the Lean decoder against @solana/kit's own compiler/encoder on random transactions.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import {
  AccountRole, compileTransactionMessage, createTransactionMessage, getBase64EncodedWireTransaction,
  pipe, setTransactionMessageFeePayer, setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  compileTransaction, getBase64Decoder, getBase64Encoder, type Address, type Instruction,
} from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import * as tok from '@solana-program/token';
import { decodeMany, checkMany } from '../harness/guard.ts';
import { randAddr, blockhash, noop, SYSTEM, TOKEN, CB, world, wire } from './fixtures.ts';

const N = 1000;
const ri = (n: number) => Math.floor(Math.random() * n);
const roles = [AccountRole.READONLY, AccountRole.WRITABLE, AccountRole.READONLY_SIGNER, AccountRole.WRITABLE_SIGNER];

function randomMessage() {
  const payer = randAddr();
  const pool: Address[] = [payer, ...Array.from({ length: 1 + ri(8) }, randAddr)];
  const progs = [SYSTEM, TOKEN, CB, randAddr(), randAddr()];
  const ixs: Instruction[] = Array.from({ length: 1 + ri(5) }, () => ({
    programAddress: progs[ri(progs.length)],
    accounts: Array.from({ length: ri(6) }, () => ({ address: pool[ri(pool.length)], role: roles[ri(4)] })),
    data: crypto.getRandomValues(new Uint8Array(ri(3) === 0 ? 200 + ri(300) : ri(40))),
  }));
  return pipe(
    createTransactionMessage({ version: ri(2) ? 'legacy' : 0 }),
    (m) => setTransactionMessageFeePayer(payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(blockhash(), m),
    (m) => appendTransactionMessageInstructions(ixs, m),
  );
}

test(`Lean decoder agrees with @solana/kit on ${N} random transactions`, () => {
  const msgs = Array.from({ length: N }, randomMessage);
  const compiled = msgs.map((m) => compileTransactionMessage(m as any) as any);
  const txs = msgs.map((m) => getBase64EncodedWireTransaction(compileTransaction(m as any)));
  const decoded = decodeMany(txs);
  assert.equal(decoded.length, N);
  let versioned = 0, ixCount = 0;
  for (let i = 0; i < N; i++) {
    const c = compiled[i], d = decoded[i];
    assert.equal(d.ok, true, `tx ${i}: ${d.reason}`);
    assert.equal(d.versioned, c.version === 0);
    assert.deepEqual(d.header, [c.header.numSignerAccounts, c.header.numReadonlySignerAccounts, c.header.numReadonlyNonSignerAccounts]);
    assert.deepEqual(d.keys, c.staticAccounts);
    assert.equal(d.blockhash, c.lifetimeToken);
    assert.deepEqual(d.ixs, c.instructions.map((ix: any) => ({
      p: ix.programAddressIndex, a: ix.accountIndices ?? [], d: Buffer.from(ix.data ?? []).toString('hex'),
    })));
    versioned += d.versioned ? 1 : 0;
    ixCount += d.ixs.length;
  }
  console.log(`differential: ${N} txs, ${versioned} v0, ${ixCount} instructions, all fields equal`);
});

test('every strict prefix of a valid transaction is rejected as malformed', () => {
  const txs = Array.from({ length: 50 }, () => getBase64EncodedWireTransaction(compileTransaction(randomMessage() as any)));
  const cuts: string[] = [];
  for (const t of txs) {
    const b = getBase64Encoder().encode(t) as Uint8Array;
    for (let k = 0; k < 6; k++) cuts.push(getBase64Decoder().decode(b.slice(0, ri(b.length))));
  }
  const d = decodeMany(cuts);
  assert.ok(d.every((x) => x.ok === false), 'a truncated transaction decoded');
  console.log(`truncation: ${cuts.length} prefixes, all rejected`);
});

test('instruction-data decoder agrees with @solana-program builders on random amounts', () => {
  const W = world();
  const policy = { ...W.policy, solCap: (2n ** 64n).toString(), tokenCaps: { [W.mint]: (2n ** 64n).toString() } };
  const amounts = Array.from({ length: 200 }, () => BigInt.asUintN(ri(2) ? 64 : 30, BigInt('0x' + Buffer.from(crypto.getRandomValues(new Uint8Array(8))).toString('hex'))));
  const txs = amounts.map((a, i) => i % 2
    ? wire(W.agent, [getTransferSolInstruction({ source: noop(W.agent), destination: W.friend, amount: a })])
    : wire(W.agent, [tok.getTransferCheckedInstruction({ source: W.agentAta, mint: W.mint, destination: W.friendAta, authority: noop(W.agent), amount: a, decimals: 9 })]));
  const vs = checkMany(policy, txs);
  for (let i = 0; i < amounts.length; i++) {
    const v = vs[i];
    // SOL near 2^64 can exceed the cap once the fee is added; the amount must still match.
    assert.equal(v.spends?.[0]?.amount, amounts[i].toString(), `amount ${i}`);
    assert.equal(v.spends?.[0]?.asset, i % 2 ? 'SOL' : W.mint);
  }
  console.log(`op decoder: ${amounts.length} random amounts match`);
});
