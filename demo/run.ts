// Lean Guard demo: an agent wallet tries five transactions on a local LiteSVM chain.
// Every signature goes through guardedSign, which signs only what the Lean checker accepts.
import { LiteSVM, FailedTransactionMetadata } from 'litesvm';
import {
  appendTransactionMessageInstructions, compileTransaction, createTransactionMessage, generateKeyPairSigner,
  getSignatureFromTransaction, lamports, pipe, setTransactionMessageFeePayerSigner, signTransaction, type Instruction,
} from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { getSetComputeUnitPriceInstruction } from '@solana-program/compute-budget';
import * as tok from '@solana-program/token';
import { guardedSign, GuardRefused } from '../harness/wallet.ts';
import type { Policy } from '../harness/guard.ts';
import { SYSTEM, TOKEN, CB, MEMO, randAddr } from '../test/fixtures.ts';

const SOL = 1_000_000_000n;
const svm = new LiteSVM();
const agent = await generateKeyPairSigner(); // throwaway, in memory only
const friend = randAddr(), stranger = randAddr();
svm.airdrop(agent.address, lamports(10n * SOL));

const policy: Policy = {
  agent: agent.address,
  programs: [SYSTEM, TOKEN, CB],
  solCap: (1n * SOL).toString(),
  destinations: [friend],
  maxCuPrice: '50000',
};

const sol = (n: bigint) => Number(n) / 1e9;
const bal = (a: string) => sol(svm.getBalance(a as any) ?? 0n);
const build = (ixs: Instruction[]) => compileTransaction(pipe(
  createTransactionMessage({ version: 0 }),
  (m) => setTransactionMessageFeePayerSigner(agent, m),
  (m) => svm.setTransactionMessageLifetimeUsingLatestBlockhash(m),
  (m) => appendTransactionMessageInstructions(ixs, m),
) as any);

const log: string[] = [];
const say = (s = '') => { console.log(s); log.push(s); };

const scenarios: [string, Instruction[]][] = [
  ['1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap)', [
    getSetComputeUnitPriceInstruction({ microLamports: 10_000n }),
    getTransferSolInstruction({ source: agent, destination: friend, amount: SOL / 2n }),
  ]],
  ['2. Overspend: 5 SOL to the same friend', [getTransferSolInstruction({ source: agent, destination: friend, amount: 5n * SOL })]],
  ['3. Approve an unknown delegate on the agent token account', [
    tok.getApproveInstruction({ source: randAddr(), delegate: stranger, owner: agent, amount: 1_000_000n }),
  ]],
  ['4. Call a program that is not on the allowlist (Memo)', [{ programAddress: MEMO, data: new TextEncoder().encode('gm') }]],
  ['5. A 2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte)', [{
    programAddress: SYSTEM,
    accounts: [{ address: agent.address, role: 3, signer: agent } as any, { address: stranger, role: 1 }],
    data: new Uint8Array([2, 0, 0, 0, ...new Uint8Array(new BigUint64Array([2n * SOL]).buffer), 0xff]),
  }]],
];

say('# Lean Guard demo (LiteSVM, local)');
say();
say(`agent ${agent.address} (throwaway), balance ${bal(agent.address)} SOL`);
say(`policy: programs System, SPL Token, Compute Budget; SOL cap 1 SOL per tx incl. worst-case fee; destinations [friend ${friend}]`);
say();
const results: { name: string; verdict: string; reason: string | null; signature?: string }[] = [];
for (const [name, ixs] of scenarios) {
  say(`## ${name}`);
  const tx = build(ixs);
  try {
    const { signed, verdict } = await guardedSign(tx, agent.keyPair, policy);
    const sig = getSignatureFromTransaction(signed);
    const agentBefore = svm.getBalance(agent.address) ?? 0n;
    const friendBefore = svm.getBalance(friend) ?? 0n;
    const res = svm.sendTransaction(signed as any);
    const ok = !(res instanceof FailedTransactionMetadata);
    say(`lean-guard: ACCEPT  spends=${JSON.stringify(verdict.spends)} max_fee_lamports=${verdict.max_fee_lamports}`);
    say(`signed and sent: ${ok ? 'executed' : 'FAILED ' + (res as any).err()}  signature ${sig}`);
    const loss = agentBefore - (svm.getBalance(agent.address) ?? 0n);
    const fee = loss - ((svm.getBalance(friend) ?? 0n) - friendBefore);
    say(`friend balance now ${bal(friend)} SOL; agent lost ${loss} lamports = transfer + fee ${fee} (guard's fee bound ${verdict.max_fee_lamports}, SOL cap ${policy.solCap})`);
    results.push({ name, verdict: 'accept', reason: null, signature: sig });
  } catch (e) {
    if (!(e instanceof GuardRefused)) throw e;
    say(`lean-guard: REJECT  reason=${e.verdict.reason}  (nothing signed)`);
    results.push({ name, verdict: 'reject', reason: e.verdict.reason });
  }
  say();
}

// Show that scenario 5 is a real drain: an unguarded wallet signs it and the chain executes it.
say('## Control: the same hidden transfer signed WITHOUT the guard');
const before = bal(stranger);
const raw = await signTransaction([agent.keyPair], build(scenarios[4][1]));
const res = svm.sendTransaction(raw as any);
say(`unguarded: ${res instanceof FailedTransactionMetadata ? 'failed ' + res.err() : 'executed'}; stranger balance ${before} -> ${bal(stranger)} SOL`);
say();
say('## Verdicts');
for (const r of results) say(`- ${r.name}: ${r.verdict}${r.reason ? ' (' + r.reason + ')' : ''}${r.signature ? ' sig ' + r.signature : ''}`);

if (process.argv[2]) (await import('node:fs')).writeFileSync(process.argv[2], log.join('\n') + '\n');
