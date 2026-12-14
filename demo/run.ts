// Lean Guard demo: an agent wallet tries five transactions. Every signature goes through guardedSign,
// which signs only what the Lean checker accepts.
//   node demo/run.ts [--log demo/DEMO-LOG.md]                      local LiteSVM, throwaway agent (run in WSL)
//   node demo/run.ts --cluster devnet [--log demo/DEVNET-LOG.md]   devnet, agent from gitignored demo/.keys/
import { readFileSync, writeFileSync } from 'node:fs';
import {
  appendTransactionMessageInstructions, compileTransaction, createKeyPairSignerFromBytes, createSolanaRpc,
  createTransactionMessage, generateKeyPairSigner, getBase64EncodedWireTransaction, getSignatureFromTransaction,
  lamports, pipe, setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash, signTransaction,
  type Instruction, type Transaction,
} from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { getSetComputeUnitPriceInstruction } from '@solana-program/compute-budget';
import * as tok from '@solana-program/token';
import { guardedSign, GuardRefused } from '../harness/wallet.ts';
import type { Policy } from '../harness/guard.ts';
import { SYSTEM, TOKEN, CB, MEMO, randAddr } from '../test/fixtures.ts';

const arg = (k: string) => { const i = process.argv.indexOf(k); return i > 0 ? process.argv[i + 1] : undefined; };
const devnet = arg('--cluster') === 'devnet';
const SOL = 1_000_000_000n;

type Chain = {
  balance(a: string): Promise<bigint>;
  blockhash(): Promise<{ blockhash: any; lastValidBlockHeight: bigint }>;
  send(tx: Transaction): Promise<string | null>; // null on success, else the error
};

let agent: Awaited<ReturnType<typeof generateKeyPairSigner>>;
let chain: Chain;
if (devnet) {
  const bytes = new Uint8Array(JSON.parse(readFileSync(new URL('./.keys/devnet-agent.json', import.meta.url), 'utf8')));
  agent = await createKeyPairSignerFromBytes(bytes);
  const rpc = createSolanaRpc('https://api.devnet.solana.com');
  chain = {
    balance: async (a) => (await rpc.getBalance(a as any, { commitment: 'confirmed' }).send()).value,
    blockhash: async () => (await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send()).value,
    async send(tx) {
      const sig = await rpc.sendTransaction(getBase64EncodedWireTransaction(tx), { encoding: 'base64' }).send();
      for (let i = 0; i < 60; i++) {
        const s = (await rpc.getSignatureStatuses([sig]).send()).value[0];
        if (s?.err) return JSON.stringify(s.err);
        if (s?.confirmationStatus === 'confirmed' || s?.confirmationStatus === 'finalized') return null;
        await new Promise((r) => setTimeout(r, 1000));
      }
      return 'not confirmed within 60 s';
    },
  };
} else {
  const { LiteSVM, FailedTransactionMetadata } = await import('litesvm');
  const svm = new LiteSVM();
  agent = await generateKeyPairSigner(); // throwaway, in memory only
  svm.airdrop(agent.address, lamports(10n * SOL));
  chain = {
    balance: async (a) => svm.getBalance(a as any) ?? 0n,
    blockhash: async () => ({ blockhash: svm.latestBlockhash() as any, lastValidBlockHeight: 1_000_000n }),
    async send(tx) {
      const res = svm.sendTransaction(tx as any);
      return res instanceof FailedTransactionMetadata ? String(res.err()) : null;
    },
  };
}

const friend = randAddr(), stranger = randAddr();
const policy: Policy = {
  agent: agent.address,
  programs: [SYSTEM, TOKEN, CB],
  solCap: (1n * SOL).toString(),
  destinations: [friend],
  maxCuPrice: '50000',
};
const hidden = devnet ? SOL / 5n : 2n * SOL; // amount moved by the hidden transfer

const fmt = (n: bigint) => `${Number(n) / 1e9} SOL`;
const link = (sig: string) => devnet ? `https://explorer.solana.com/tx/${sig}?cluster=devnet` : sig;
const build = async (ixs: Instruction[]) => {
  const bh = await chain.blockhash();
  return compileTransaction(pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayerSigner(agent, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
    (m) => appendTransactionMessageInstructions(ixs, m),
  ) as any);
};

const log: string[] = [];
const say = (s = '') => { console.log(s); log.push(s); };
const balances = async (when: string) => {
  say(`balances ${when} (read from chain): agent ${fmt(await chain.balance(agent.address))}, friend ${fmt(await chain.balance(friend))}, stranger ${fmt(await chain.balance(stranger))}`);
};

const hiddenIx: Instruction = {
  programAddress: SYSTEM,
  accounts: [{ address: agent.address, role: 3, signer: agent } as any, { address: stranger, role: 1 }],
  data: new Uint8Array([2, 0, 0, 0, ...new Uint8Array(new BigUint64Array([hidden]).buffer), 0xff]),
};
const scenarios: [string, Instruction[]][] = [
  ['1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap)', [
    getSetComputeUnitPriceInstruction({ microLamports: 10_000n }),
    getTransferSolInstruction({ source: agent, destination: friend, amount: SOL / 2n }),
  ]],
  ['2. Overspend: 5 SOL to the same friend', [getTransferSolInstruction({ source: agent, destination: friend, amount: 5n * SOL })]],
  // Rejected before signing, so the token account need not exist on chain.
  ['3. Approve an unknown delegate on the agent token account', [
    tok.getApproveInstruction({ source: randAddr(), delegate: stranger, owner: agent, amount: 1_000_000n }),
  ]],
  ['4. Call a program that is not on the allowlist (Memo)', [{ programAddress: MEMO, data: new TextEncoder().encode('gm') }]],
  [`5. A ${fmt(hidden)} transfer to a stranger hidden in a malformed System instruction (one trailing byte)`, [hiddenIx]],
];

say(`# Lean Guard demo (${devnet ? 'devnet, https://api.devnet.solana.com' : 'LiteSVM, local'})`);
say();
say(`agent ${agent.address} (throwaway${devnet ? ', funded by Kay on devnet' : ''})`);
say(`friend ${friend} (allowlisted), stranger ${stranger} (fresh throwaway, not allowlisted)`);
say('policy: programs System, SPL Token, Compute Budget; SOL cap 1 SOL per tx incl. worst-case fee; destinations [friend]');
await balances('before');
say();
const results: { name: string; verdict: string; reason: string | null; signature?: string }[] = [];
for (const [name, ixs] of scenarios) {
  say(`## ${name}`);
  const tx = await build(ixs);
  try {
    const { signed, verdict } = await guardedSign(tx, agent.keyPair, policy);
    const sig = getSignatureFromTransaction(signed);
    const agentBefore = await chain.balance(agent.address), friendBefore = await chain.balance(friend);
    const err = await chain.send(signed);
    const loss = agentBefore - (await chain.balance(agent.address));
    const fee = loss - ((await chain.balance(friend)) - friendBefore);
    say(`lean-guard: ACCEPT  spends=${JSON.stringify(verdict.spends)} max_fee_lamports=${verdict.max_fee_lamports}`);
    say(`signed and sent: ${err ? 'FAILED ' + err : devnet ? 'confirmed' : 'executed'}  ${link(sig)}`);
    say(`agent lost ${loss} lamports = transfer + fee ${fee} (guard's fee bound ${verdict.max_fee_lamports}, SOL cap ${policy.solCap})`);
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
const before = await chain.balance(stranger);
const raw = await signTransaction([agent.keyPair], await build([hiddenIx]));
const err = await chain.send(raw);
say(`unguarded: ${err ? 'failed ' + err : devnet ? 'confirmed' : 'executed'}  ${link(getSignatureFromTransaction(raw))}`);
say(`stranger balance ${fmt(before)} -> ${fmt(await chain.balance(stranger))}`);
say();
await balances('after');
say();
say('## Verdicts');
for (const r of results) say(`- ${r.name}: ${r.verdict}${r.reason ? ' (' + r.reason + ')' : ''}${r.signature ? ' ' + link(r.signature) : ''}`);

const out = arg('--log');
if (out) writeFileSync(out, log.join('\n') + '\n');
