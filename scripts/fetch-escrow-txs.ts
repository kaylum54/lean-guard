// Read-only: every transaction of Lean Directory's mainnet bounty escrow, plus the current data of each escrow a
// release names. Writes test/data/escrow-mainnet.json for test/escrow.test.ts. Sends nothing.
//   node scripts/fetch-escrow-txs.ts [rpc]
import { writeFileSync } from 'node:fs';
import { getBase64Encoder, getCompiledTransactionMessageDecoder, getTransactionDecoder } from '@solana/kit';

const PROGRAM = 'VgcGtHzPR83hQ9Fq1BL3zDtq9M5SXoMEhhtBgnuTbRA';
const RPC = process.argv[2] ?? 'https://api.mainnet-beta.solana.com';
const rpc = async (method: string, params: unknown[]) => {
  const r = await (await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) })).json();
  if (r.error) throw new Error(`${method}: ${JSON.stringify(r.error)}`);
  return r.result;
};

const sigs = await rpc('getSignaturesForAddress', [PROGRAM, { limit: 1000, commitment: 'finalized' }]);
const txs = [];
const escrows: Record<string, string> = {};
for (const s of sigs) {
  const t = await rpc('getTransaction', [s.signature, { encoding: 'base64', maxSupportedTransactionVersion: 1, commitment: 'finalized' }]);
  const base64 = t.transaction[0];
  const msg: any = getCompiledTransactionMessageDecoder().decode(getTransactionDecoder().decode(getBase64Encoder().encode(base64)).messageBytes);
  const keys = [...msg.staticAccounts];
  const tags = msg.instructions.filter((ix: any) => keys[ix.programAddressIndex] === PROGRAM).map((ix: any) => ix.data[0]);
  for (const ix of msg.instructions) {
    if (keys[ix.programAddressIndex] === PROGRAM && ix.data[0] === 2) escrows[keys[ix.accountIndices[0]]] ??= '';
  }
  txs.push({ signature: s.signature, slot: t.slot, err: t.meta.err, feePayer: keys[0], escrowTags: tags, base64 });
}
for (const e of Object.keys(escrows)) {
  const a = await rpc('getAccountInfo', [e, { encoding: 'base64', commitment: 'finalized' }]);
  if (a.value.owner !== PROGRAM) throw new Error(`${e} is not owned by the escrow program`);
  escrows[e] = a.value.data[0];
}
writeFileSync(new URL('../test/data/escrow-mainnet.json', import.meta.url), JSON.stringify({ program: PROGRAM, fetched: new Date().toISOString(), rpc: RPC, txs, escrows }, null, 1) + '\n');
console.log(`escrow program ${PROGRAM}: ${txs.length} txs, ${Object.keys(escrows).length} released escrow(s)`);
