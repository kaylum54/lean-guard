// Read-only: fetch real transaction bytes from public RPCs (no keys, nothing sent) into test/data/.
// Run: node scripts/fetch-real-txs.ts
import { writeFileSync } from 'node:fs';

async function rpc(url: string, method: string, params: unknown[]) {
  const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
  const j: any = await r.json();
  if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`);
  return j.result;
}

for (const [net, url, want] of [['mainnet', 'https://api.mainnet-beta.solana.com', 1000], ['devnet', 'https://api.devnet.solana.com', 500]] as const) {
  const txs: string[] = [];
  let slot = (await rpc(url, 'getSlot', [{ commitment: 'finalized' }])) - 50;
  const slots: number[] = [];
  for (let tries = 0; txs.length < want && tries < 20; tries++) {
    try {
      const b = await rpc(url, 'getBlock', [slot, { encoding: 'base64', transactionDetails: 'full', rewards: false, maxSupportedTransactionVersion: 1, commitment: 'finalized' }]);
      for (const t of b?.transactions ?? []) if (txs.length < want) txs.push(t.transaction[0]);
      slots.push(slot);
    } catch (e) { console.log(`${net} slot ${slot}: ${(e as Error).message.slice(0, 80)}`); }
    slot -= 1;
  }
  writeFileSync(new URL(`../test/data/${net}-txs.txt`, import.meta.url), txs.join('\n') + '\n');
  console.log(`${net}: ${txs.length} txs from slots ${slots.join(',')}`);
}
