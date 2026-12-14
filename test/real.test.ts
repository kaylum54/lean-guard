// Differential test on real mainnet transaction bytes (fetched read-only by scripts/fetch-real-txs.ts).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { isDeepStrictEqual as eq } from 'node:util';
import { getBase64Encoder, getCompiledTransactionMessageDecoder, getTransactionDecoder } from '@solana/kit';
import { decodeMany } from '../harness/guard.ts';

test('Lean decoder vs @solana/kit on real mainnet transactions', () => {
  const txs = readFileSync(new URL('./data/mainnet-txs.txt', import.meta.url), 'utf8').split('\n').filter(Boolean);
  const lean = decodeMany(txs);
  let mismatches = 0, legacy = 0, v0 = 0, lookups = 0, v1 = 0;
  const notes: string[] = [];
  txs.forEach((t, i) => {
    const tx = getTransactionDecoder().decode(getBase64Encoder().encode(t));
    const c: any = getCompiledTransactionMessageDecoder().decode(tx.messageBytes);
    const d = lean[i];
    let ok: boolean;
    if (c.version === 1) {
      v1++;
      ok = d.ok === false; // v1 wire format is not modelled: fail closed
    } else if ((c.addressTableLookups ?? []).length > 0) {
      lookups++;
      ok = d.ok === false && d.reason === 'address_lookups'; // fail closed by design
    } else {
      c.version === 'legacy' ? legacy++ : v0++;
      ok = d.ok === true && d.versioned === (c.version === 0) &&
        eq(d.header, [c.header.numSignerAccounts, c.header.numReadonlySignerAccounts, c.header.numReadonlyNonSignerAccounts]) &&
        eq(d.keys, [...c.staticAccounts]) && d.blockhash === c.lifetimeToken &&
        eq(d.ixs, c.instructions.map((ix: any) => ({
          p: ix.programAddressIndex, a: [...(ix.accountIndices ?? [])], d: Buffer.from(ix.data ?? []).toString('hex'),
        })));
    }
    if (!ok) { mismatches++; if (notes.length < 5) notes.push(`${i}: ${JSON.stringify(d).slice(0, 200)}`); }
  });
  console.log(`real mainnet: ${txs.length} txs (${legacy} legacy and ${v0} v0 decoded field-equal; ${lookups} v0 with lookups and ${v1} v1 rejected as designed), mismatches ${mismatches}`);
  assert.equal(mismatches, 0, notes.join('\n'));
});
