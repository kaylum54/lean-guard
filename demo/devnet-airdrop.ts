// Devnet status check: make a throwaway keypair (saved only in gitignored demo/.keys/) and try one airdrop.
import { mkdirSync, writeFileSync, existsSync, readFileSync } from 'node:fs';
import { createKeyPairSignerFromBytes, createSolanaRpc, generateKeyPairSigner, lamports } from '@solana/kit';

const dir = new URL('./.keys/', import.meta.url);
const file = new URL('devnet-agent.json', dir);
mkdirSync(dir, { recursive: true });
let signer;
if (existsSync(file)) signer = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(readFileSync(file, 'utf8'))));
else {
  const kp = await crypto.subtle.generateKey('Ed25519', true, ['sign', 'verify']) as CryptoKeyPair;
  const pkcs8 = new Uint8Array(await crypto.subtle.exportKey('pkcs8', kp.privateKey)).slice(-32);
  const pub = new Uint8Array(await crypto.subtle.exportKey('raw', kp.publicKey));
  writeFileSync(file, JSON.stringify([...pkcs8, ...pub]));
  signer = await createKeyPairSignerFromBytes(new Uint8Array([...pkcs8, ...pub]));
}
console.log(`devnet throwaway address: ${signer.address}`);
const rpc = createSolanaRpc('https://api.devnet.solana.com');
try {
  const sig = await rpc.requestAirdrop(signer.address, lamports(1_000_000_000n)).send();
  console.log(`airdrop requested: ${sig}`);
} catch (e) {
  console.log(`airdrop failed: ${(e as Error).message.slice(0, 200)}`);
}
console.log(`balance: ${(await rpc.getBalance(signer.address).send()).value} lamports`);
