// guardedSign: the agent wallet signs only what the Lean checker accepted, byte for byte.
import { getAddressFromPublicKey, getBase64EncodedWireTransaction, signTransaction, type Transaction } from '@solana/kit';
import { checkTransaction, type Policy, type Verdict } from './guard.ts';

export class GuardRefused extends Error {
  verdict: Verdict;
  constructor(v: Verdict) {
    super(`lean-guard refused: ${v.verdict} ${v.reason ?? ''}`.trim());
    this.verdict = v;
  }
}

export async function guardedSign(
  tx: Transaction,
  keyPair: CryptoKeyPair,
  policy: Policy,
  check: (p: Policy, b64: string) => Verdict = checkTransaction,
) {
  // The policy's agent is the only key this wallet will sign for.
  if ((await getAddressFromPublicKey(keyPair.publicKey)) !== policy.agent) {
    throw new GuardRefused({ verdict: 'error', reason: 'signer is not the policy agent' });
  }
  // Private copy: the bytes checked are exactly the bytes signed.
  const messageBytes = new Uint8Array(tx.messageBytes) as unknown as Transaction['messageBytes'];
  const pinned = Object.freeze({ ...tx, messageBytes, signatures: Object.freeze({ ...tx.signatures }) }) as Transaction;
  const wire = getBase64EncodedWireTransaction(pinned);
  const verdict = check(policy, wire);
  if (verdict.verdict !== 'accept') throw new GuardRefused(verdict);
  const signed = await signTransaction([keyPair], pinned);
  if (getBase64EncodedWireTransaction({ ...signed, signatures: pinned.signatures }) !== wire) {
    throw new GuardRefused({ verdict: 'error', reason: 'message changed after check' });
  }
  return { signed, verdict };
}
