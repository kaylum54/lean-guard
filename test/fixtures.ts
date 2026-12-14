// Shared builders: real @solana/kit transactions, zero-filled signatures, base64 wire format.
import {
  address, appendTransactionMessageInstructions, compileTransaction, createNoopSigner, createTransactionMessage,
  getAddressDecoder, getBase64EncodedWireTransaction, pipe, setTransactionMessageFeePayer,
  setTransactionMessageLifetimeUsingBlockhash, type Address, type Instruction,
} from '@solana/kit';
import { randomBytes } from 'node:crypto';
import type { Policy } from '../harness/guard.ts';

export const SYSTEM = address('11111111111111111111111111111111');
export const TOKEN = address('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
export const TOKEN22 = address('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb');
export const CB = address('ComputeBudget111111111111111111111111111111');
export const MEMO = address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');

export const randAddr = (): Address => getAddressDecoder().decode(randomBytes(32));
export const blockhash = () => ({ blockhash: randAddr() as any, lastValidBlockHeight: 100n });
export const noop = (a: Address) => createNoopSigner(a);

export function compile(feePayer: Address, ixs: Instruction[], version: 'legacy' | 0 = 'legacy', bh = blockhash()) {
  const msg = pipe(
    createTransactionMessage({ version }),
    (m) => setTransactionMessageFeePayer(feePayer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
    (m) => appendTransactionMessageInstructions(ixs, m),
  );
  return compileTransaction(msg as any);
}

export const wire = (feePayer: Address, ixs: Instruction[], version: 'legacy' | 0 = 'legacy') =>
  getBase64EncodedWireTransaction(compile(feePayer, ixs, version));

/** A world with an agent, an allowed wallet, a registered token account, a mint and a policy. */
export function world() {
  const w = {
    agent: randAddr(), friend: randAddr(), stranger: randAddr(),
    mint: randAddr(), agentAta: randAddr(), friendAta: randAddr(), strangerAta: randAddr(),
  };
  const policy: Policy = {
    agent: w.agent,
    programs: [SYSTEM, TOKEN, TOKEN22, CB],
    solCap: '1000000000', // 1 SOL including the worst-case fee
    tokenCaps: { [w.mint]: '5000000' },
    tokenAccounts: { [w.agentAta]: w.mint },
    destinations: [w.friend, w.friendAta],
    maxCuPrice: '100000',
  };
  return { ...w, policy };
}
