# Wiring Lean Guard into Lean Directory's escrow payouts

Status, 15 Dec 2026: applied. leansvm wires the guard into every transaction the payout, sponsor and agent keys sign (`packages/x402-payout/src/lean-guard.mjs`, `guardedSend`), including the ATA create, the commit and the burn that this note says the guard cannot check; G6, G8 and G9 in `PROOFS.md` now cover them. The sections below are the original proposal for the release only and are kept for the reasoning; the code in leansvm is the current form.

Original note: this is the change for the escrow session or Kay to apply in `leansvm`.

## Where a payout is signed

The x402 signing page (`ops/x402/sign/serve.mjs`, `review.mjs`) does not build escrow payouts. It builds the fund wallet's x402-rail steps for Phantom (`open` reward account and approval, `fund-burn`, `burn`), all Token-2022 instructions that Lean Guard rejects today (`token2022_unsupported`). It refuses escrow-rail bounties and points to `ops/escrow/sign-open.mjs`.

An escrow payout is the escrow program's `release` (tag 2). The only one on mainnet so far, [4g3BYBzr…](https://solscan.io/tx/4g3BYBzrNPjEsQZVoRnvEuSjMX2dYvATsETLWQtSio9nzjoC7V3tXpyHHSVpdygRPKAd3YXAx8f3sNon6SYWD2AH) (b-rehearsal, 1 $LDR), holds two instructions: Compute Budget `SetComputeUnitLimit(400000)` and the escrow `release`. No memo, no SPL transfer at the top level (the escrow makes the Token-2022 `TransferChecked` by CPI). It was signed and paid for by the keeper key `68EWJZxq…`, in `packages/x402-payout/src/escrow-flow.mjs`, `releaseEscrow`, through `sendIxs(chain, keeper, [...])`. So the payout's signing wallet is the keeper key, and the guard belongs there.

The keeper also sends `ensureRecipientAta` (an idempotent ATA create) before the release. That transaction moves no reward and is not guarded; Lean Guard has no ATA-program decoder and would reject it.

## The change (escrow-flow.mjs, releaseEscrow)

Replace the line `const sig = await sendIxs(chain, keeper, [getSetComputeUnitLimitInstruction({ units: 400_000 }), kitIx(rel.ix)]);` with:

```js
const bh = await chain.blockhash();
const tx = compileTransaction(pipe(createTransactionMessage({ version: 0 }), (m) => setTransactionMessageFeePayerSigner(keeper, m),
  (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m), (m) => appendTransactionMessageInstructions([getSetComputeUnitLimitInstruction({ units: 400_000 }), kitIx(rel.ix)], m)));
const policy = { agent: keeper.address, programs: ['ComputeBudget111111111111111111111111111111', ESCROW_PROGRAM], solCap: '10000000', destinations: [], maxCuPrice: '0',
  payouts: [{ escrow, commitment: r.cpda, committer: r.committer, payTo: r.payout, payToAccount: await ataFor(r.payout, s.mint), amount: String(rewardOf(s, bounty)), escrowData: Buffer.from((await chain.getAccount(escrow)).data).toString('base64') }] };
const dir = mkdtempSync(join(tmpdir(), 'guard-')), pf = join(dir, 'policy.json'); writeFileSync(pf, JSON.stringify(policy));
const g = spawnSync(process.env.LEAN_GUARD_BIN ?? 'lean-guard', [pf, getBase64EncodedWireTransaction(tx)], { encoding: 'utf8' }); rmSync(dir, { recursive: true, force: true });
const v = (() => { try { return JSON.parse(g.stdout); } catch { return null; } })();
if (g.status !== 0 || v?.verdict !== 'accept') throw new Error(`Lean Guard refused the release of ${bounty}: ${v?.reason ?? g.stderr ?? g.error}`);
const sig = await chain.send(await signTransaction([keeper.keyPair], tx)); // signs the bytes the guard checked
```

Imports to add: `compileTransaction`, `pipe`, `createTransactionMessage`, `setTransactionMessageFeePayerSigner`, `setTransactionMessageLifetimeUsingBlockhash`, `appendTransactionMessageInstructions`, `getBase64EncodedWireTransaction`, `signTransaction` from `@solana/kit`; `spawnSync` (already imported is `execFileSync`); `mkdtempSync`, `rmSync` from `node:fs` (`writeFileSync` is there); `tmpdir` from `node:os`. `ataFor` and `rewardOf` are already imported.

`LEAN_GUARD_BIN` is the `lean-guard` executable built by `scripts/build.sh` (a Linux binary: on Windows call it through `wsl -d Ubuntu -- <path>`, as `harness/guard.ts` does). Any failure to run it refuses the release.

## What the guard then checks

With that policy, `lean-guard` accepts the release only if (G1, G4, G6, G7 in `PROOFS.md`): the keeper is the only signer and fee payer; the only programs are Compute Budget and the escrow; every escrow instruction is a `release` with exactly 8 accounts, naming the recorded escrow, commitment and committer and the escrow's own mint and verifier, paying `r.payout` (release data) into `ataFor(r.payout, mint)` through Token-2022; the escrow's data as read just before has that release's vault and a reward of at most `rewardOf(s, bounty)`; no other escrow instruction (open, commit, withdraw, close_commitment, rotate_attestor); fees within 0.01 SOL. Run on the real b-rehearsal release with its record, it accepts (`test/escrow.test.ts`).

## What it does not cover

- The commit, which fixes the payee as `sha256(proof_hash ‖ payout ‖ salt)`. It is signed by the attestor agent; the guard has no SHA-256 and does not check it. The release is still pinned: the escrow pays only a release whose revealed payout hashes to the commitment, and the guard pins that payout to the record.
- The record itself (`r.payout`, the reward). If the record is wrong, the guard enforces the wrong record.
- The escrow data is read by the caller; the guard trusts it is the chain's (the reward is fixed at `open`).
- `open`, signed by the fund wallet in Phantom through `ops/escrow/sign-open.mjs`, which also creates the vault (System `CreateAccountWithSeed`, Token-2022 `InitializeAccount3`). Lean Guard rejects it today.
