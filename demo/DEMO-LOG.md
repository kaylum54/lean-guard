# Lean Guard demo (LiteSVM, local)

agent B8C3exQBiPxrS4WKUZuX92RHope5bnUZPcQ5ZTcAeAqE (throwaway), balance 10 SOL
policy: programs System, SPL Token, Compute Budget; SOL cap 1 SOL per tx incl. worst-case fee; destinations [friend HWDjch4t5YYZTHyP29jjhhzUnAhavrSS2cBNvB8dV22R]

## 1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap)
lean-guard: ACCEPT  spends=[{"amount":"500000000","asset":"SOL"}] max_fee_lamports=7000
signed and sent: executed  signature 4hy62QbUJSxoFSGfh5DM5RN7jd1Vvv1jW16AJ5UmdDMAaifmMQBaG7rLBYeL85ihFrptisUvYKGo6WWgAvtPXF6z
friend balance now 0.5 SOL; agent lost 500005060 lamports = transfer + fee 5060 (guard's fee bound 7000, SOL cap 1000000000)

## 2. Overspend: 5 SOL to the same friend
lean-guard: REJECT  reason=over_spend  (nothing signed)

## 3. Approve an unknown delegate on the agent token account
lean-guard: REJECT  reason=forbidden_instruction  (nothing signed)

## 4. Call a program that is not on the allowlist (Memo)
lean-guard: REJECT  reason=program_not_allowed  (nothing signed)

## 5. A 2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte)
lean-guard: REJECT  reason=unknown_instruction  (nothing signed)

## Control: the same hidden transfer signed WITHOUT the guard
unguarded: executed; stranger balance 0 -> 2 SOL

## Verdicts
- 1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap): accept sig 4hy62QbUJSxoFSGfh5DM5RN7jd1Vvv1jW16AJ5UmdDMAaifmMQBaG7rLBYeL85ihFrptisUvYKGo6WWgAvtPXF6z
- 2. Overspend: 5 SOL to the same friend: reject (over_spend)
- 3. Approve an unknown delegate on the agent token account: reject (forbidden_instruction)
- 4. Call a program that is not on the allowlist (Memo): reject (program_not_allowed)
- 5. A 2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte): reject (unknown_instruction)
