# Lean Guard demo (LiteSVM, local)

agent Dh1YAn2gLWz1ygjyTkz5XDkwoQZuudDadvtfiGn6ibPm (throwaway)
friend 44KJ4ANiEubfHW4jcCAq2N97QPzh2ithp5i5u29zatc4 (allowlisted), stranger EGUbnAoRqHpq13uptgsxi1YCbVwDBcD2KwAFbPr6qFrN (fresh throwaway, not allowlisted)
policy: programs System, SPL Token, Compute Budget; SOL cap 1 SOL per tx incl. worst-case fee; destinations [friend]
balances before (read from chain): agent 10 SOL, friend 0 SOL, stranger 0 SOL

## 1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap)
lean-guard: ACCEPT  spends=[{"amount":"500000000","asset":"SOL"}] max_fee_lamports=7000
signed and sent: executed  35vMLa4PD3RDvpFdw3r3CVMn5LtKrMDYsPJv4s61ovT9EFdChHfmXPAN5mogRgeJ1iK5o1gAU2eRyuctxDUDyywB
agent lost 500005060 lamports = transfer + fee 5060 (guard's fee bound 7000, SOL cap 1000000000)

## 2. Overspend: 5 SOL to the same friend
lean-guard: REJECT  reason=over_spend  (nothing signed)

## 3. Approve an unknown delegate on the agent token account
lean-guard: REJECT  reason=forbidden_instruction  (nothing signed)

## 4. Call a program that is not on the allowlist (Memo)
lean-guard: REJECT  reason=program_not_allowed  (nothing signed)

## 5. A 2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte)
lean-guard: REJECT  reason=unknown_instruction  (nothing signed)

## Control: the same hidden transfer signed WITHOUT the guard
unguarded: executed  5KtjYvWhmS1LYNdGptvLg4xX3RZk5aamFz6YMaTsnYpQuacsFCpBvFCczEDhwxhKkr9KG82x19DVP9iSUxPBR5vV
stranger balance 0 SOL -> 2 SOL

balances after (read from chain): agent 7.49998994 SOL, friend 0.5 SOL, stranger 2 SOL

## Verdicts
- 1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap): accept 35vMLa4PD3RDvpFdw3r3CVMn5LtKrMDYsPJv4s61ovT9EFdChHfmXPAN5mogRgeJ1iK5o1gAU2eRyuctxDUDyywB
- 2. Overspend: 5 SOL to the same friend: reject (over_spend)
- 3. Approve an unknown delegate on the agent token account: reject (forbidden_instruction)
- 4. Call a program that is not on the allowlist (Memo): reject (program_not_allowed)
- 5. A 2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte): reject (unknown_instruction)
