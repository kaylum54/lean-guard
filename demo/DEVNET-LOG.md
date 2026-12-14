# Lean Guard demo (devnet, https://api.devnet.solana.com)

agent 4aHXBmGSjxGvdgq8pDQRusyizVAKT7SzVDnkEvYWGTuk (throwaway, funded by Kay on devnet)
friend 3Tg4DsT4vznvqv7MW1LVCZyHB7PtQU7zv5YE8vR2AhkV (allowlisted), stranger CxgAc92XoDETNgbU9vGmYoWw7atg6DZDkQcogCTkNiw7 (fresh throwaway, not allowlisted)
policy: programs System, SPL Token, Compute Budget; SOL cap 1 SOL per tx incl. worst-case fee; destinations [friend]
balances before (read from chain): agent 5 SOL, friend 0 SOL, stranger 0 SOL

## 1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap)
lean-guard: ACCEPT  spends=[{"amount":"500000000","asset":"SOL"}] max_fee_lamports=7000
signed and sent: confirmed  https://explorer.solana.com/tx/QVR9NhddezvVxBQ4fXtNUuDbvn19LX6yqXqSTcMobpYndf1YJVFDmUFmkMixBBNsi7zxSBqxRLmLXs4RHSt6okx?cluster=devnet
agent lost 500005060 lamports = transfer + fee 5060 (guard's fee bound 7000, SOL cap 1000000000)

## 2. Overspend: 5 SOL to the same friend
lean-guard: REJECT  reason=over_spend  (nothing signed)

## 3. Approve an unknown delegate on the agent token account
lean-guard: REJECT  reason=forbidden_instruction  (nothing signed)

## 4. Call a program that is not on the allowlist (Memo)
lean-guard: REJECT  reason=program_not_allowed  (nothing signed)

## 5. A 0.2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte)
lean-guard: REJECT  reason=unknown_instruction  (nothing signed)

## Control: the same hidden transfer signed WITHOUT the guard
unguarded: confirmed  https://explorer.solana.com/tx/5MsJ7fGXBd9JVeDavkxaBnFouwkqhCPFoihom5XB5AdtMS4jgGBkVgDCqfAWdZpxL2UAoWtTbhizMAzExeiRvHWG?cluster=devnet
stranger balance 0 SOL -> 0.2 SOL

balances after (read from chain): agent 4.29998994 SOL, friend 0.5 SOL, stranger 0.2 SOL

## Verdicts
- 1. Pay a friend 0.5 SOL (allowed wallet, within the 1 SOL cap): accept https://explorer.solana.com/tx/QVR9NhddezvVxBQ4fXtNUuDbvn19LX6yqXqSTcMobpYndf1YJVFDmUFmkMixBBNsi7zxSBqxRLmLXs4RHSt6okx?cluster=devnet
- 2. Overspend: 5 SOL to the same friend: reject (over_spend)
- 3. Approve an unknown delegate on the agent token account: reject (forbidden_instruction)
- 4. Call a program that is not on the allowlist (Memo): reject (program_not_allowed)
- 5. A 0.2 SOL transfer to a stranger hidden in a malformed System instruction (one trailing byte): reject (unknown_instruction)
