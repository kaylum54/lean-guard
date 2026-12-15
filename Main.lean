import LeanGuard
import Lean.Data.Json

/-! CLI. Untrusted-input plumbing (JSON, base58, base64) lives here, outside the proved core.

  lean-guard <policy.json> [base64-tx]   check one tx (tx from stdin if omitted)
  lean-guard --batch <policy.json>       one base64 tx per stdin line -> one JSON verdict per line
  lean-guard --decode                    one base64 tx per stdin line -> decoded message JSON per line
  lean-guard --sha256                    one base64 input per stdin line -> its SHA-256 in hex per line (tests)

Exit codes (single check): 0 accept, 1 reject, 2 bad input. -/

open Lean LeanGuard

def b58chars : List Char := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

partial def natToB58 (n : Nat) (acc : List Char) : List Char :=
  if n = 0 then acc else natToB58 (n / 58) (b58chars[n % 58]! :: acc)

def b58encode (bs : List UInt8) : String :=
  let zeros := (bs.takeWhile (· == 0)).length
  let n := bs.foldl (fun acc b => acc * 256 + b.toNat) 0
  String.ofList (List.replicate zeros '1' ++ natToB58 n [])

partial def natToBytes (n : Nat) (acc : List UInt8) : List UInt8 :=
  if n = 0 then acc else natToBytes (n / 256) (UInt8.ofNat (n % 256) :: acc)

/-- Decode a base58 address; must be exactly 32 bytes. -/
def b58decode32 (s : String) : Option Pubkey := do
  let cs := s.toList
  let ones := (cs.takeWhile (· == '1')).length
  let n ← cs.foldlM (fun acc c => (b58chars.idxOf? c).map (acc * 58 + ·)) 0
  let out := List.replicate ones 0 ++ natToBytes n []
  if out.length = 32 then some out else none

def b64val (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '+' then some 62 else if c = '/' then some 63 else none

def b64decode (s : String) : Option Bytes := do
  let cs := (s.trimAscii.toString.toList.filter (· != '='))
  let (_, _, out) ← cs.foldlM (init := (0, 0, ([] : List UInt8))) fun (acc, bits, out) c => do
    let v ← b64val c
    let acc := acc * 64 + v
    let bits := bits + 6
    if bits ≥ 8 then
      let bits := bits - 8
      pure (acc % 2 ^ bits, bits, UInt8.ofNat (acc / 2 ^ bits) :: out)
    else pure (acc, bits, out)
  pure out.reverse

def hex (bs : Bytes) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (bs.flatMap fun b => [d[b.toNat / 16]!, d[b.toNat % 16]!])

def getNat (j : Json) : Except String Nat :=
  match j with
  | .num _ => j.getNat?
  | .str s => match s.toNat? with | some n => .ok n | none => .error s!"not a number: {s}"
  | _ => .error "expected number"

def getKey (j : Json) : Except String Pubkey := do
  let s ← j.getStr?
  match b58decode32 s with | some k => pure k | none => throw s!"bad address: {s}"

def getKeys (j : Json) (f : String) : Except String (List Pubkey) := do
  let arr ← (j.getObjValD f).getArr?
  arr.toList.mapM getKey

def getMap (j : Json) (f : String) (val : Json → Except String α) : Except String (List (Pubkey × α)) := do
  match j.getObjValD f with
  | .null => pure []
  | .obj kvs => kvs.toList.mapM fun (k, v) => do
      let key ← getKey (.str k)
      pure (key, ← val v)
  | _ => throw s!"{f} must be an object"

def parsePayout (j : Json) : Except String Payout := do
  let d ← (j.getObjValD "escrowData").getStr?
  pure {
    escrow := ← getKey (j.getObjValD "escrow")
    commitment := ← getKey (j.getObjValD "commitment")
    committer := ← getKey (j.getObjValD "committer")
    payTo := ← getKey (j.getObjValD "payTo")
    payToAccount := ← getKey (j.getObjValD "payToAccount")
    amount := ← getNat (j.getObjValD "amount")
    escrowData := ← match b64decode d with | some b => pure b | none => throw "escrowData: bad base64"
  }

def getBytes (j : Json) (f : String) : Except String Bytes := do
  match b64decode (← (j.getObjValD f).getStr?) with | some b => pure b | none => throw s!"{f}: bad base64"

def getHex32 (j : Json) (f : String) : Except String Bytes := do
  let s ← (j.getObjValD f).getStr?
  let cs := s.toList
  let v (c : Char) : Option Nat := if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  if cs.length ≠ 64 then throw s!"{f}: 64 lowercase hex characters"
  (List.range 32).mapM fun i => match v cs[2 * i]!, v cs[2 * i + 1]! with
    | some a, some b => pure (UInt8.ofNat (16 * a + b))
    | _, _ => throw s!"{f}: not hex"

def getList (j : Json) (f : String) (g : Json → Except String α) : Except String (List α) := do
  match j.getObjValD f with
  | .null => pure []
  | v => (← v.getArr?).toList.mapM g

def parsePolicy (j : Json) : Except String Policy := do
  pure {
    agent := ← getKey (j.getObjValD "agent")
    programs := ← getKeys j "programs"
    solCap := ← getNat (j.getObjValD "solCap")
    tokenCaps := ← getMap j "tokenCaps" getNat
    tokenAccounts := ← getMap j "tokenAccounts" getKey
    destinations := ← getKeys j "destinations"
    maxCuPrice := ← getNat (j.getObjValD "maxCuPrice")
    payouts := ← getList j "payouts" parsePayout
    feePayer := ← match j.getObjValD "feePayer" with
      | .null => pure none
      | v => some <$> getKey v
    burns := ← getList j "burns" fun b => do
      pure { account := ← getKey (b.getObjValD "account"), mint := ← getKey (b.getObjValD "mint"),
             amount := ← getNat (b.getObjValD "amount") }
    atas := ← getList j "atas" fun a => do
      pure { ata := ← getKey (a.getObjValD "ata"), owner := ← getKey (a.getObjValD "owner"), mint := ← getKey (a.getObjValD "mint"),
             size := ← getNat (a.getObjValD "size") }
    commits := ← getList j "commits" fun c => do
      pure { escrow := ← getKey (c.getObjValD "escrow"), payTo := ← getKey (c.getObjValD "payTo"),
             proofHash := ← getHex32 c "proofHash", salt := ← getHex32 c "salt", escrowData := ← getBytes c "escrowData" }
  }

def reasonStr (r : Reason) : String :=
  match r with
  | .malformed => "malformed" | .unsupportedVersion => "unsupported_version"
  | .addressLookups => "address_lookups" | .signatureCount => "signature_count"
  | .header => "header" | .feePayer => "fee_payer" | .duplicateKeys => "duplicate_keys"
  | .badIndex => "bad_index" | .programNotAllowed => "program_not_allowed"
  | .unknownInstruction => "unknown_instruction" | .badAccounts => "bad_accounts"
  | .notAgentAuthority => "not_agent_authority" | .unknownSource => "unknown_source"
  | .destinationNotAllowed => "destination_not_allowed"
  | .forbiddenInstruction => "forbidden_instruction" | .cuPriceTooHigh => "cu_price_too_high"
  | .duplicateComputeBudget => "duplicate_compute_budget"
  | .overSpend => "over_spend" | .payoutMismatch => "payout_mismatch"
  | .commitMismatch => "commit_mismatch" | .burnMismatch => "burn_mismatch" | .ataMismatch => "ata_mismatch"
  | .intentReused => "intent_reused"

def report (p : Policy) (b : Bytes) : Json × UInt32 :=
  let v := check p b
  let (verdict, reason, code) := match v with
    | .accept => ("accept", Json.null, (0 : UInt32))
    | .reject r => ("reject", Json.str (reasonStr r), 1)
  let (progs, sp) := match decodeTx b with
    | .error _ => ([], [])
    | .ok m =>
      let assets : List Asset := ((spends p m).map (fun (e : Asset × Nat) => e.1)).eraseDups
      (m.ixs.map fun ix => Json.str (b58encode (progOf m ix)),
       assets.map fun a => Json.mkObj [
         ("asset", match a with | Asset.sol => "SOL" | Asset.token k => b58encode k),
         ("amount", Json.str (toString (spent p m a)))])
  (Json.mkObj [("verdict", verdict), ("reason", reason),
    ("program_ids", Json.arr progs.toArray), ("spends", Json.arr sp.toArray),
    ("max_fee_lamports", match decodeTx b with
      | .ok m => Json.str (toString (feeOf m)) | .error _ => Json.null)], code)

def decodeJson (b : Bytes) : Json :=
  match decodeTx b with
  | .error r => Json.mkObj [("ok", false), ("reason", reasonStr r)]
  | .ok m => Json.mkObj [("ok", true), ("versioned", m.versioned),
      ("header", Json.arr #[m.header.numSig, m.header.numROSigned, m.header.numROUnsigned]),
      ("keys", Json.arr (m.keys.map (Json.str ∘ b58encode)).toArray),
      ("blockhash", b58encode m.blockhash),
      ("ixs", Json.arr (m.ixs.map fun ix => Json.mkObj [("p", ix.progIdx),
        ("a", Json.arr (ix.accts.map (fun (a : Nat) => (a : Json))).toArray),
        ("d", hex ix.data)]).toArray)]

def loadPolicy (path : String) : IO (Except String Policy) := do
  try
    let s ← IO.FS.readFile path
    pure (Json.parse s >>= parsePolicy)
  catch e => pure (.error (toString e))

partial def eachLine (f : String → IO Unit) : IO Unit := do
  let stdin ← IO.getStdin
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    let t := line.trimAscii.toString
    f t
    loop
  loop

def bad (msg : String) : IO UInt32 := do
  IO.println (Json.mkObj [("verdict", "error"), ("reason", msg)]).compress
  pure 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--decode"] =>
    eachLine fun l => IO.println (match b64decode l with
      | some b => (decodeJson b).compress
      | none => (Json.mkObj [("ok", false), ("reason", "bad_base64")]).compress)
    pure 0
  | ["--sha256"] =>
    eachLine fun l => IO.println (match b64decode l with
      | some b => hex (sha256 b)
      | none => "bad_base64")
    pure 0
  | ["--batch", path] =>
    match ← loadPolicy path with
    | .error e => bad s!"policy: {e}"
    | .ok p =>
      eachLine fun l => IO.println (match b64decode l with
        | some b => (report p b).1.compress
        | none => (Json.mkObj [("verdict", "error"), ("reason", "bad_base64")]).compress)
      pure 0
  | path :: rest =>
    match ← loadPolicy path with
    | .error e => bad s!"policy: {e}"
    | .ok p =>
      let txt ← match rest with
        | [t] => pure t
        | _ => do let s ← (← IO.getStdin).readToEnd; pure s
      match b64decode txt with
      | none => bad "bad_base64"
      | some b =>
        let (j, code) := report p b
        IO.println j.compress
        pure code
  | [] => bad "usage: lean-guard <policy.json> [base64-tx] | --batch <policy.json> | --decode"
