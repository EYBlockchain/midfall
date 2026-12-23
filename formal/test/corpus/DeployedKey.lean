import StageCheck
import Midfall.Spec.Text

/-!
# DeployedKey: may this Rust-generated contract be deployed, as far as its text says?

## Purpose
The contracts that go on chain are printed by the Rust generator (PLAN §3 decision 101); the
theorems of `Midfall.Proofs.Main` are about the text that `Midfall.gen` prints. This program closes
the gap for one pair of contracts. It runs `gen` on their verifying key and asks three questions
about the two files:

1. **The text.** Are they what `gen` prints, byte for byte? Then the theorems speak of them, as far
   as one trusts this compiled run of `gen`.
2. **The reading.** Does the trusted reader find in them the blocks and the payload that the
   theorems speak of (`Text.Printed`)? This follows from the first answer for the texts of `gen`
   (`Statements.PrintedText`). It is asked all the same, of the files themselves, because it does
   not depend on the names of the contracts.
3. **The setup.** Is the setup's G2 point in the key contract one of the approved ones? No theorem
   can answer this. Someone who knows the secret of a setup can make a proof of anything, the Rust
   verifier accepts it, and so does the contract, as proved. (Finding D6.)

The names of the contracts are free. Nightfall renames both after the generation
(`configuration/src/key_materialization.rs`, `render_solidity_verifier`). The names are taken from
the files, and what `gen` prints is renamed in the same way before the comparison.

    lake build midfall-deployed-key
    .lake/build/bin/midfall-deployed-key <directory of the key> <key contract .sol> <verifier .sol>
    .lake/build/bin/midfall-deployed-key --setup <key contract .sol> …     only the third question

This is one of the two parts of `tools/release.py`, which is the command to use before a deployment.
The other part is about the compiled contract (`tools/spillcheck`).

## Main definitions
* `isIdentifier`, `contractName`, `rename`: the name of a contract in its text; what is printed, under other names.
* `saysDeployed`: `Text.Printed`, decided on given texts.
* `Setup`, `setups`: the setups that are known by name, and which of them are approved.
* `compressG2`, `setupLine`: the point of a key contract in the form of setup files; the third
  question.
* `deployedKeyCase`, `main`: the run. Exit code 0 when every answer is yes and the control is
  refused.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The key's files say what the verifying key is. They are written by an exporter that runs Rust's
code: `corpus/pin-outputs/helper`, or `corpus/nightfall-key` for the deployed pair, which also
checks that the key is the right one. Whether it is the key of the intended circuit is not a
question for this program.

## Not covered
* The number of public inputs is a setting of the generator, and neither generator can compare it
  with the circuit (finding F22). With a wrong number the contract rejects every honest proof. The
  report says the number, for the reader to check.
* That the approved points are those of the ceremonies: see `setups`.
* That the bytecode on the chain was compiled from these texts.

## References
PLAN §3 decisions 97, 101, 102, 103; `docs/contract-improvements.md`, D6, E3 and F22.
-/
set_option autoImplicit false

namespace Midfall.Corpus
open Midfall Midfall.Spec Midfall.Assumptions Midfall.Gen Midfall.Ir

/-! ### The text -/

/-- A Solidity identifier: letters, digits, `_` and `$`, and no digit first. Letters are those of
    ASCII, as in Solidity. -/
def isIdentifier (s : String) : Bool :=
  let letter (c : Char) : Bool := c.isAlpha || c = '_' || c = '$'
  match s.toList with
  | [] => false
  | c :: cs => letter c && cs.all fun d => letter d || d.isDigit

/-- **The name of the contract in a text**: the word after `contract` in the first line that starts
    with it, if it is an identifier; otherwise the text has no name that can be compared. Without
    this condition the word may be any text without a space, such as `A{}contract/**/B`, which is
    another contract and the start of a second one. `rename` would then write the same text into what
    the generator prints, and the comparison would find the two equal. -/
def contractName (text : String) : Option String :=
  ((text.splitOn "\n").findSome? fun l =>
    if l.startsWith "contract " then (l.splitOn " ")[1]? else none).filter isIdentifier

#guard contractName "pragma;\ncontract Halo2VerifierFee12345B8 {" = some "Halo2VerifierFee12345B8"
#guard contractName "contract _$9 {" = some "_$9"
#guard contractName "contract A{}contract/**/B {" = none
#guard contractName "contract A{" = none
#guard contractName "contract 9A {" = none
#guard contractName "contract  {" = none

/-- **What the generator printed, under other names**: `v` for the verifier and `k` for the key
    contract. Every `contract Halo2Verifier…` is renamed, in comments too, as Nightfall does. The
    key contract's name goes first; it does not contain the verifier's. -/
def rename (v k text : String) : String :=
  (text.replace "contract Halo2VerifyingKey" s!"contract {k}").replace
    "contract Halo2Verifier" s!"contract {v}"

/-- **`Text.Printed` for the artifacts `A`, on the texts given** and not on those of `A`: the
    trusted reader finds in them the two blocks and the payload that the theorems speak of. -/
def saysDeployed (A : Artifacts) (verifier key : String) : Bool :=
  (match Text.readVerifier verifier with
    | some fr => fr.head = Text.tokensOf A.headGuard && fr.main = Text.tokensOf A.main
    | none => false) &&
  Text.readKey key = some A.payload

/-! ### The setup -/

/-- A setup that is known by name. -/
structure Setup where
  /-- What the report calls it. -/
  name : String
  /-- The point `s·G2` of the secret `s`, compressed: 96 bytes in hexadecimal, as setup files have
      it. -/
  sG2 : String
  /-- Whether a contract with this setup may be deployed. -/
  approved : Bool

/-- **The setups known by name.** Where the points come from:
    * Filecoin: `corpus/conformance/poseidon/params.json`, written by Rust from the file
      `bls_filecoin_2p19`. The deployed Nightfall contract has the same point.
    * Midnight: `corpus/conformance/ivc/params.json`, written from `midnight-srs-2p19` and
      `midnight-srs-2p20`, which agree. The digests of the two files are in there.
    * The test setup: `corpus/pin-outputs/*/params.json`, with its secret.

    The first two were compared with these recorded files, **not** with what the ceremonies
    published. To approve a setup, add its point here, and say how it was checked. -/
def setups : List Setup :=
  [{ name := "the Filecoin ceremony's", approved := true
     sG2 := "b16010f1b3d33aa5f3f608c385400979ed36dc3fab53d3626f519c74d7e1ebef\
             62c9ad35796404ce2fc3ebb42167b5a1050ac27c3527072b81af0fa9a683e226\
             da79275f2985c9e89a0db969b76e0b6be94fee874c48586737ad5588cf1e1041" },
   { name := "Midnight's production setup", approved := true
     sG2 := "a4bbe1a24fcc4f988c6ef268d0c1160eac0a0c4f53d80bd74f3d2e4667be2740\
             8625a83825354e27c70859883102eb4307acb569b3187c0fd1993980aa52a6e9\
             e2080b9697fab96abd5c5f1c3b988256f2d99366f1bbccf13cf0e20702fee18c" },
   { name := "the PUBLIC TEST SETUP, whose secret is in this repository: anyone can forge proofs"
     approved := false
     sG2 := "b627cab699a2a90258f1b9c6fcaeefee12855f67d34f1883bda30e2a1fff8c1d\
             d8b38a97654963eb46b411a732553fb50316dc1cea57704ff4c5a3e6f04378c9\
             856ea2fe15e9df3c6446c8b087a23b728e639203318b634d95e201ad94c4cc27" }]

/-- The generator of G2 of BLS12-381, compressed: the point `G2` of EIP-2537. -/
def g2Generator : String :=
  "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049\
   334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051\
   c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8"

/-- A number below `2^384`, as 96 hexadecimal digits. -/
def hex48 (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (96 - d.length) ++ d

/-- **A point of G2 in the 96-byte form of setup files**: `x`, its second part first, with three
    flags in the first bits: the form is compressed; the point is at infinity; `y` is the larger of
    the two possible values, looking at the second part first. On the curve, `x` and the last flag
    determine the point. -/
def compressG2 (P : (Nat × Nat) × (Nat × Nat)) : String :=
  let ((x0, x1), (y0, y1)) := P
  let q := Midfall.Yul.blsP
  if P = ((0, 0), (0, 0)) then hex48 (6 * 2 ^ 381) ++ hex48 0 else
  let larger := if y1 = 0 then q < 2 * y0 else q < 2 * y1
  hex48 (x1 + 2 ^ 383 + if larger then 2 ^ 381 else 0) ++ hex48 x0

/-- **The third question, for the text of a key contract**: the setup's points in it, and whether
    the setup is approved. The contract has minus the point `s·G2`. A point off the curve is
    refused; then the contract would reject every proof. -/
def setupLine (key : String) : Bool × String :=
  let point (payload : List UInt8) (s : VkSlot) : Option ((Nat × Nat) × (Nat × Nat)) :=
    (Midfall.Yul.g2Of? ⟨((payload.drop (32 * s.word)).take 256).toArray⟩).filter
      (Midfall.Yul.affineOnCurve Midfall.Yul.fp2Ops)
  match Text.readKey key with
  | none => (false, "setup: the trusted reader does not read the key contract")
  | some payload =>
    match point payload .g2, point payload .negSG2 with
    | some g2, some (x, (y0, y1)) =>
      let q := Midfall.Yul.blsP
      let sG2 := compressG2 (x, ((q - y0) % q, (q - y1) % q))
      if compressG2 g2 ≠ g2Generator then
        (false, s!"setup: the first point is not the generator of G2: {compressG2 g2}")
      else match setups.find? (·.sG2 = sG2) with
        | some s => (s.approved, s!"setup: {s.name} (s*G2 = {sG2.take 16}…)")
        | none => (false, s!"setup: UNKNOWN, not in the list of approved ones; s*G2 = {sG2}")
    | _, _ => (false, "setup: a point of the setup is not on the curve")

/-! ### The run -/

/-- **The generator on the input `I`** against the given texts: the lines of the report on the first
    two questions, each with whether it is as it should be. -/
def deployedKeyCase (I : GenInput) (verifier key : String) : List (Bool × String) :=
  match contractName verifier, contractName key with
  | some v, some k =>
    match gen keccak256 I with
    | .error e => [(false, s!"text: the generator refuses the key: {e.reason.take 300}")]
    | .ok A =>
        let text (name made given : String) :=
          let made := rename v k made
          if made = given then
            (true, s!"text: {name}: EQUAL to what the certified generator prints, \
              {given.utf8ByteSize} bytes")
          else (false, s!"text: {name}: DIFFERS from what the certified generator prints, \
            {(lineDiff (made.splitOn "\n") (given.splitOn "\n")).getD "in line ends"}")
        [text s!"verifier {v}" A.verifierSol verifier, text s!"key contract {k}" A.vkSol key,
         let ok := saysDeployed A verifier key
         (ok, s!"reading: the trusted reader {if ok then "finds" else "DOES NOT FIND"} in the two \
           files the blocks and the payload of the theorems")]
  | _, _ => [(false, "text: one of the files has no line `contract NAME {` with an identifier for NAME")]

/-- **The control**: the same key with another digest. Nothing of the above may hold for it, or the
    comparison compares nothing. -/
def otherDigest (I : GenInput) : GenInput :=
  { I with vk := { I.vk with transcriptRepr := I.vk.transcriptRepr + 1 } }

/-- Print the lines of a report; whether all are as they should be. -/
def printLines (lines : List (Bool × String)) : IO Bool := do
  for (ok, l) in lines do IO.println s!"{if ok then "ok" else "FAIL"}: {l}"
  return lines.all (·.1)

end Midfall.Corpus

open Midfall.Corpus in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "--setup" :: keys =>
    let lines ← keys.mapM fun f => return setupLine (← IO.FS.readFile f)
    return if (← printLines lines) && !keys.isEmpty then 0 else 1
  | [dir, keyPath, verifierPath] =>
    let c ← match ← Case.read dir with
      | .error e => IO.println s!"FAIL: key: not read: {e}"; return 1
      | .ok c => pure c
    let key ← IO.FS.readFile keyPath
    let verifier ← IO.FS.readFile verifierPath
    let facts := c.facts.filter (!·.2)
    let head := (facts.isEmpty, s!"key: {c.facts.length} facts of its files\
      {if facts.isEmpty then "" else s!", WRONG: {facts.map (·.1)}"}")
    let good ← printLines (head :: deployedKeyCase c.input verifier key ++ [setupLine key])
    IO.println s!"note: the contract is made for {c.input.ni} public inputs; nothing here compares \
      this number with the circuit"
    let control := deployedKeyCase (otherDigest c.input) verifier key
    let refused := control.length = 3 && control.all (!·.1)
    IO.println s!"{if refused then "ok" else "FAIL"}: control: with another digest in the key, \
      {if refused then "both texts and the reading differ" else s!"{control.map (·.2)}"}"
    return if good && refused then 0 else 1
  | _ =>
    IO.eprintln "usage: midfall-deployed-key <directory of the key> <key .sol> <verifier .sol>\n\
      or:    midfall-deployed-key --setup <key .sol> …"
    return 2
