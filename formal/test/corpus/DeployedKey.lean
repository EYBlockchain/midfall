import StageCheck
import Midfall.Spec.Text

/-!
# DeployedKey: the generator on the key of the deployed Nightfall contracts

## Purpose
The other tests of the deployed pair print it from records written by hand. This one runs the
certified generator `Midfall.gen` on Nightfall's own verifying key, and compares its two texts with
the deployed files, byte for byte. When they are equal, the theorems of `Midfall.Proofs.Main` speak
of the deployed texts, as far as one trusts this compiled run of `gen`.

Nightfall renames the two contracts after the generation (`configuration/src/key_materialization.rs`,
`render_solidity_verifier`). The test does the same renaming first. The names mean nothing to the
theorems: `Text.Printed` says what a text means with a reader that takes any name
(`Text.expectHeader`), and the test runs that reader on the deployed texts themselves.

    lake build midfall-deployed-key
    .lake/build/bin/midfall-deployed-key <directory of the key> <key contract .sol> <verifier .sol>

The directory is written by the program in `corpus/nightfall-key`, which also checks that the key is
the right one. The Rust texts it has beside the key are not read.

## Main definitions
* `rename`: Nightfall's renaming. `saysDeployed`: `Text.Printed`, decided on given texts.
* `deployedKeyCase`, `main`: the run. Exit code 0 when all holds and the control is refused.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The key's files are what the program in `corpus/nightfall-key` wrote. The deployed files are read in place and not
stored here.

## References
PLAN §3 decision 97 and §7, Phase 10; `docs/contract-improvements.md`, E3.
-/
set_option autoImplicit false

namespace Midfall.Corpus
open Midfall Midfall.Spec Midfall.Assumptions Midfall.Gen Midfall.Ir

/-- **Nightfall's renaming** of the two contracts, for the suffix `s`, in Rust's order: the longer
    name first, so that the second replacement leaves it alone. -/
def rename (s text : String) : String :=
  (text.replace "contract Halo2VerifyingKey" s!"contract Halo2VerifyingKey{s}").replace
    "contract Halo2Verifier" s!"contract Halo2Verifier{s}"

/-- **`Text.Printed` for the artifacts `A`, on the texts given** and not on those of `A`: the
    trusted reader finds in them the two blocks and the payload that the theorems speak of. -/
def saysDeployed (A : Artifacts) (verifier key : String) : Bool :=
  (match Text.readVerifier verifier with
    | some fr => fr.head = Text.tokensOf A.headGuard && fr.main = Text.tokensOf A.main
    | none => false) &&
  Text.readKey key = some A.payload

/-- **The generator on the input `I`** against the deployed texts: the report's lines, each with
    whether it is as it should be. -/
def deployedKeyCase (I : GenInput) (verifier key : String) : List (Bool × String) :=
  match gen keccak256 I with
  | .error e => [(false, s!"the generator refuses the key: {e.reason.take 300}")]
  | .ok A =>
      let suffix := "Fee12345B8"
      let diff (a b : String) := lineDiff (a.splitOn "\n") (b.splitOn "\n")
      let text (name made deployed : String) :=
        if rename suffix made = deployed then
          (true, s!"{name}: EQUAL to the deployed file, {deployed.utf8ByteSize} bytes")
        else (false, s!"{name}: DIFFERS, {diff (rename suffix made) deployed}")
      [text "verifier" A.verifierSol verifier, text "key contract" A.vkSol key,
       let ok := saysDeployed A verifier key
       (ok, s!"the trusted reader, on the deployed texts: {if ok then "finds" else "DOES NOT FIND"} \
         the blocks and the payload of the theorems")]

/-- **The control**: the key with its first two fixed commitments exchanged. -/
def exchanged (I : GenInput) : GenInput :=
  { I with vk := { I.vk with
      fixedCommitments := match I.vk.fixedCommitments.toList with
        | a :: b :: rest => (b :: a :: rest).toArray
        | cs => cs.toArray } }

end Midfall.Corpus

open Midfall.Corpus in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  let [dir, keyPath, verifierPath] := args
    | IO.eprintln "usage: midfall-deployed-key <directory of the key> <key .sol> <verifier .sol>"
      return 2
  let c ← match ← Case.read dir with
    | .error e => IO.println s!"FAIL, the key is not read: {e}"; return 1
    | .ok c => pure c
  let key ← IO.FS.readFile keyPath
  let verifier ← IO.FS.readFile verifierPath
  let facts := (c.facts.all (·.2), s!"{c.facts.length} facts of the key's file")
  let lines := facts :: deployedKeyCase c.input verifier key
  for (ok, l) in lines do IO.println s!"{if ok then "ok" else "FAIL"}: {l}"
  let control := deployedKeyCase (exchanged c.input) verifier key
  let refused := control.length = 3 && control.all (!·.1)
  IO.println s!"{if refused then "ok" else "FAIL"}: control, two commitments exchanged: \
    {if refused then "both texts and the reading differ" else s!"{control.map (·.2)}"}"
  return if lines.all (·.1) && refused then 0 else 1
