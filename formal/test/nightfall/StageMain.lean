import AssemblyPieces
import Midfall.Ir.Lint
import Midfall.Proofs.Lowering.Assemble

/-!
# StageMain: the deployed Nightfall contract through the generator's last stage

## Purpose
`Midfall.Gen.assemble` makes a contract from the planner's three records and runs every check the
lowering theorems rely on. This test gives it the records of the deployed contract, which the other
parts of `test/nightfall` read from the deployed files, and compares the two texts that come out
with those files. When the stage accepts, the facts `GenFacts` hold of the deployed contract
(`Midfall.Proofs.Lowering.genFacts_of_assemble`), as far as one trusts this compiled run: the check
is evaluated, not proved in the kernel. Then changed records show that each test of the stage can
fail.

    lake build midfall-stage
    .lake/build/bin/midfall-stage <Halo2VerifyingKeyFee12345B8.sol> <Halo2VerifierFee12345B8.sol>

With `lint` as third argument it also lists the memory reads of the main block that no statement
before wrote (`Midfall.Ir.lint`), for a person to look at. In the deployed contract they are the
key's words, which the key's load writes and the lint does not count, and the power `y^0`, whose
read is under a test that its number is not 0 (deployed verifier, lines 2468–2473).

## Main definitions
* `Records`, `deployedRecords`: the three records.
* `controls`: changed records, each with the reason for which the stage must refuse them.
* `acceptedAlthoughWrong`: what the stage does not see.
* `stageRun`, `main`: the run. Exit code 0 when the contract is accepted with the right texts and
  every control is refused for its reason.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness` and `AssemblyPieces`.

## Not covered
The layout `raised`: the deployed contract has the other one. The recorded circuits are put through
the stage in both layouts by `midfall-corpus --stage` (`test/corpus/StageCheck.lean`).

## References
SPEC §9; PLAN §3 decision 53; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen Midfall.Spec

/-- What the stage takes, and the layout mode of the input. -/
structure Records where
  /-- The main block's record. -/
  main : MainPlan
  /-- The shell's record. -/
  shell : ShellPlan
  /-- The key contract's record. -/
  key : KeyPlan
  /-- The input's layout mode. -/
  mode : LayoutMode := .pin
  /-- A change made between the two halves of the stage, for the controls. -/
  change : Parts → Parts := id

/-- The records of the deployed contract. -/
def deployedRecords (d : Deployed) : Except String Records := do
  return { main := ← nightfallMain d, shell := shellPlan d, key := ← shellKey d }

/-- **The stage.** `assemble` reads nothing of its input but the layout mode, so any input with that
    mode does; there is none at hand here, and the two halves of the stage are run instead. -/
def Records.stage (R : Records) : Except GenError Artifacts := do
  let lines := shellLines R.shell (partsCst R.main.parts)
  recordsAgree R.mode R.main R.shell R.key lines
  assembleParts R.mode (R.change (stageParts R.main R.shell R.key lines))

/-- **Changed records**, with the start of the reason for the refusal. -/
def controls (R : Records) : List (String × String × Records) :=
  let M := R.main
  let S := R.shell
  let L := S.layout
  [("a contract name with a space", "a value of the verifier's record",
      { R with shell := { S with name := "Halo2 Verifier" } }),
   ("trace logs", "trace logs", { R with shell := { S with trace := true } }),
   ("a key word too many", "key payload of", { R with key := { R.key with
      words := R.key.words.push 0 } }),
   ("no word for the interpreter's state", "two regions of memory",
      { R with shell := { S with layout := { L with quotientStateWords := 0 } } }),
   ("an opening without point sets", "the opening's point sets",
      { R with main := { M with opening := { M.opening with sets := [] } } }),
   ("public inputs one word further", "the calldata positions",
      { R with main := { M with key := { M.key with instanceC := M.key.instanceC + 32 } } }),
   ("a proof one word longer, in the shell only", "the two blocks have",
      { R with shell := { S with layout := { L with numEvals := L.numEvals + 1 } } }),
   ("another pinned hash in the code", "a text would not read back as its code",
      { R with main := { M with key := { M.key with codehash := M.key.codehash + 1 } } }),
   ("the input's layout raised", "the records are for another", { R with mode := .raised }),
   ("the main block's layout raised", "the records are for another",
      { R with main := { M with mode := .raised } }),
   ("the layout raised, with the addresses of the other", "", { R with
      mode := .raised, main := { M with mode := .raised }
      shell := { S with layout := { L with mode := .raised } } }),
   ("the pairing's section twice", "the precompile calls", { R with change := fun p =>
      { p with main := p.main ++ [.code (finalPairingPC M.pairing true M.pairingSite)] } }),
   ("no q_pow5", "the main block: ", { R with main := { M with
      quotient := { M.quotient with helpers := [] } } }),
   ("a changed word of the program", "the main block: ", { R with key := { R.key with
      words := R.key.words.modify (R.key.quotientConsts + 32 + 3) (· ^^^ 1) } }),
   ("the fixed tables not declared", "the main block: ", { R with change := fun p =>
      { p with tabs := [] } }),
   ("a power of y fewer in the memory map only", "the main block: ", { R with shell := { S with
      layout := { L with quotientStateWords := L.quotientStateWords - 1 } } })]

/-- **Wrong contracts that the stage accepts.** The stage makes sure that the contract runs as its
    annotated code says, not that this is the right computation, which is the statement `Algebra`.
    Here `f` is evaluated without its last point set; the point sets are in another order; and the
    last statement, `return` of `true`, is missing, so that solc's code after the block returns
    `false` for every proof, as the annotated code says too. -/
def acceptedAlthoughWrong (R : Records) : List (String × Records) :=
  let M := R.main
  [("f without its last point set",
      { R with main := { M with fEval := { M.fEval with sets := M.fEval.sets.dropLast } } }),
   ("the point sets in another order",
      { R with main := { M with opening := { M.opening with sets := M.opening.sets.reverse } } }),
   ("the main block without its return", { R with change := fun p =>
      { p with main := p.main.dropLast } })]

/-- The run on the two files. -/
def stageRun (d : Deployed) : Except String (Bool × List String) := do
  let R ← deployedRecords d
  let A ← match R.stage with
    | .ok A => pure A
    | .error e => throw s!"the deployed contract is refused: {(e.reason.take 400).toString}"
  let text := A.verifierSol.trimAsciiEnd.toString == d.src.trimAsciiEnd.toString &&
    A.vkSol.trimAsciiEnd.toString == d.key.trimAsciiEnd.toString
  let cs := (controls R).map fun (t, why, R') => match R'.stage with
    | .ok _ => (false, s!"control, {t}: ACCEPTED")
    | .error e =>
        let ok := why.isPrefixOf e.reason
        (ok, s!"control, {t}: {if ok then "refused" else "WRONG REASON"}: \
          {(e.reason.take 150).toString}")
  let ws := (acceptedAlthoughWrong R).map fun (t, R') => match R'.stage with
    | .ok B => (B.verifierSol != A.verifierSol || B.code.length != A.code.length,
        s!"wrong but accepted, as expected, {t}: another contract")
    | .error e => (false, s!"wrong, {t}: refused: {(e.reason.take 150).toString}")
  return (text && cs.all (·.1) && ws.all (·.1),
    s!"the deployed contract: accepted, {A.code.length} statements, {A.ctx.F.length} helpers, \
      {(sitesL A.code 0).getD 0} precompile calls; the two texts are \
      {if text then "EQUAL to the files" else "DIFFERENT from the files"}" :: (cs ++ ws).map (·.2))

end Midfall.Nightfall

open Midfall.Nightfall Midfall.Ir in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  let k :: s :: rest := args
    | IO.eprintln "usage: midfall-stage <key contract .sol> <verifier .sol>"; return 2
  match Deployed.of (← IO.FS.readFile k) (← IO.FS.readFile s) with
  | .error e => IO.eprintln e; return 1
  | .ok d =>
    if rest = ["lint"] then
      if let .ok R := deployedRecords d then
        let l := lint (Midfall.Gen.partsCode R.main.parts)
        IO.println s!"{l.length} reads: {(l.map fun r => (r.region, r.index)).eraseDups}"
    match stageRun d with
    | .error e => IO.eprintln e; return 1
    | .ok (good, lines) =>
        for l in lines do IO.println l
        IO.println (if good then "OK" else "FAIL")
        return if good then 0 else 1
