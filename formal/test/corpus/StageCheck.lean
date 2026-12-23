import PlanCheck
import Midfall.Gen.Generator
import Midfall.Proofs.Lowering.Assemble

/-!
# StageCheck: every recorded circuit through the certified generator, in both layouts

## Purpose
For every recorded circuit of the version 1 profile and for both memory layouts: run the certified
generator `Midfall.gen` on the key. In the `pin` layout the two texts that come out are compared
with those of the Rust generator, byte for byte. In the `raised` layout there is no recorded text;
the test is that the generator succeeds, so that the theorems of `Midfall.Proofs.Main` apply, and
that the last stage refuses the contract without its layout guard.

    .lake/build/bin/midfall-corpus --stage corpus/pin-outputs [name …]

## Main definitions
* `mustRefuse`: the two circuits that are refused, and why. `stageCase`, `stageMain`: the run.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
From Rust's record only the two texts are taken, to compare with. Everything is computed from the
key and the configuration.

## Not covered
The raised texts are compared with nothing: Rust has no such layout. That they are the text of the
checked code is the printer's theorem, not this test.

## References
`corpus/pin-outputs/MANIFEST.md`; PLAN §3 decision 61; `Midfall.Gen.Assemble`.
-/
set_option autoImplicit false

namespace Midfall.Corpus
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Gen Midfall.Ir Midfall.Ir.Qvm

/-- **The circuits that must be refused**, in both layouts, with a part of the reason. Any other
    refusal is a failure of the test, and so is the acceptance of one of these.
    * `ethereum-signature` is outside version 1: its counts do not agree (`PlanCheck.lean`).
    * `…-fixed-tail` has an accumulator with fixed bases. A base whose scalar is 0 is skipped, so
      the address of the next one depends on the public inputs, and the check wants addresses known
      at generation (`Midfall.Ir.Blocks.Accumulator`, "Two limits of the check"). The code is
      right, and its text is Rust's; it has no theorem. `Plan.build` refuses it before the check
      would; `BuildCheck.lean` runs the check all the same. -/
def mustRefuse : List (String × String) :=
  [("ethereum-signature", "countsAgree"),
   ("public-words--acc-point-and-scalar-fixed-tail", "accumulatorTail")]

/-- A refusal, for the reason `e`: right if it is the expected one. -/
def refusal (name tag e : String) : Bool × String :=
  match mustRefuse.find? (·.1 = name) with
  | some (_, part) =>
      if (e.splitOn part).length > 1 then (true, s!"{tag}: refused, as it must be: {e.take 160}")
      else (false, s!"{tag}: FAIL, refused for another reason: {e.take 300}")
  | none => (false, s!"{tag}: FAIL, refused: {e.take 300}")

/-- **One circuit in one layout**: whether all is as it should be, and the report. -/
def stageCase (c : Case) (mode : LayoutMode) : Bool × String :=
  let I := { c.input with render := { c.input.render with layout := mode } }
  let tag := s!"{c.name}, {if mode = .pin then "pin" else "raised"}"
  match gen keccak256 I with
  | .error e => refusal c.name tag e.reason
  | .ok A =>
      if (mustRefuse.find? (·.1 = c.name)).isSome then (false, s!"{tag}: FAIL, accepted") else
      let n := s!"{tag}: accepted, {A.payload.length / 32} key words, {(sitesL A.code 0).getD 0} \
        calls"
      if mode ≠ .pin then
        match Plan.build keccak256 I with
        | .error _ => (false, s!"{n}; FAIL, the planner refuses what the generator accepts")
        | .ok ⟨p, K, S, M⟩ =>
          let P := stageParts M S K (shellLines S (partsCst M.parts))
          let n := s!"{n}, scratch from 0x{String.ofList (Nat.toDigits 16 p.layout.low)}"
          match assembleParts .raised { P with main := P.main.tail } with
          | .error e => (true, s!"{n}; without its guard refused: {e.reason.take 100}")
          | .ok _ => (false, s!"{n}; FAIL, accepted without its guard")
      else
      let diff (a b : String) := lineDiff (a.splitOn "\n") (b.splitOn "\n")
      match diff A.verifierSol c.verifier <|> diff A.vkSol c.key with
      | none => (true, s!"{n}; both texts EQUAL to the recorded ones")
      | some d => (false, s!"{n}; FAIL, a text differs, {d}")

/-- Every v1 circuit under `root` (or those named), in both layouts. Exit code 0 when the stage
    accepts all but `mustRefuse`, the `pin` texts are the recorded ones, every folder was read or is
    outside version 1 (`notRead`), and no circuit of the folder's list is missing (`missing`). -/
def stageMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    done := c.name :: done
    for mode in [LayoutMode.pin, .raised] do
      let (ok, s) := stageCase c mode
      IO.println s
      (← IO.getStdout).flush
      unless ok do bad := bad + 1
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{done.length} circuits in two layouts, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus
