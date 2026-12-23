import Corpus
import QuotientProgram
import QuotientValues
import PlanCheck
import StageCheck
import InterpreterText
import Certificate
import QuotientIdentities
import BuildCheck
import Cuts
import DirectProgram

/-!
# CorpusMain: the recorded circuits, run through the Lean generator

## Purpose
Reads every circuit of `corpus/pin-outputs` as a `GenInput` and checks the recorded facts. When the
generator is there, it also compares the printed contracts byte for byte.

    lake build midfall-corpus
    .lake/build/bin/midfall-corpus corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --plan corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --stage corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --quotient corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --quotient-values corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --interpreter corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --certificate corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --identities corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --build corpus/pin-outputs [name …]
    .lake/build/bin/midfall-corpus --direct corpus/direct-outputs corpus/pin-outputs [name …]

With `--plan`, the plan of everything outside the quotient block is computed, both contracts are
printed from it and compared with the recorded ones (`PlanCheck.lean`). With `--stage`, the whole
contract is planned and given to the generator's last stage, in both layouts (`StageCheck.lean`).
With `--quotient`, the quotient compiler alone is run and compared with Rust's program
(`QuotientProgram.lean`); with `--quotient-values`, its code is run and compared with the value of
the gates (`QuotientValues.lean`); with `--interpreter`, the interpreter is printed for each
program, compared with the recorded text and checked (`InterpreterText.lean`); with `--certificate`,
the hash of the quotient's certificate is computed and compared (`Certificate.lean`). With
`--identities`, the quotient block is computed and compared part by part
(`QuotientIdentities.lean`). With `--build`, the test of the last stage is completed: the circuits
that are refused, and the raised layout against `pin` (`BuildCheck.lean`). With `--direct`, the
program of the direct quotient is computed and compared part by part (`DirectProgram.lean`).

## Main definitions
* `main`: the run. Exit code 0 when every circuit was read and every fact holds. `skipped` means that
  the circuit was made with an option outside version 1, and nothing else: a file that cannot be read
  is a failure, in every mode. So is a circuit of the folder's list `circuits.txt` that the mode did
  not compare, and a folder in which it compared none (`notRead`, `missing` in `Corpus.lean`).

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Corpus`.

## References
PLAN §3 decision 61.
-/

open Midfall.Corpus in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  if let "--bounds" :: root :: only := args then return ← boundsMain root only
  if let "--supported" :: root :: only := args then return ← supportedMain root only
  if let "--cuts" :: root :: only := args then return ← cutsMain root only
  if let "--plan" :: root :: only := args then return ← planMain root only
  if let "--stage" :: root :: only := args then return ← stageMain root only
  if let "--quotient" :: root :: only := args then return ← quotientMain root only
  if let "--quotient-values" :: root :: only := args then return ← valuesMain root only
  if let "--interpreter" :: root :: only := args then return ← interpreterMain root only
  if let "--certificate" :: root :: only := args then return ← certificateMain root only
  if let "--identities" :: root :: only := args then return ← identitiesMain root only
  if let "--build" :: root :: only := args then return ← buildMain root only
  if let "--direct" :: root :: keys :: only := args then return ← directMain root keys only
  let root :: only := args
    | IO.eprintln "usage: midfall-corpus [--plan | --stage | --quotient | --quotient-values | \
        --interpreter | --certificate | --identities | --build] \
        <corpus/pin-outputs> [name …]"; return 2
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "vk.json").pathExists do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
        done := c.name :: done
        let wrong := c.facts.filter (!·.2)
        IO.println s!"{c.name}: read, {c.facts.length} recorded facts{
          if wrong.isEmpty then " hold" else s!": FAIL {wrong.map (·.1)}"}"
        unless wrong.isEmpty do bad := bad + 1
  bad := bad + (← missing root only done (·.ownV1))
  IO.println s!"{done.length} circuits read, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1
