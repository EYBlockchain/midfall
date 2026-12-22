import ShellPieces
import AccumulatorPieces
import LagrangePieces
import QuotientPieces
import StepsPieces
import PcsPieces
import FEvalPieces
import AssemblyPieces

/-!
# NightfallMain: the whole deployed verifier, printed from Lean, compared and checked

## Purpose
Runs every part of the test on the two deployed contracts, given as arguments: each printed piece
is compared with its lines, byte for byte, and each segment is run through the check. A third
argument, a part's name, runs that part alone.

## Main definitions
* `parts`: the parts of the contract and their files.
* `main`: the run. Exit code 0 when every comparison is equal and every check says what it must,
  1 otherwise, 2 for a wrong call.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`.

## References
PLAN §3 decisions 53 and 62; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall

/-- The parts of the contract: name, comparisons, check runs. -/
def parts : List (String × (Deployed → Except String (List Piece)) ×
    (Deployed → Except String (List CheckRun))) :=
  [("shell", shellPieces, shellChecks),
   ("accumulator", accumulatorPieces, accumulatorChecks),
   ("lagrange", lagrangePieces, lagrangeChecks),
   ("quotient", quotientPieces, quotientChecks),
   ("steps", stepsPieces, stepsChecks),
   ("pcs", pcsPieces, pcsChecks),
   ("feval", fEvalPieces, fEvalChecks),
   ("assembly", assemblyPieces, assemblyChecks)]

/-- Run one part; `true` when nothing differs and every check says what it must. -/
def runPart (d : Deployed) (name : String) (ps : Except String (List Piece))
    (cs : Except String (List CheckRun)) : IO Bool := do
  match ps, cs with
  | .error e, _ | _, .error e => IO.println s!"{name}: FAILED: {e}"; return false
  | .ok ps, .ok cs =>
      let mut good := true
      for p in ps do
        let (ok, s) := p.run d
        IO.println s!"{name}: {s}"
        good := good && ok
      for c in cs do
        let t0 ← IO.monoMsNow
        let (ok, s) ← IO.lazyPure fun _ => c.run d
        IO.println s!"{name}: check of {s} ({(← IO.monoMsNow) - t0} ms){if ok then "" else " FAIL"}"
        good := good && ok
      return good

end Midfall.Nightfall

open Midfall.Nightfall in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  let (key, src, only) ← match args with
    | [k, s] => pure (k, s, none)
    | [k, s, p] => pure (k, s, some p)
    | _ =>
        IO.eprintln "usage: midfall-nightfall <key contract .sol> <verifier .sol> [part]"
        return 2
  let d ← match Deployed.of (← IO.FS.readFile key) (← IO.FS.readFile src) with
    | .ok d => pure d
    | .error e => IO.eprintln e; return 1
  let run := parts.filter fun p => only.all (· == p.1)
  if run.isEmpty then
    IO.eprintln s!"no part of that name; the parts are {parts.map (·.1)}"
    return 2
  let mut good := true
  for (name, ps, cs) in run do
    good := (← runPart d name (ps d) (cs d)) && good
  IO.println (if good then "OK" else "FAIL")
  return if good then 0 else 1
