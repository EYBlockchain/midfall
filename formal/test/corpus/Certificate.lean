import Midfall.Gen.Plan.Build
import QuotientProgram

/-!
# Certificate: the hash of the quotient's certificate, against Rust's

## Purpose
For every recorded circuit of the version 1 profile: compute the certificate's entries from the key
and compare the hash of each identity's expression with the recorded one, the permutation, lookup
and trash identities included; then compare the hash of the whole certificate, a word of the key
contract. The addresses come from the planner, and the choice of native gates from
`quotientProgram`; nothing is read from Rust's record but the values to compare with.

    .lake/build/bin/midfall-corpus --certificate corpus/pin-outputs [name …]

## Main definitions
* `certificateCase`: the comparison of a circuit. `certificateMain`: the run.

## Main statements
None (a test).

## Proof strategy
Not applicable. As a control, the hash is computed once more with the last entry's gap changed, and
must then differ.

## Assumptions
None.

## References
`corpus/pin-outputs/MANIFEST.md`; `src/lowering/diagnostics.rs:165-440` of
`proofs/solidity-verifier` at the pin `33281c58`.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance
open Midfall.Gen.Quotient Midfall.Ir.Qvm

/-- **One circuit**: what differs, or the number of identities compared. `root` is the recorded hash
    of the certificate. -/
def certificateCase (c : Case) (rec : Recorded) (root : Nat) :
    Except String (Nat × List String) := do
  let some p := uncheckedPlan c.input (sizesOf rec)
    | throw "a polynomial is opened twice at one point"
  let vk := c.input.vk
  let W := p.qWords
  let go {α : Type} (x : Except CError α) : Except String α := x.mapError fun e => s!"{repr e}"
  let (P, gs) ← go (quotientProgram vk.cs vk.csDegree W)
  let forms := gs.map (·.1)
  let es ← go (entries vk.cs vk.csDegree W P forms)
  let hashes := es.map fun e => exprHash e.expr
  let badE := (hashes.zip (rec.entries.map (·.hash))).zipIdx.filter fun h => h.1.1 ≠ h.1.2
  let hash ← go (certificateHash vk.cs vk.csDegree W keccak256 P forms)
  let P' := { P with gaps := P.gaps.dropLast ++ [some 7] }
  let control ← go (certificateHash vk.cs vk.csDegree W keccak256 P' forms)
  let diff :=
    (if es.length = rec.entries.length then [] else
      [s!"{es.length} identities, Rust has {rec.entries.length}"]) ++
    badE.map (fun b => s!"the expression of identity {b.2} differs") ++
    (if hash = root then [] else [s!"certificate: Lean {hexS hash}, Rust {hexS root}"]) ++
    (if control = root then ["the control has the same hash"] else [])
  return (es.length, diff)

/-- **The run**: every circuit under `root`, or those named. Exit code 0 when nothing differs. A
    program that the compiler refuses is reported with the reason; it counts as not compared, which is
    a failure for a circuit of the folder's list (`missing`). -/
def certificateMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut n := 0
  let mut refused := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    let rec ← IO.ofExcept (← Recorded.read d.path)
    let cert ← IO.ofExcept (jParse (← IO.FS.readFile (d.path / "quotient_certificate.json")))
    let some hash := (jString cert "certificate_hash").toOption.bind hexNat
      | throw (IO.userError "no certificate hash")
    match certificateCase c rec hash with
    | .error e => IO.println s!"{c.name}: refused, {e}"; refused := refused + 1
    | .ok (k, []) =>
        IO.println s!"{c.name}: EQUAL, {k} identities"
        n := n + 1
        done := c.name :: done
    | .ok (_, l) =>
        done := c.name :: done
        IO.println s!"{c.name}: FAIL"
        for e in l.take 8 do IO.println s!"  {e}"
        bad := bad + 1
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{n} certificates equal, {refused} programs refused, {bad} failures"
  return if bad == 0 && n > 0 then 0 else 1

end Midfall.Corpus
