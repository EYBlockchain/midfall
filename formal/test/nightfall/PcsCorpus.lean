import PcsPieces

/-!
# PcsCorpus: the multi-open section of the other verifiers

## Purpose
Prints, compares and checks the multi-open section of other outputs of the pinned Rust generator
(`corpus/pin-outputs`), with the reader and the builder that `PcsPieces.lean` uses for the deployed
contract. It shows which branches of the builder other circuits take: other point sets, one limb,
powers that are not truncated, a section where no set is printed with a loop.

    lake build midfall-pcs-corpus
    .lake/build/bin/midfall-pcs-corpus corpus/pin-outputs/*/Halo2Verifier.sol

Each argument is a verifier. An output with trace or gas-checkpoint lines in the section is
reported and not compared: the builder excludes those options.

## Main definitions
* `mapOf`: the memory map of a verifier, from its constants.
* `features`: what a schedule makes the builder do.
* `runFile`, `main`: one verifier; the run. Exit code 0 when every comparison is equal, every check
  accepts and every test of `PcsPieces` holds.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `PcsPieces`. The key's payload is not read: its words are only copied here, and the region `vk`
is an ordinary region of the layout.

## References
`corpus/pin-outputs/MANIFEST.md`; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen Midfall.QvmTest

/-- The memory map of a verifier. The interpreter's regions do not matter to the section; they are
    given no size. -/
def mapOf (src : String) (S : OpeningSchedule) : Except String MainMap := do
  let top ← constOf (constants (tokens src)) "TRACE_U256_MPTR"
  return { low := S.lowMptr, frame := S.vkMptr - 0x100, vk := S.vkMptr, dataBase := S.challengeMptr,
           sel := S.selMptr, nsel := S.selectorComs.length, numer := S.scratch, spow := S.scratch,
           npow := 0, stack := S.scratch, top }

/-- What a schedule makes the builder do, for the report. -/
def features (S : OpeningSchedule) : String :=
  let sets := S.sets.map fun P => s!"{P.coms.length}x{P.rots.length}{if P.rolled then "L" else "S"}"
  let ids := (S.entries.filter fun e => decide (e.2.2 = .identity)).length
  s!"rotations {S.distinctRots}; sets (commitments x rotations, L loop, S straight) {sets}; \
    {S.numQuotients} limbs, {S.selectorComs.length} selectors, {ids} identity, {S.msmTerms} terms, \
    {if S.truncated then "truncated" else "full powers"}"

/-- One verifier: whether all is well, and the report. -/
def runFile (src : String) : Except String (Bool × List String) := do
  let ls := (src.splitOn "\n").toArray
  let a ← pcsStart ls
  let sec := (ls.extract a ls.size).toList.takeWhile (· ≠ "            }")
  let has := fun (w : String) => sec.any fun l => 1 < (l.splitOn w).length
  if has "gas_checkpoint(" || has "log1(" || has "trace_point(" then
    return (true, ["not compared: diagnostic option"])
  let S ← scheduleOf src ls
  unless S.wf do .error "the schedule is not well-formed"
  let names ← namesOk src (sectionOf S)
  let once ← coversOnce src S
  let m ← mapOf src S
  let some L := (if h : _ then some (Layout.ofRegions m.table none h S.tabs) else none :
      Option Layout)
    | .error "the layout is too large"
  let d : Deployed := { src, key := "", srcLines := ls, keyLines := #[], pay := #[] }
  let skip := ((← subBlocks ls).getD (S.sets.length + 2) []).length
  let bad := ((sectionPieces S (a + 1) skip).map (Piece.run d)).filter fun r => !r.1
  let checks := (sectionChecks S m L).filterMap fun c =>
    match checkL ⟨L, c.fns⟩ none c.start 0 (toACodeL c.code) with
    | .ok _ => none
    | .error e => some s!"{c.tag}: REJECTED: {(repr e).pretty.take 300}"
  return (bad.isEmpty && checks.isEmpty, features S :: s!"{once}; {names} constants" ::
    (if bad.isEmpty then s!"text EQUAL ({sec.length + 1 - skip} lines)" else "text DIFFERS") ::
    (if checks.isEmpty then "every check accepted" else "check FAILED") :: bad.map (·.2) ++ checks)

end Midfall.Nightfall

open Midfall.Nightfall in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: midfall-pcs-corpus <verifier .sol> …"
    return 2
  let mut good := true
  for f in args do
    let (ok, rep) := match runFile (← IO.FS.readFile f) with
      | .ok r => r
      | .error e => (false, [s!"FAILED: {e}"])
    IO.println s!"{f}{if ok then "" else " FAIL"}"
    for r in rep do IO.println s!"    {r}"
    good := good && ok
  IO.println (if good then "OK" else "FAIL")
  return if good then 0 else 1
