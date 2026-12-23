import BuildCheck
import StageCheck
import Midfall.Proofs.Coverage.Main

/-!
# Cuts: the state of the check between the sections of the main block

## Purpose
A measurement for the coverage proofs (`docs/COVERAGE.md`): for a recorded circuit, the main block
is checked section by section, and the static state at each cut is printed: the names in scope, the
known values, the flags, and the written intervals of the slot set. The proofs' lower bounds at the
cuts were chosen by reading this output.

## Main definitions
* `cutsCase`: the states of one circuit. `cutsMain`: the run.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `BuildCheck`.

## References
`docs/COVERAGE.md` §2.
-/
set_option autoImplicit false

namespace Midfall.Corpus
open Midfall Midfall.Spec Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Reference
open Midfall.Proofs.Coverage (cutS tNames baseNames entryS)

/-- The context the last stage checks the main block in (`assembleParts`). -/
def ctxOf (A : Contracts) : Option Ctx :=
  let t := A.shell.layout.mainMap.table
  if h : t.all (fun q => decide (q.2.base + 32 * q.2.words < 2 ^ 32)) = true then
    some ⟨Layout.ofRegions t (some ⟨.vk, "vk", (A.key.runtime.drop 1).toArray⟩) h A.main.tabs,
      partsFns A.main.parts⟩
  else none

/-- The sections of a main block, by name, in order; the key section is cut from the accumulator's
    early check. -/
def sectionsOf (M : MainPlan) : List (String × List ACode) :=
  [("guard", toACodeL (guardPC M.mode)), ("r and success", toACodeL rAndSuccessPC),
   ("key", toACodeL [vkLoadPC M.key]), ("accumulator", toACodeL M.accPart),
   ("transcript", toACodeL (transcriptPC M.transcript)),
   ("lagrange", toACodeL (lagrangePC M.lagrange M.lagrangeSite)),
   ("quotient", toACodeL [M.quotient.code]),
   ("linearization", toACodeL [linearizationPC M.lin]),
   ("opening", toACodeL [M.opening.openingPC M.openingSite M.fEval.sets.length
     (fEvalBodyPC M.fEval M.openingSite)]),
   ("pairing", toACodeL (finalPairingPC M.pairing M.acc.isSome M.pairingSite)),
   ("return", toACodeL (finalPC M.pairing.lowMptr))]

/-- A state in one line; the written intervals as `[lo,hi)owner`. -/
def showState (S : SState) : String :=
  let h (n : Nat) := hexS n
  let K := S.K.map fun (x, v) => s!"{x}={h v.toNat}"
  let D := S.D.entries.map fun e => s!"[{h e.lo},{h e.hi}){(e.own.map toString).getD "-"}"
  s!"ns {S.ns}\n      K {K}\n      clean {S.clean} flags {S.flags}\n      D {D}"

/-- **The states at the cuts of one circuit**, in the layout `mode`. -/
def cutsCase (c : Case) (mode : LayoutMode) : Except String (List String) := do
  let b ← builtOf keccak256 (atLayout mode c.input)
  let A := b.out
  let some C := ctxOf A | throw "a region ends above 2^32"
  let secs := sectionsOf A.main
  unless YulSemantics.SyntaxEq.stmtsBeq (emitL (secs.flatMap (·.2)))
      (emitL (partsCode A.main.parts)) do
    throw "the sections are not the block"
  let m := A.plan.layout
  let mut S := entryS C.L A.main.mode
  let mut out := [s!"map: low {hexS m.low} vk {hexS m.vkMptr} data {hexS m.challengeMptr} theta {
    hexS m.thetaMptr} sel {hexS m.selectorAccMptr} numer {hexS m.quotientTmp} top {
    hexS m.traceMptr}; tabs {A.main.tabs.map fun t => (t.1, t.2.length)}",
    s!"  start: {showState S}"]
  for (name, code) in secs do
    match checkL C none S 0 code with
    | .error e => throw s!"{name}: statement {e.path}: {e.msg}"
    | .ok R =>
        let some S' := R.nx | out := out ++ [s!"  after {name}: no normal end"]; break
        out := out ++ [s!"  after {name} ({code.length} statements): {showState S'}"]
        S := S'
  return out

/-- **The lower bounds at the cuts** (`docs/COVERAGE.md` §2), one before each section of
    `sectionsOf` and one after the last: the exact start state twice, the state before the key is
    loaded, then `cutS`. -/
def boundsOf (A : Contracts) (C : Ctx) : List SState :=
  let S0 := entryS C.L A.main.mode
  let t := tNames A.main.transcript
  [S0, S0, ⟨baseNames, [("r", BitVec.ofNat 256 frMod)], S0.D, true, []⟩,
   cutS C.L baseNames false true, cutS C.L baseNames false true,
   cutS C.L t false true, cutS C.L t false true, cutS C.L t true true, cutS C.L t true true,
   cutS C.L t false false, cutS C.L t false true, cutS C.L t false true]

/-- `B` is below `S` (`Midfall.Proofs.Coverage.SLe`), decided: the slots are compared on the valid
    words of every region of the table. -/
def sleB (L : Layout) (table : List (RegionName × Region)) (B S : SState) : Bool :=
  B.ns == S.ns && B.K.all (fun p => look S.K p.1 == some p.2) &&
  table.all (fun q => (List.range q.2.words).all fun i => !B.D.has L q.1 i || S.D.has L q.1 i) &&
  (S.clean || (!B.clean && B.flags.all S.flags.contains))

/-- **The section triples, tested on one circuit**: each section is checked from the lower bound
    before it, and the state it ends in is compared with the lower bound after it. The result is
    the failures. -/
def boundsCase (c : Case) (mode : LayoutMode) : Except String (List String) := do
  let b ← builtOf keccak256 (atLayout mode c.input)
  let A := b.out
  let some C := ctxOf A | throw "a region ends above 2^32"
  let secs := sectionsOf A.main
  let bs := boundsOf A C
  let mut out := []
  for ((name, code), i) in secs.zipIdx do
    let (some B, some B') := (bs[i]?, bs[i + 1]?) | throw "no bound"
    match checkL C none B 0 code with
    | .error e => out := out ++ [s!"{name}: from its bound, statement {e.path}: {e.msg}"]
    | .ok R =>
        if R.lv.isSome then out := out ++ [s!"{name}: a leave"]
        match R.nx with
        | none => if name != "return" then out := out ++ [s!"{name}: no normal end"]
        | some S' =>
            unless sleB C.L A.shell.layout.mainMap.table B' S' do
              out := out ++ [s!"{name}: ends below its bound: {showState S'}"]
  return out

/-- The section triples on every circuit under `root` (or those named), in both layouts. The circuits
    of `mustRefuse` are outside version 1: for them a section must fail. -/
def boundsMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut n := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    done := c.name :: done
    let out := (mustRefuse.find? (·.1 = c.name)).isSome
    for mode in [LayoutMode.pin, .raised] do
      n := n + 1
      let ls := match boundsCase c mode with
        | .error e => [e]
        | .ok ls => ls
      IO.println s!"{c.name}, {repr mode}: {if ls.isEmpty then "every section holds from its bound"
        else if out then "a section fails, as it must" else "FAIL"}"
      for l in ls do IO.println s!"  {(l.take 400).toString}"
      if ls.isEmpty == out then bad := bad + 1
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{n} runs, {bad} not as expected"
  return if bad == 0 && n > 0 then 0 else 1

/-- The states at the cuts of the circuits named, in both layouts. This prints what the proofs' bounds
    were read from; it is no test, but it fails when no circuit is named or a state cannot be
    computed. -/
def cutsMain (root : String) (only : List String) : IO UInt32 := do
  if only.isEmpty then IO.eprintln "usage: --cuts <corpus/pin-outputs> <name> …"; return 2
  let mut bad := 0
  for n in only do
    let d : System.FilePath := root / n
    let c ← IO.ofExcept (← Case.read d)
    for mode in [LayoutMode.pin, .raised] do
      IO.println s!"{c.name}, {repr mode}:"
      match cutsCase c mode with
      | .error e => IO.println s!"  FAIL {e}"; bad := bad + 1
      | .ok ls => for l in ls do IO.println l
  return if bad == 0 then 0 else 1


/-- The numbers that `OpeningFits` bounds: rotations, sets, members of the sets, and the largest
    number of polynomials with the same set. -/
def openingSizes (I : GenInput) : String :=
  let Q := Midfall.Spec.openingQueries I
  let S := (Q.map (·.1)).eraseDups.map fun s => ((Q.filter (·.1 = s)).map (·.2)).mergeSort (· ≤ ·)
  let D := S.eraseDups
  s!"opening: rotations {(Q.map (·.2)).eraseDups.length}, sets {D.length}, members " ++
    s!"{(D.map List.length).sum}, polynomials {(D.map fun d => S.count d).foldl max 0}"

/-- **The class `Supported` (as tests, `supportedChecks`), against the generator**, on every circuit
    under `root`: the conditions that fail, whether `Plan.build` and `gen` succeed, and the sizes the
    conditions bound (point sets; public inputs and blinding rows against the Lagrange table;
    the end of memory). A circuit is a failure when the class and `gen` disagree, when it cannot be
    read, or when it is in the folder's list and was not compared. -/
def supportedMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut wrong := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    done := c.name :: done
    let I := c.input
    let fails := (Midfall.Proofs.Coverage.supportedChecks I).filter (!·.2) |>.map (·.1)
    let built := Plan.build keccak256 I
    let made := (Midfall.gen keccak256 I).toOption.isSome
    let sizes := match built with
      | .ok A => s!"sets {A.main.opening.sets.length}, lagrange table {A.main.lagrange.den + 1}" ++
          s!" (ni {I.ni}, rotationLast {A.plan.protocol.rotationLast}, blinding " ++
          s!"{(I.vk.cs.blindingFactors.toOption).getD 0}), memory end " ++
          s!"{A.shell.layout.traceMptr}, evaluations at {A.shell.layout.evalsMptr}, size " ++
          s!"{Midfall.Spec.keySize I.vk}, " ++ openingSizes I
      | .error e => s!"Plan.build: {(repr e).pretty.take 80}"
    let agree := fails.isEmpty == made || (fails.isEmpty && !built.toOption.isSome)
    unless fails.isEmpty == made do wrong := wrong + 1
    let m := if fails.isEmpty then "inside" else s!"outside {fails}"
    let g := if made then "ok" else "refuses"
    IO.println (s!"{c.name}: {m} the class, gen {g}{if agree then "" else " DISAGREE"}; " ++ sizes)
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{done.length} circuits, {wrong} disagreements, {bad} other failures"
  return if wrong == 0 && bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus
