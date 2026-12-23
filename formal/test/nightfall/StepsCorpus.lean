import StepsParse

/-!
# StepsCorpus: the generated identities of other circuits, as lists of steps

## Purpose
`StepsPieces` covers the deployed contract, whose identities use only some of the forms the Rust
emitter prints. This program does the same on any verifier (or external quotient evaluator) that
the generator wrote: it reads the memory map and the identities from the text, prints them again
from the builders, compares, and checks them. Run it on the outputs in `corpus/pin-outputs`:

    lake build midfall-steps-corpus
    .lake/build/bin/midfall-steps-corpus <verifier .sol> … [--reject <verifier .sol> …]

The files after `--reject` must have equal text and at least one identity that the check refuses:
two of the outputs in `corpus/pin-outputs/defects` use a name that the seven-limb fusion removed.

## Main definitions
* `Outcome`, `sameText`, `accepted`: a result, a comparison, a check run.
* `rareLines`, `wrongLines`, `rareForms`: the forms no output has, and lines that are no form.
* `runFile`: everything about one file.
* `main`: the program.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
As `StepsPieces`. The interpreter's hypothesis on native bodies (`NatAcc`) is decided on the
deployed program only; here a native body is checked from the interpreter's registers and must end
with the same names in scope.

## References
`corpus/pin-outputs/MANIFEST.md`; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.StepsTest
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.QvmTest

/-- A result: what was compared or checked, whether it is as it must be, whether the check refused
    something. -/
structure Outcome where
  /-- The report's line. -/
  msg : String
  /-- The text is equal, or the check accepts. -/
  ok : Bool
  /-- It is a check run. -/
  isCheck : Bool := false

/-- **Compare** a printed text with the lines from `first` on. The last line may be followed by more
    text on the same line (the banner after a helper), so a prefix is enough there. -/
def sameText (src : Array String) (tag : String) (first : Nat) (text : String) : Outcome :=
  let mine := text.splitOn "\n"
  let n := mine.length
  let file := fun i => src.getD (first - 1 + i) ""
  let ok := fun i => let l := mine.getD i ""
    if i + 1 = n then (file i).startsWith l else file i = l
  match (List.range n).find? fun i => !ok i with
  | none => ⟨s!"{tag}, lines {first}-{first + n - 1}: EQUAL", true, false⟩
  | some i => ⟨s!"{tag}: DIFFER at line {first + i}: printed {repr (mine.getD i "")}, file \
      {repr (file i)}", false, false⟩

/-- **Check** code from a state: accepted, and the same names in scope at the end. -/
def accepted (L : Layout) (tag : String) (fns : Fns) (start : SState) (code : List PCode) :
    Outcome :=
  match checkL ⟨L, fns⟩ none start 0 (toACodeL code) with
  | .error e => ⟨s!"check of {tag}: REJECTED: {(repr e).pretty.take 300}", false, true⟩
  | .ok R => match R.nx with
      | some S => ⟨s!"check of {tag}: accepted", S.ns = start.ns, true⟩
      | none => ⟨s!"check of {tag}: never ends", false, true⟩

/-- The helpers a list of steps calls, without repetition. -/
def helpersOf (ss : List QStep) : List PFn :=
  (ss.filterMap QStep.helper).foldl (fun fs f => if fs.any (·.name = f.name) then fs else fs ++ [f])
    []

/-- Lines of the forms that no output in `corpus/pin-outputs` has, written by hand from the format
    strings of the emitter (`yul_emit.rs:991`, `759`; `quotient.rs:1233`). -/
def rareLines : List String :=
  ["let var5 := mulmod(mulmod(a_1, f_3_next_1, r), var2, r)",
   "let var7 := 0",
   "let var8 := 0x0",
   "let c_0 := mload(0x2b80)",
   "let a_2_prev_1 := mload(0x0b80)",
   "let var9 := q_limb7(var0, mulmod(a_1, a_2, r), var3, var4, mulmod(var5, f_1, r), a_2, i_0)",
   "let var12 := q_limb7_wide(var9, var3, var4, a_4, a_5, a_2_next_1, mulmod(a_1, a_2_prev_1, r))"]

/-- Lines that are close to a form and are not one: the reader must refuse them. -/
def wrongLines : List String :=
  ["let var5 := mulmod(a_1, mulmod(a_1, a_2, r), r)", "let var05 := 0x1", "let a_01 := mload(0x80)",
   "let var1 := addmod(a_1, a_2, q)", "let var1 := addmod(a_1, a_2)",
   "let var1 := q_limb7(a_0, a_1)",
   "let var1 := q_limb7(mulmod(a_1, a_2, r), a_1, a_1, a_1, a_1, a_1, a_1)",
   "let var1 := addmod(mulmod(0, q_other_tau, r), var0, r)", "var1 := 0x1", "let var1 := mload(X)"]

/-- **The forms without an output**: each line of `rareLines` is read and printed back, and each of
    `wrongLines` is refused. -/
def rareForms : List Outcome :=
  (rareLines.map fun l =>
    let mine := (parseStep [] [] (tokens l)).map fun s => flatText 0 [s.toPCode 0]
    ⟨s!"form without an output, `{l}`: {if mine = some l then "EQUAL" else s!"printed {mine}"}",
      mine = some l, false⟩) ++
  wrongLines.map fun l =>
    let ok := (parseStep [] ["q_trash_tau"] (tokens l)).isNone
    ⟨s!"not a form, `{l}`: {if ok then "refused" else "ACCEPTED"}", ok, false⟩

/-- **Everything about one file.** -/
def runFile (text : String) : Except String (List Outcome) := do
  let src := (text.splitOn "\n").toArray
  let cs := constants (tokens text)
  let m ← mapOf cs src
  let some L := stepLayout m | .error "a region ends above 2^32"
  let inl ← findInline cs m src
  let nat := (← findNative cs m src).getD []
  let trash ← findTrash cs m src
  let indent := fun n => ((src.getD (n - 1) "").takeWhile (· = ' ')).toString.length
  let ids := (inl.map (·.val)).getD []
  let steps := (ids ++ nat.map (·.val)).flatMap (·.steps) ++
    ((trash.map (·.val)).getD []).flatMap (·.steps)
  let fs := helpersOf steps
  let fns := fs.map PFn.sig
  let mut out : List Outcome := []
  for f in fs do
    let some n := src.findIdx? fun l => l.trimAscii.toString.startsWith s!"function {f.name}("
      | .error s!"no helper {f.name}"
    out := out ++ [sameText src s!"helper {f.name}" (n + 1 - f.pre.length) (printL 12 f.toCst)]
  if let some f := inl then
    out := out ++ [sameText src s!"{ids.length} inline identities" f.first
      (flatText (indent (f.first + 1)) (inlinePC m ids))]
  for (f, k) in nat.zipIdx do
    out := out ++ [sameText src s!"native identity {k}" f.first
      (flatText (indent f.first) (identPC m f.val))]
  if let some f := trash then
    let some tau := cs.lookup "TRASH_CHALLENGE_MPTR" | .error "no constant TRASH_CHALLENGE_MPTR"
    out := out ++ [sameText src s!"trash block, {f.val.length} arguments" f.first
      (flatText (indent f.first) [trashPC m .horner tau f.val])]
    out := out ++ [accepted L "the trash block" fns (stepStart m L registerNames)
      [trashPC m .horner tau f.val]]
  for (i, k) in ids.zipIdx do
    out := out ++ [accepted L s!"inline identity {k}" fns (stepStart m L prologueNames)
      (identPC m i)]
  for (f, k) in nat.zipIdx do
    out := out ++ [accepted L s!"native identity {k}" fns
      (stepStart m L ("q_native_idx" :: "q_op" :: registerNames)) (identPC m f.val)]
  let forms := (steps.map fun s => match s with
    | .const _ _ .dec => "const-dec" | .const .. => "const"
    | .load _ _ (.name _) => "load-named" | .load .. => "load" | .add .. => "add"
    | .mul _ (.prod ..) _ => "mul-scaled" | .mul .. => "mul" | .neg .. => "neg"
    | .pow5 .. => "pow5" | .limb7 true .. => "limb7-wide" | .limb7 .. => "limb7"
    | .fold .. => "fold").eraseDups
  let mains := (ids ++ nat.map (·.val)).filter (·.target = .main)
  return ⟨s!"{steps.length} steps, {ids.length} inline, {nat.length} native, \
    {((trash.map (·.val)).getD []).length} trash, {mains.length} main folds; forms {forms}", true,
    false⟩ :: out

end Midfall.StepsTest

open Midfall.StepsTest in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.head? == some "--reject" then
    IO.eprintln "usage: midfall-steps-corpus <verifier .sol> … [--reject <verifier .sol> …]"
    return 2
  for o in rareForms do IO.println o.msg
  let mut good := rareForms.all (·.ok)
  let mut reject := false
  for a in args do
    if a = "--reject" then
      reject := true
      continue
    let name := "/".intercalate ((a.splitOn "/").reverse.take 2).reverse
    match runFile (← IO.FS.readFile a) with
    | .error e => IO.println s!"{name}: FAILED: {e}"; good := false
    | .ok os =>
        for o in os do IO.println s!"{name}: {o.msg}"
        let ok := if reject then os.all (fun o => o.ok || o.isCheck) && os.any (!·.ok)
          else os.all (·.ok)
        IO.println s!"{name}: {if ok then "OK" else "FAIL"}\
          {if reject then " (a control: the check must refuse it)" else ""}"
        good := good && ok
  IO.println (if good then "OK" else "FAIL")
  return if good then 0 else 1
