import QuotientProgram
import NativeBody
import Midfall.Gen.Print
import Midfall.Gen.ToCst
import Midfall.Proofs.Coverage.Blocks.Quotient.NativeCheck

/-!
# InterpreterText: the printed interpreter against the recorded contracts, and the check on it

## Purpose
For every recorded circuit of the v1 profile whose interpreter stands in the verifier: compile the
program (`QuotientProgram.lean`), print the interpreter's block from it, and compare every line with
the recorded contract. Then the check is run on the block, and, as a control, on the block with one
byte of the program changed in the payload.

    .lake/build/bin/midfall-corpus --interpreter corpus/pin-outputs [name …]

What is compared: the first registers, the machine's registers, the loop with one arm for each
opcode of the program, the guards. What is generated for the circuit (the bodies of the native
arms, the code between the two groups of registers) is not the interpreter's and is skipped; the
test demands that no arm of the interpreter stands in what it skips.

## Main definitions
* `interpreterParts`: the printed lines, cut where generated code stands.
* `findParts`: where the parts stand in the recorded contract, in order.
* `readBodies`: the native bodies of a recorded contract, annotated.
* `interpreterCase`: the report on one circuit.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Not covered
A program with an instruction the interpreter does not have on purpose (`leftOut`: `fold_main`,
`ethereum-signature` only) is counted apart. Any other missing instruction is a failure.

## Assumptions
The configuration is `cfgOf`'s, with the header and the tail of the payload zero: the text and the
check depend on their lengths only. The key check, which opens the block, is not compared here: in
the contract it stands far above (`test/nightfall/ShellCorpus.lean` compares it).

## References
`test/text/KeyAndDispatch.lean` (the same for the deployed contract); template
`QuotientNumeratorBlock.yul` 80–107, 148–187, 341–1192.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Gen Midfall.Gen.Quotient
open Midfall.Ir Midfall.Ir.Qvm Midfall.QvmTest Midfall.Proofs.Coverage.Qvm

/-! ### The text -/

/-- **The printed lines of the interpreter**, cut where generated code stands: after the first
    registers, and at the body of each native arm. -/
def interpreterParts (cfg : QCfg) (prog : List QInstr) : List (List String) :=
  let len := (encodeProg prog).length
  let mark := [PCode.letE "GENERATED" (pd 0)]
  let code := qRegsPC cfg len ++ mark ++ qVmRegsPC cfg len ++
    [.pre Comments.Quotient.loop (qLoopPC cfg prog fun _ => mark)] ++ qEpiloguePC
  (linesL 16 (toCstL code)).foldr (init := [[]]) fun l acc =>
    if (l.splitOn "GENERATED").length > 1 then [] :: acc
    else match acc with
      | [] => [[l]]
      | a :: as => (l :: a) :: as

/-- The number of lines at the start of `a` that agree with `b`. -/
def agree : List String → List String → Nat
  | x :: a, y :: b => if x = y then agree a b + 1 else 0
  | _, _ => 0

/-- **Where the parts stand in `text`**, in order, from line number `n` on: for each part its first
    line, and the lines skipped before it. An error gives the place that agrees longest and the
    two lines that differ there. -/
def findParts (n : Nat) (text : List String) : List (List String) →
    Except String (List (Nat × List String))
  | [] => .ok []
  | p :: ps => do
      let rec go (k : Nat) (skipped t : List String) (best : Nat × Nat × String) :
          Except String (Nat × List String × List String) :=
        let a := agree p t
        if a = p.length then .ok (k, skipped.reverse, t.drop a) else
        let best := if a > best.1 then (a, k + a, (t.drop a).headD "") else best
        match t with
        | [] => .error s!"not found; best at line {best.2.1}:\n    printed  \
            {(p.drop best.1).headD ""}\n    recorded {best.2.2}"
        | l :: t => go (k + 1) (l :: skipped) t best
      let (k, skipped, rest) ← go n [] text (0, 0, "")
      return (k, skipped) :: (← findParts (k + p.length) rest ps)

/-- Whether a line opens a case of the interpreter's switch (`case 0x…` or `default` at its
    indentation; the inner switch of `native_identity` stands further in). -/
def isArm (l : String) : Bool :=
  l.startsWith (String.ofList (List.replicate 20 ' ') ++ "case 0x") ||
    l.startsWith (String.ofList (List.replicate 20 ' ') ++ "default")

/-! ### The check -/

/-- The start state: every slot is meaningful but those the key load writes and those below. -/
def startOf (cfg : QCfg) (len : Nat) : SState :=
  ⟨["vk", "r"], [], (DSet.all.kill 0x80 cfg.base).kill cfg.base (cfg.dataAddr len), true, []⟩

/-- **The native bodies the program calls**, read from the contract and annotated in the bound the
    interpreter's theorem gives them (`NB`). -/
def readBodies (src : String) (cfg : QCfg) (prog : List QInstr) :
    Except String (List (NK × List PCode)) := do
  let ts := tokens src
  let consts := constants ts
  let kinds := (prog.filterMap fun | .native n => some n | _ => none).eraseDups
  kinds.mapM fun n => do
    let b ← match n with
      | .perm => (·.drop 3) <$> armOf consts ts "0x19"
      | .lookup => (·.drop 3) <$> armOf consts ts "0x1f"
      | .ident k => match (← armOf consts ts "0x1b").getLast? with
        | some (.switch _ cs _) => match cs.find? fun c => c.1 == .number k with
          | some c => pure c.2
          | none => .error s!"no case {k}"
        | _ => .error "case 0x1b does not end in a switch"
    let T := NB (qLayout cfg prog) cfg prog (startOf cfg (encodeProg prog).length) n 0
    let (c, _) ← annL (qLayout cfg prog) ⟨T.ns, T.K.filter (·.1 ≠ "q_pc")⟩ b
    unless YulSemantics.SyntaxEq.stmtsBeq (emitL (toACodeL c)) b do
      throw s!"{repr n}: the annotated code is not the text's"
    return (n, c)

/-! ### One circuit -/

/-- The opcodes the interpreter leaves out on purpose: `fold_main` (PLAN §3 decision 65). -/
def leftOut : List Nat := [0x0a]

/-- **Print, compare, check.** The lines to print, and whether everything holds; `none` when the
    program needs an instruction of `leftOut`. -/
def interpreterCase (c : Case) (rec : Recorded) : List String × Option Bool :=
  let fail (s : String) : List String × Option Bool := ([s!"FAIL: {s}"], some false)
  let cs := c.input.vk.cs
  let names := constantsOf c.verifier
  let gates := (cs.gates.toList.map (·.polys.size)).sum
  let native := (rec.entries.zipIdx.filter fun e =>
    e.1.exec.startsWith "NativeIdentity").map (·.2)
  match layoutOf c rec >>= fun L =>
      (compile cs c.input.vk.csDegree L (formsOf gates native)).mapError fun e => s!"{repr e}" with
  | .error e => fail e
  | .ok P =>
  match toQL P.code with
  | none =>
      let ops := ((P.code.filter (·.toQ.isNone)).map (·.op)).eraseDups
      if ops.all leftOut.contains then ([s!"not covered: opcodes {ops}"], none)
      else fail s!"not in the interpreter: opcodes {ops}"
  | some prog =>
  let len := (encodeProg prog).length
  let cfg := cfgOf names P len
  let parts := interpreterParts cfg prog
  let wf := Qvm.wf cfg prog
  let (text, sameText) := match findParts 1 (c.verifier.splitOn "\n") parts with
    | .error e => (s!"text DIFFERENT: {e}", false)
    | .ok at' =>
        let stray := (at'.drop 2).flatMap fun x => x.2.filter isArm
        (s!"text EQUAL ({(parts.map (·.length)).sum} lines in {parts.length} parts, \
          {(qOps prog).length} arms)" ++ (if stray.isEmpty then "" else s!", but skipped {stray}"),
          stray.isEmpty)
  let S0 := startOf cfg len
  let (note, bodies, natOk) := match readBodies c.verifier cfg prog with
    | .ok b =>
        let ok := natAccB (qLayout cfg prog) cfg prog S0 [] fun n => (b.lookup n).getD []
        (s!"{b.length} native bodies read, natAccB {ok}", b, ok)
    | .error e => (s!"native bodies NOT READ ({(e.take 90).toString})", [], false)
  let nb (n : NK) := (bodies.lookup n).getD []
  let L := qLayout cfg prog
  let run (L : Layout) : Except String Bool := match checkL ⟨L, []⟩ none S0 0 (qBlock cfg prog 0 nb)
    with
    | .ok R => .ok R.nx.isSome
    | .error e => .error ((repr e).pretty.take 160).toString
  let (chk, accepted) := match run L with
    | .ok true => ("accepted", true)
    | .ok false => ("accepted, but no normal end", false)
    | .error e => (s!"REJECTED: {e}", false)
  -- The control: the last byte of the program, or none for an empty program.
  let k := cfg.progAddr - cfg.base + len - 1
  let ro := qRom cfg prog
  let bad := { L with rom := some ⟨.vk, "vk", ro.arr.setIfInBounds k (ro.arr.getD k 0 + 1)⟩ }
  let control := len = 0 || (run bad matches .error _)
  let changed := if len = 0 then "no program byte to change" else
    if control then "a changed byte is rejected" else "a changed byte is ACCEPTED"
  ([text, s!"wf {wf}; check {chk}; {note}; {changed}"],
    some (wf && sameText && accepted && natOk && control))

/-- The one recorded circuit that needs an instruction of `leftOut`. The generator refuses its key for
    another reason (`mustRefuse`). -/
def notCovered : String := "ethereum-signature"

/-- Every v1 circuit under `root` (or those named) whose verifier contains the interpreter. Exit
    code 0 when every text is equal and every check accepts. A circuit that needs an instruction of
    `leftOut` counts as not compared; of the folder's list only `notCovered` may be one. -/
def interpreterMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut good := 0
  let mut done : List String := []
  let mut bad := 0
  let mut out := 0
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "vk.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    let rec ← match ← Recorded.read d.path with
      | .error e => IO.println s!"{c.name}: FAIL, not read: {e}"; bad := bad + 1; continue
      | .ok rec => pure rec
    let (ls, ok) := interpreterCase c rec
    IO.println s!"{c.name}:"
    for l in ls do IO.println s!"  {l}"
    match ok with
    | some true => good := good + 1; done := c.name :: done
    | some false => bad := bad + 1; done := c.name :: done
    | none => out := out + 1
  bad := bad + (← missing root only done fun l => l.ownV1 && l.name != notCovered)
  IO.println s!"{good} circuits hold, {bad} do not, {out} not covered"
  return if bad == 0 && good > 0 then 0 else 1

end Midfall.Corpus
