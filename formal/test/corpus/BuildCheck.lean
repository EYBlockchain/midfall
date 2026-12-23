import QuotientIdentities
import PlanCheck

/-!
# BuildCheck: what the test of the last stage does not see

## Purpose
`StageCheck.lean` is the test of the whole generator: it builds each recorded circuit from its key,
runs the last stage in both layouts, and compares both texts with Rust's. This file tests what it
leaves out.

* **The circuits that `Plan.build` refuses.** Their contracts are printed all the same, and compared
  with the recorded ones. For the one with fixed bases, the last stage must refuse too, for the
  reason that is known.
* **The raised layout**, which Rust does not have. The contracts of each circuit are compared with
  those of `pin`: every address must be higher by one distance, in the text and in the bytes of the
  quotient's program, and nothing else may differ.
* **The program** must be well-formed (`Qvm.wf`) for the configuration of the plan.
* **Controls.** Changes that must be found, for each circuit.

    .lake/build/bin/midfall-corpus --build corpus/pin-outputs [name …]

## Main definitions
* `builtOf`: the contracts of an input, also of one that `Plan.build` refuses. `buildAgrees`: that
  they are those of `Plan.build`.
* `buildRefusals`, `verifierWhole`, `refusedChecks`: the refused circuits.
* `movedBytes`, `raisedWhole`: the comparison of the two layouts.
* `buildControls`: the changes that must be found.
* `buildCase`, `buildMain`: the run.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
* From Rust's record only the two texts are taken, to compare with.
* One refused circuit, `ethereum-signature`, has an instruction that the interpreter's type does not
  have. Its block is printed with a stand-in (`standIn`) and compared without that arm
  (`compareBlock`), and its program is not tested with `Qvm.wf`. Its key contract, which has the
  program, is compared as printed.

## References
`corpus/pin-outputs/MANIFEST.md`. SPEC §2.1, §9.1; PLAN §3 decisions 38, 61, 81; `docs/SKELETON.md`
§7.2, §9.2 (P0).
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance
open Midfall.Gen Midfall.Gen.Quotient Midfall.Ir Midfall.Ir.Qvm Midfall.Reference

/-! ### The contracts of a circuit -/

/-- What was built. -/
structure Built where
  /-- The contracts. -/
  out : Contracts
  /-- The compiled quotient. -/
  quotient : CompiledQuotient
  /-- The interpreter's type holds the program: `out` is what `Plan.build` returns. -/
  real : Bool

/-- The input with another layout. -/
def atLayout (m : LayoutMode) (I : GenInput) : GenInput :=
  { I with render := { I.render with layout := m } }

/-- **The contracts of an input, without the checks of `Plan.of`** and, for a program that the
    interpreter's type cannot hold, with the stand-in. The hash function is an argument for the
    controls. -/
def builtOf (H : Hash) (I : GenInput) : Except String Built := do
  let some p₀ := uncheckedPlan I ⟨0, 0, 0, 0, 0⟩ | throw "a polynomial is opened twice at one point"
  let (p, q) ← (p₀.compiled H).mapError fun e => s!"the quotient is refused: {repr e}"
  let b : QuotientBlock :=
    { helpers := q.helpers, cfg := q.cfg, parts := q.parts, prog := standIn q.program }
  return { out := ← p.contracts H q.code b.section, quotient := q
           real := (baseProg q.program.code).toOption.isSome }

/-- **The circuits that `Plan.build` refuses**: the one that `Plan.of` refuses, and the one whose
    accumulator has fixed bases. -/
def buildRefusals : List (String × PlanError) :=
  expectedRefusals ++ [("public-words--acc-point-and-scalar-fixed-tail", .accumulatorTail)]

/-- **What `Plan.build` itself says**, against `builtOf`: the same texts, or the expected
    refusal. -/
def buildAgrees (name : String) (I : GenInput) (b : Built) : Check :=
  ("Plan.build", match Plan.build keccak256 I, buildRefusals.lookup name with
    | .error (.plan e), some e' => if e = e' then none else some s!"refused with {repr e}"
    | .ok A, none =>
        if b.real && solText A.verifierLines == solText b.out.verifierLines &&
          solText A.keyLines == solText b.out.keyLines then none else some "other texts"
    | .error (.quotient (.expr (.opcode n))), none =>
        if b.real then some s!"opcode {hexS n} is refused" else none
    | .error e, _ => some s!"refused with {repr e}"
    | .ok _, some e => some s!"accepted, but expected the refusal {repr e}")

/-! ### The refused circuits -/

/-- **The verifier against the recorded one**: before the quotient block, the block, after it. -/
def verifierWhole (b : Built) (file : List String) : Whole :=
  let mine := solLines b.out.verifierLines
  let (a0, a1, a2) := cutBlock mine
  let (b0, b1, b2) := cutBlock file
  let w := compareBlock (usedOps b.quotient.program.code) a1 b1
  { w with
    diff := firstDiff "before the quotient block" a0 b0 ++ w.diff ++
      firstDiff "after the quotient block" a2 b2
    exact := solText b.out.verifierLines == "\n".intercalate file }

/-- **Why the accumulator with fixed bases is refused**: what the last stage says of its contract in
    the two layouts. The contract appends a base to the input of the multiplication only if its
    scalar is not 0. So after the first one the address of the next pair, `acc_pair_ptr`, has two
    possible values; the check wants one that it knows. This is a limit of the check, no error of
    the contract. When the check accepts it, this test fails, and the refusal can go. -/
def tailRejection : LayoutMode → List String
  | .pin => ["path := [3, 0, 25, 0]", "not statically those of inv[544] and vk[32]"]
  | .raised => ["path := [4, 0, 25, 0]", "not statically those of inv[420] and vk[32]"]

/-- **The checks of a refused circuit**; none for another one. The names of the constants are tested
    here because the last stage, which tests them, does not run or stops earlier. -/
def refusedChecks (c : Case) (low high : Built) : List Check :=
  let stage (m : LayoutMode) (b : Built) : Check :=
    ("the last stage refuses the fixed bases",
      match assemble (atLayout m c.input) b.out.main b.out.shell b.out.key with
      | .ok _ => some "accepted"
      | .error e => if (tailRejection m).all (has e.reason) then none else some e.reason)
  let file := c.verifier.splitOn "\n"
  let w := verifierWhole low file
  let missing := if low.real then [] else [0x0a]
  match buildRefusals.lookup c.name with
  | none => []
  | some e =>
      [ ("key contract", lineDiff (solLines low.out.keyLines) (c.key.splitOn "\n")),
        ("verifier", if w.diff.isEmpty then none else some ("; ".intercalate (w.diff.take 3))),
        same "arms without a builder" w.missing missing,
        holds "the verifier as printed" (w.exact || !low.real),
        same "wrong names" (badNames low.out.verifierLines ++ badNames high.out.verifierLines) [] ]
      ++ if e = .accumulatorTail then [stage .pin low, stage .raised high] else []

/-! ### The two layouts -/

/-- **Two programs that differ in addresses only**: the same bytes, but where they differ, two bytes
    of each are a number, and the second number is `up` higher. The result is how many numbers
    differ; none if the programs differ in another way. (With `up = 0xf80` both bytes of a moved
    address change, so the first byte that differs is the first byte of the address.) -/
def movedBytes (up : Nat) : List UInt8 → List UInt8 → Option Nat
  | [], [] => some 0
  | [a], [b] => if a = b then some 0 else none
  | a :: a' :: as, b :: b' :: bs =>
      if a = b then movedBytes up (a' :: as) (b' :: bs)
      else if a.toNat * 256 + a'.toNat + up = b.toNat * 256 + b'.toNat then
        (movedBytes up as bs).map (· + 1)
      else none
  | _, _ => none

/-- **The contracts of the raised layout against those of `pin`**: the verifier line by line, with
    three numerals that differ in another way: the pinned hash of the key contract; the hash of the
    certificate, which contains addresses; the end of generated memory (`traceEnds`). The key
    contract word by word, without the certificate's hash, and with the program byte by byte. `up`
    is the distance. -/
def raisedWhole (up : Nat) (low high : Built) : String × List Check :=
  let (a, b) := (low.out, high.out)
  let floor := (a.plan.acc.map (·.scratchPtr)).getD 0
  let hashes := [(codehashOf keccak256 a.key, codehashOf keccak256 b.key),
    (low.quotient.certHash, high.quotient.certHash)]
  let (ends, endsOk) := traceEnds up a.plan b.plan
  let (n, lines) := movedLines up floor (ends :: hashes) (solLines a.verifierLines)
    (solLines b.verifierLines)
  let moved := movedBytes up low.quotient.program.bytes high.quotient.program.bytes
  -- the key contract's words outside the program; one is the hash of the certificate
  let at' := vkHeaderWords + a.key.quotientConsts
  let rest (K : KeyPlan) :=
    ((K.words.toList.take at').eraseIdx (VkSlot.word .certHash),
      K.words.toList.drop (at' + K.quotientProgram),
      [K.quotientConsts, K.quotientProgram, K.fixedComms, K.permutationComms], K.name)
  (s!"{n} lines and {moved.getD 0} operands",
   lines ++ [endsOk, holds "raised: the program" moved.isSome,
     same "raised: the key contract outside the program" (rest b.key) (rest a.key),
     same "raised: the lines of the key contract" (solLines b.keyLines).length
       (solLines a.keyLines).length])

/-! ### Controls -/

/-- **The changes that must be found**, each with whether it is: a quotient compiled for another
    memory map than the final one; another hash function, and one byte of a commitment, each of
    which must change both contracts; another distance between the two layouts;
    and, for the last stage, the records of `pin` for the raised layout, and the regions of `pin`
    where solc uses the memory below the raised ones. -/
def buildControls (I : GenInput) (low high : Built) : List Check :=
  let texts (b : Built) := (solText b.out.verifierLines, solText b.out.keyLines)
  let (v, k) := texts low
  let other (H : Hash) (I : GenInput) : Bool := match builtOf H I with
    | .ok b => (texts b).1 != v && (texts b).2 != k
    | .error _ => false
  let bump (l : List UInt8) := match l with | [] => [] | x :: xs => (x + 1) :: xs
  let changed : GenInput := { I with vk := { I.vk with
    fixedCommitments := I.vk.fixedCommitments.modify 0 fun c => ⟨(bump c.data.toList).toArray⟩ } }
  let unfinished : Bool := match uncheckedPlan I ⟨0, 0, 0, 0, 0⟩ with
    | some p => match p.compile keccak256 with
        | .error (.memoryMap _) => true
        | _ => false
    | none => false
  let out := low.out
  let stage := stageParts out.main out.shell out.key out.verifierLines
  let wrongDistance := ((raisedWhole 0xf60 low high).2.filter (·.2.isSome)).map (·.1)
  -- a circuit without a program has only one memory map; a program can be without addresses
  let empty := low.out.plan.quotient = ⟨0, 0, 0, 0, 0⟩
  let fixed := low.quotient.program.bytes = high.quotient.program.bytes
  List.map (fun c => holds ("found: " ++ c.1) c.2) <|
  [ ("a quotient for the first memory map", empty || unfinished),
    ("another hash function", other (fun b => keccak256 ⟨b.data.push 0⟩) I),
    ("another commitment", I.vk.fixedCommitments.isEmpty || other keccak256 changed),
    ("another distance", wrongDistance.contains "raised: a line that differs otherwise" &&
      (fixed || wrongDistance.contains "raised: the program")),
    ("the records of `pin` in the raised layout",
      (assemble (atLayout .raised I) out.main out.shell out.key).toOption.isNone),
    ("the regions of `pin` in the raised layout", match assembleParts .raised stage with
      | .error e => has e.reason "a region meets"
      | .ok _ => false) ]

/-! ### The run -/

/-- **All comparisons of one circuit**, and a summary. -/
def buildCase (c : Case) : Except String (String × List Check) := do
  let low ← builtOf keccak256 c.input
  let high ← builtOf keccak256 (atLayout .raised c.input)
  let (moved, raised) := raisedWhole (lowBase .raised - lowBase .pin) low high
  let wf (b : Built) : Check :=
    same "what `Qvm.wf` finds wrong" (wfReport b.quotient.cfg b.quotient.program.code).2 []
  let refused := match buildRefusals.lookup c.name with
    | some e => s!"; to be refused with {repr e}, and its contracts compared all the same{
        if low.real then "" else ", without the arm 0x0a"}"
    | none => ""
  return (s!"raised layout {moved}{refused}",
    [buildAgrees c.name c.input low, buildAgrees c.name (atLayout .raised c.input) high] ++
      refusedChecks c low high ++ raised ++ buildControls c.input low high ++
      if low.real then [wf low, wf high] else [])

/-- Every v1 circuit under `root` (or those named). Exit code 0 when every comparison holds. -/
def buildMain (root : String) (only : List String) : IO UInt32 := do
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
    match buildCase c with
    | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
    | .ok (s, l) =>
        let wrong := l.filterMap fun k => k.2.map fun e => s!"  {k.1}: {e}"
        IO.println s!"{c.name}: {if wrong.isEmpty then "as it must be" else "FAIL"}, {l.length} \
          comparisons; {s}"
        for w in wrong do IO.println w
        unless wrong.isEmpty do bad := bad + 1
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{done.length} circuits, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus
