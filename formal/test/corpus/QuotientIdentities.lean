import QuotientProgram
import Midfall.Gen.Plan.Build

/-!
# QuotientIdentities: the whole quotient block, from the key

## Purpose
For every recorded circuit of the v1 profile: compute the inputs of the quotient block from the key
and the memory map (`quotientParts`), print the block, and compare with the contract the pinned Rust
generator recorded. The parts are compared one by one, then the whole block, byte for byte.

    .lake/build/bin/midfall-corpus --identities corpus/pin-outputs [name …]

It also tests the claim that the memory map needs one round (`docs/SKELETON.md` §7.2, P0): the
choice of the native gates, the table of constants and the length of the program are computed again
with all evaluations and challenges moved by one distance, and must not change.

## Main definitions
* `standIn`: a program of the right length for the instructions that have no type yet.
* `cutBlock`, `recordedBlock`, `partsOfBlock`: the recorded block, cut into parts.
* `armsOf`, `compareBlock`: the comparison of the whole block.
* `shapeOf`, `shifts`: the test of P0.
* `identitiesCase`: one circuit, with the controls that must fail.
* `limbGate`, `limbCase`: the chains of seven limbs, against the four contracts under `defects/`.
* `identitiesMain`.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
* Every address is the planner's (`Midfall.Gen.Plan`); nothing is read from the recorded contract.
  The plan is made without the checks of `Plan.of` (`uncheckedPlan`), so that the circuit that they
  refuse is compared too.
* **Arms.** One circuit's program has an instruction that the interpreter's type does not have. Its
  block is printed with a stand-in (`standIn`), and the comparison leaves out the arms that the
  program does not use and those that the builder does not have; the latter are named in the
  verdict. The other blocks are compared as printed (`Whole.exact`).

## References
`corpus/pin-outputs/MANIFEST.md`; `src/lowering/protocol/mod.rs` of `proofs/solidity-verifier` at
the pin `33281c58`, 436-492 (order of the evaluations). SPEC §7.4; PLAN §3 decision 61.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance
open Midfall.Ir Midfall.Gen Midfall.Gen.Quotient Midfall.Ir.Qvm
open YulSemantics.EVM (U256)

/-! ### The program as the interpreter's type holds it -/

/-- **A stand-in for a program that the interpreter's type cannot hold**: the instructions it can
    hold, and one-byte ones up to the same length. The text of the block depends on the length and
    on the list of opcodes only. -/
def standIn (P : Gen.Quotient.Program r) : List QInstr :=
  match baseProg P.code with
  | .ok prog => prog
  | .error _ =>
      let known := P.code.filterMap CInstr.toQ
      known ++ List.replicate (P.bytes.length - (encodeProg known).length) .add

/-! ### The recorded block -/

/-- The lines from the first one that satisfies `a` to the last one before `b` holds, `a`'s line
    included. -/
def between (ls : List String) (a b : String → Bool) : List String :=
  match ls.dropWhile (!a ·) with
  | [] => []
  | l :: rest => l :: rest.takeWhile (!b ·)

/-- From the first line equal to `a` to the last one equal to `b`. -/
def outer (ls : List String) (a b : String) : List String :=
  ((ls.dropWhile (· ≠ a)).reverse.dropWhile (· ≠ b)).reverse

/-- `s` stands in `l`. -/
def has (l s : String) : Bool := (l.splitOn s).length > 1

/-- **A verifier's lines, cut at the quotient block**: before it, the block, after it. The block
    goes from the blank line before the helpers' comment to its closing brace. -/
def cutBlock (ls : List String) : List String × List String × List String :=
  let n := (ls.takeWhile (!has · "// Optional quotient helper functions.")).length - 1
  let from' := ls.drop n
  let m := (from'.takeWhile (· ≠ sp 16 ++ "pop(y)")).length + 2
  (ls.take n, from'.take m, from'.drop m)

/-- The lines of the recorded block. -/
def recordedBlock (sol : String) : List String := (cutBlock (sol.splitOn "\n")).2.1

/-- An arm of the interpreter: its opcode and its lines, with the comment before it. -/
abbrev Arm := Nat × List String

/-- **A block cut at the switch**: the lines before the arms, the arms, the rest. -/
def armsOf (ls : List String) : List String × List Arm × List String :=
  let pre := ls.takeWhile (· ≠ sp 20 ++ "switch q_op")
  let rec go (cur : List String) (arms : List Arm) (key : Option Nat) :
      List String → List Arm × List String
    | [] => (arms.reverse, cur.reverse)
    | l :: ls =>
        let key' := if l.startsWith (sp 20 ++ "case ") then
          hexNat ((l.drop 25).toString.splitOn " ").head! else key
        match key' with
        | some k => if l = sp 20 ++ "}" then go [] ((k, (l :: cur).reverse) :: arms) none ls
            else go (l :: cur) arms key' ls
        | none => if l.startsWith (sp 20 ++ "default") then (arms.reverse, cur.reverse ++ l :: ls)
            else go (l :: cur) arms none ls
  let (arms, post) := go [] [] none (ls.drop (pre.length + 1))
  (pre, arms, post)

/-- The first difference of two texts, in words. -/
def firstDiff (tag : String) (a b : List String) : List String :=
  if a = b then [] else
  let i := ((List.zipWith (· == ·) a b).takeWhile id).length
  [s!"{tag}: line {i + 1} differs ({a.length} lines, recorded {b.length})",
   s!"  Lean {a.getD i "(end)"}", s!"  Rust {b.getD i "(end)"}"]

/-- **The recorded parts**: the helpers, the inline identities, the permutation and lookup bodies,
    the native identities, the trash block. -/
structure Parts where
  /-- From the comment to the rule. -/
  helpers : List String
  /-- After the comment, to the blank line. -/
  inline : List String
  /-- The body of arm 0x19. -/
  perm : List String
  /-- The body of arm 0x1f. -/
  lookup : List String
  /-- The cases of arm 0x1b. -/
  idents : List (List String)
  /-- The block after the interpreter. -/
  trash : List String

/-- The cases of the switch on the native identity. -/
def casesOf : (n k : Nat) → List String → List (List String)
  | 0, _, _ => []
  | n + 1, k, ls => match ls.dropWhile (· ≠ sp 24 ++ s!"case {k} \{") with
    | [] => []
    | _ :: ls => ls.takeWhile (· ≠ sp 24 ++ "}") :: casesOf n (k + 1) ls

/-- Cut the recorded block. -/
def partsOfBlock (ls : List String) : Parts :=
  let arms := (armsOf ls).2.1
  let arm (k : Nat) := (arms.lookup k).getD []
  { helpers := ls.takeWhile (!has · "// ====") ++ (ls.dropWhile (!has · "// ====")).take 1
    inline := (between ls (has · "// VM/native identities, so they") (· = "")).drop 1
    perm := outer (arm 0x19) (sp 24 ++ "{") (sp 24 ++ "}")
    lookup := outer (arm 0x1f) (sp 24 ++ "{") (sp 24 ++ "}")
    idents := casesOf 100 0 (arm 0x1b)
    trash :=
      let rest := ls.dropWhile (!has · "let q_trash_tau :=")
      if rest.isEmpty then [] else
        (sp 16 ++ "{") :: rest.takeWhile fun l => l ≠ "" && !has l "//" }

/-- Generated lines at one indentation, line by line. -/
def flatLines (ind : Nat) (c : List PCode) : List String :=
  (linesL 0 (toCstL c)).map fun l => sp ind ++ unindent l

/-! ### The whole block -/

/-- The result of the comparison of the whole block. -/
structure Whole where
  /-- What differs. -/
  diff : List String
  /-- The arms the builder does not have. -/
  missing : List Nat
  /-- The printed text is the recorded text, without any change. -/
  exact : Bool

/-- **Compare the whole block.** `used` are the opcodes of the program. The arms the program does
    not use are dropped from the printed text. The comment about limbs stands before the first limb
    arm: if that one is missing in the builder, the comment is taken from there. -/
def compareBlock (used : List Nat) (lean rust : List String) : Whole :=
  let (a0, a1, a2) := armsOf lean
  let (b0, b1, b2) := armsOf rust
  let a1 := a1.filter fun x => used.contains x.1
  let missing := (b1.filter fun x => !a1.any (·.1 = x.1)).map (·.1)
  let limb (l : List String) := l.takeWhile (!has · "// VM 0x")
  let arm (x : Arm) : List String :=
    let rec' := (b1.lookup x.1).getD []
    let moved := (missing.filterMap fun k => b1.lookup k).any fun l =>
      !(limb l).isEmpty && limb l = limb x.2 && limb rec' = []
    firstDiff s!"arm {hexS x.1}" (if moved then x.2.drop (limb x.2).length else x.2) rec'
  let order := a1.map (·.1) == (b1.map (·.1)).filter (!missing.contains ·)
  { diff := firstDiff "before the arms" a0 b0 ++ a1.flatMap arm ++
      firstDiff "after the arms" a2 b2 ++ (if order then [] else ["order of the arms"])
    missing, exact := lean = rust }

/-! ### Moving the memory -/

/-- The words with every evaluation, challenge and named word at another address. -/
def _root_.Midfall.Gen.Quotient.QWords.map (W : QWords) (f : Nat → Nat) : QWords where
  fixed := fun c x => (W.fixed c x).map f
  advice := fun c x => (W.advice c x).map f
  committed := fun c x => (W.committed c x).map f
  challenge := fun j => (W.challenge j).map f
  token := fun t => f (W.token t)
  numCommitted := W.numCommitted
  sigmas := W.sigmas.map f
  zs := W.zs.map fun z => (f z.1, f z.2.1, z.2.2.map f)
  lookups := W.lookups.map fun l => (f l.1, l.2.1.map f, f l.2.2.1, f l.2.2.2)
  trash := W.trash.map f

/-- What must not depend on the addresses: the forms, the constants, the sizes, the opcodes. -/
def shapeOf (cs : ConstraintSystem (Fr r)) (deg : Nat) (W : QWords) :
    Except CError (List Form × List Nat × QuotientSizes × List Nat) := do
  let (P, gs) ← quotientProgram cs deg W
  let s ← quotientSizes cs deg W
  .ok (gs.map (·.1), P.consts.map (·.toNat), s, P.code.map CInstr.op)

/-- **What differs between two layouts**, in words; none when one of them is refused. -/
def shapeDiff (cs : ConstraintSystem (Fr r)) (deg : Nat) (W W' : QWords) : Option (List String) :=
  match shapeOf cs deg W, shapeOf cs deg W' with
  | .ok a, .ok b => some <|
      (if a.1 == b.1 then [] else ["choice"]) ++ (if a.2.1 == b.2.1 then [] else ["constants"]) ++
      (if a.2.2.1 = b.2.2.1 then [] else
        [s!"sizes (program {a.2.2.1.len} and {b.2.2.1.len} bytes)"]) ++
      (if a.2.2.2 == b.2.2.2 then [] else ["instructions"])
  | _, _ => none

/-- **The test of P0.** The addresses of the gates' words are `lo … hi`. First list: moves by one
    distance, as far down and up as the range allows, and two in between; nothing may change. Second
    list, with names: moves that keep the range (where they do not, the compiler refuses, and that
    is not counted) but not the distances (the order reversed, the words 64 bytes apart); some
    circuit must change under each. -/
def shifts (lo hi : Nat) : List (Nat → Nat) × List (String × (Nat → Nat)) :=
  ([(· - (lo - 0x100)), (· + (0xffff - hi)), (· + 32), (· - 32)],
   [("reversed", (lo + hi - ·)), ("64 bytes apart", fun q => lo + 2 * (q - lo))])

/-! ### One circuit -/

/-- The result for one circuit. -/
structure IdVerdict where
  /-- The choice is the certificate's. -/
  choice : Bool
  /-- Every part is the recorded one. -/
  parts : Bool
  /-- The whole block is, outside the missing arms. -/
  block : Bool
  /-- The missing arms. -/
  missing : List Nat
  /-- The printed block is the recorded text as it stands. -/
  exact : Bool
  /-- Moving the memory by one distance changes nothing. -/
  moved : Bool
  /-- The controls of this circuit that did not fail. -/
  passed : List String
  /-- The changes under which this circuit's program or choice is another one: each must occur in
      some circuit. -/
  changes : List String

/-- **Compute, print, compare, report.** -/
def identitiesCase (c : Case) (rec : Recorded) : List String × IdVerdict :=
  let cs := c.input.vk.cs
  let deg := c.input.vk.csDegree
  let fail (s : String) : List String × IdVerdict :=
    ([s!"FAIL: {s}"], ⟨false, false, false, [], false, false, [], []⟩)
  match uncheckedPlan c.input ⟨0, 0, 0, 0, 0⟩ with
  | none => fail "a polynomial is opened twice at one point"
  | some p₀ =>
  match p₀.withSizes with
  | .error e => fail s!"the compiler refuses: {repr e}"
  | .ok p =>
  let W := p.qWords
  let A := p.quotientMap
  let K := p.keyRest 0
  let compileAt (W : QWords) (A : QuotientMap) (K : KeyWords) :
      Except CError (QuotientParts r) := do
    quotientParts cs deg W A K (← quotientProgram cs deg W)
  match quotientProgram cs deg W, compileAt W A K with
  | .error e, _ | _, .error e => fail s!"no parts: {repr e}"
  | .ok (_, gs), .ok ⟨P, cfg, q, hs⟩ =>
  -- the choice
  let gates := gs.length
  let isNat (e : Entry) : Bool := e.exec.startsWith "NativeIdentity"
  let want := (rec.entries.take gates).map isNat
  let choice := gs.map (·.1 == .native) == want
  -- the parts
  let R := recordedBlock c.verifier
  let O := partsOfBlock R
  let helpers := linesL 12 (quotientHelpersC hs)
  let one (tag : String) (a b : List String) := firstDiff tag a b
  let nat := (List.range P.natives).map fun k => flatLines 28 (q.native (.ident k))
  let dParts := one "helpers" helpers O.helpers ++
    one "inline identities" (flatLines 16 q.inline) O.inline ++
    one "permutation body" (flatLines 24 (q.native .perm)) O.perm ++
    one "lookup body" (flatLines 24 (q.native .lookup)) O.lookup ++
    (if nat.length = O.idents.length then [] else
      [s!"native identities: {nat.length}, recorded {O.idents.length}"]) ++
    (nat.zip O.idents).zipIdx.flatMap (fun x => one s!"native identity {x.2}" x.1.1 x.1.2) ++
    one "trash block" (flatLines 16 q.trash) O.trash
  -- the block
  let text := helpers ++ linesL 12 (toCstL [quotientBlockPC cfg (standIn P) q])
  let w := compareBlock (usedOps P.code) text R
  -- moving the memory
  let used := match gateExprs cs W with
    | .ok es => es.flatMap NExpr.addrs
    | .error _ => []
  let lo := used.foldl min 0xffff
  let hi := used.foldl max 0
  let (same, other) := shifts lo hi
  let moved := same.all fun f => shapeDiff cs deg W (W.map f) == some []
  -- controls: each must give an error of the right kind, or another text
  let refused (e : CError → Bool) (x : Except CError (QuotientParts r)) : Bool := match x with
    | .error x => e x
    | .ok _ => false
  let isMap (e : CError) : Bool := match e with | .memoryMap _ => true | _ => false
  let isRange (e : CError) : Bool := match e with | .addressRange _ => true | _ => false
  let swap (q : Nat) : Nat := if q = lo then hi else if q = hi then lo else q
  let textWith (W : QWords) (A : QuotientMap) : List String := match compileAt W A K with
    | .ok q => flatLines 0 (QParts.lines q.parts P.natives)
    | .error _ => []
  let base := textWith W A
  let controls : List (String × Bool) := [
    ("stack one word higher",
      refused isMap (compileAt W { A with stack := A.stack + 32 } K)),
    ("evaluations one word higher",
      refused isMap (compileAt W { A with dataBase := A.dataBase + 32 } K)),
    ("one commitment missing", K.tail.isEmpty ||
      refused isMap (compileAt W A { K with tail := K.tail.extract 128 K.tail.size })),
    ("memory above 0x10000", used.isEmpty ||
      refused isRange (compileAt (W.map (· + (0x10000 - hi))) A K)),
    ("memory below 0x100", used.isEmpty ||
      refused isRange (compileAt (W.map (· - (lo - 0xe0))) A K)),
    ("two evaluations exchanged", used.isEmpty || textWith (W.map swap) A ≠ base),
    ("one permutation evaluation less", W.sigmas.isEmpty ||
      refused (· = .words "permutation evaluation")
        (compileAt { W with sigmas := W.sigmas.dropLast } A K)),
    ("one lookup less", W.lookups.isEmpty ||
      refused (· = .words "lookup")
        (compileAt { W with lookups := W.lookups.dropLast } A K))]
  let passed := (controls.filter (!·.2)).map (·.1)
  let unlimited : Bool := match gateIds cs W.toQLayout, gateExprs cs W with
    | .ok g, .ok es => match allCandidates g es with
        | .ok l => (pickBest (min l.length nativeGates) (32 * 5000) l).gates ≠
            (gs.zipIdx.filter (·.1.1 == .native)).map (·.2)
        | .error _ => false
    | _, _ => false
  let differ := other.filterMap fun f => match shapeDiff cs deg W (W.map f.2) with
    | some (d :: ds) => some (f.1, d :: ds)
    | _ => none
  let changes := differ.map (·.1) ++ (if unlimited then ["no byte budget"] else [])
  let count := P.natives + (gs.countP (·.1 == .inline))
  ([s!"choice {if choice then "EQUAL" else "DIFFERENT"} (native gates \
      {(gs.zipIdx.filter (·.1.1 == .native)).map (·.2)} of {gates})",
    s!"parts {if dParts.isEmpty then "EQUAL" else "DIFFERENT"} ({count} identities as Yul, \
      {(q.native .perm).length} permutation, {cs.lookups.size} lookups, \
      {cs.trashcans.size} trash, helpers {hs.map (·.name)})",
    s!"block {if w.exact then "EQUAL as printed" else
        if w.diff.isEmpty then "EQUAL" else "DIFFERENT"} \
      ({R.length} lines){if w.missing.isEmpty then "" else
        s!", arms without a builder: {w.missing.map hexS}"}",
    s!"memory moved by one distance: {if moved then "nothing changes" else "CHANGES"}; {
      controls.length} controls {
      if passed.isEmpty then "fail as they must" else s!"PASS: {passed}"}; \
      changes under {differ}{if unlimited then ", and without the byte budget" else ""}"] ++
      dParts.take 12 ++ w.diff.take 12,
   ⟨choice, dParts.isEmpty, w.diff.isEmpty, w.missing, w.exact, moved, passed, changes⟩)

/-! ### Chains of seven limbs

No circuit of the v1 corpus prints a call of `q_limb7`. Four contracts under `defects/` do; their
circuit is in `helper/src/circuits/defects.rs`. Its gate is
`s · ((x0 + c1·x1 + … + c6·x6) · t)`, with the coefficients of `q_limb7`, where `t` is `x0`
(control) or `x0 + c1·x1` (shared). -/

/-- The gate, for evaluations of `a_0 … a_6` from the address `a` on. -/
def limbGate (a : Nat) (shared : Bool) : NExpr :=
  let x (i : Nat) : NExpr := .col .advice i 0 (.at (a + 32 * i))
  let sum := (limb7Coeffs false).zipIdx.foldl (init := x 0) fun e c =>
    .sum e (.scaled (x (c.2 + 1)) c.1)
  let t := if shared then .sum (x 0) (.scaled (x 1) ((limb7Coeffs false).headD 0)) else x 0
  .prod (.selector 0) (.prod sum t)

/-- **One of the four contracts**: the gate's lines stand in it, once; and the name that the fusion
    removed is found in the two contracts that do not compile (`var3`), and only there. -/
def limbCase (dir name : String) (shared : Bool) : IO (String × Bool) := do
  let sol ← IO.FS.readFile (System.FilePath.mk dir / name / "Halo2Verifier.sol")
  let ls := (sol.splitOn "\n").map unindent
  let some a := ls.findSome? fun l => if l.startsWith "let a_0 := mload(" then
      hexNat ((l.drop 17).toString.splitOn ")").head! else none
    | return (s!"{name}: no a_0", false)
  let i := gateIdent (limbGate a shared) .main none
  let want := flatLines 0 (i.steps.map (QStep.toPCode 0))
  let n := ((ls.tails).filter fun t => t.take want.length = want).length
  let called := (i.steps.filterMap QStep.helper).map (·.name)
  let res := match boundIdent i with
    | .ok _ => !shared
    | .error e => shared && e = .unbound "var3"
  let helpers := partsOfBlock (recordedBlock sol)
  let h := linesL 12 (quotientHelpersC (helpersOf [identEvalPC estMap i])) == helpers.helpers
  return (s!"{name}: lines found {n} time(s), calls {called}, helper text {h}, \
    unbound name {repr (unbound i.res [] i.steps)}", n = 1 && called = ["q_limb7"] && res && h)

/-- The same gate with the wide coefficients calls the wide helper; no recorded contract has it. -/
def wideFires : Bool :=
  let x (i : Nat) : NExpr := .col .advice i 0 (.at (0x1000 + 32 * i))
  let e := (limb7Coeffs true).zipIdx.foldl (init := x 0) fun e c =>
    .sum e (.scaled (.prod (x (c.2 + 1)) (x c.2)) c.1)
  let i := gateIdent e .main none
  (i.steps.filterMap QStep.helper).map (·.name) = ["q_limb7_wide"] &&
    (unbound i.res [] i.steps).isNone

/-- Every v1 circuit under `root` (or those named), with a table at the end. Exit code 0 when all
    agree. -/
def identitiesMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut table : List (String × IdVerdict) := []
  let mut bad := 0
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "vk.json").pathExists do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
        match ← Recorded.read d.path with
        | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
        | .ok rec =>
            let (ls, v) := identitiesCase c rec
            IO.println s!"{c.name}:"
            for l in ls do IO.println s!"  {l}"
            table := (c.name, v) :: table
            unless v.choice && v.parts && v.block && v.moved && v.passed.isEmpty &&
                (v.exact || !v.missing.isEmpty) do bad := bad + 1
  IO.println "circuit | choice | parts | block | as printed | moved | controls | missing arms"
  for (n, v) in table.reverse do
    IO.println s!"{n} | {v.choice} | {v.parts} | {v.block} | {v.exact} | {v.moved} | {
      v.passed.isEmpty} | {v.missing.map hexS}"
  if only.isEmpty then
    for x in ["reversed", "64 bytes apart", "no byte budget"] do
      let n := table.countP fun v => v.2.changes.contains x
      IO.println s!"control, {x}: another result for {n} circuits"
      if n = 0 then bad := bad + 1
    for (n, shared) in [("limb-product-inline-control", false),
        ("limb-product-inline-shared", true),
        ("limb-product-native-control", false), ("limb-product-native-shared", true)] do
      let (l, ok) ← limbCase (root ++ "/defects") n shared
      IO.println s!"{l}: {if ok then "as it must" else "FAIL"}"
      unless ok do bad := bad + 1
    IO.println s!"wide coefficients call q_limb7_wide: {wideFires}"
    unless wideFires do bad := bad + 1
  bad := bad + (← missing root only (table.map (·.1)) (·.ownV1))
  IO.println s!"{table.length} circuits, {bad} failures"
  return if bad == 0 && !table.isEmpty then 0 else 1

end Midfall.Corpus
