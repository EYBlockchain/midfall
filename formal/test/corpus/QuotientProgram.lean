import Corpus
import Midfall.Gen.Plan.Blocks
import Midfall.Gen.Plan.Quotient.Certificate
import Midfall.Gen.Plan.Quotient.Compilable
import Midfall.Reference.Common.Keccak

/-!
# QuotientProgram: the quotient compiler against the programs Rust recorded

## Purpose
For every recorded circuit of the v1 profile: compile the key's gates with the Lean port of Rust's
quotient compiler, encode, and compare with what the pinned Rust generator recorded: the program
byte for byte, the constant table word for word. The first difference is printed with the listing
around it. Three more things are reported: whether each gate's lowered expression is Rust's (by the
hash in the certificate, so also for the gates that are not in the program), whether the proved
interpreter accepts the program (`Qvm.wf`), and which forms the circuit uses.

    .lake/build/bin/midfall-corpus --quotient corpus/pin-outputs [name …]

## Main definitions
* `constantsOf`: the named addresses of a printed verifier.
* `Recorded`, `Recorded.read`: what Rust recorded. `sizesOf`: the program's sizes.
* `uncheckedPlan`, `layoutOf`: the planner's addresses of the evaluations and challenges.
* `diffBytes`: the first difference, in words.
* `exprHash`: Rust's hash of a lowered expression.
* `cfgOf`, `wfReport`: the interpreter's configuration, and what `Qvm.wf` rejects.
* `usesOf`, `Uses`: which recognisers fire.
* `checkCase`: the report on one circuit.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
* The addresses of the evaluations and challenges are the planner's (`Plan.qLayout`), for a program
  of the recorded size. `ethereum-signature` is outside version 1, but the compiler is tested on
  it too, so the plan is made without the planner's checks.
* The gates that Rust chose to evaluate natively are read from the recorded certificate (field
  `execution`). Every v1 circuit of the corpus has one, so the listing's calls are not needed.

## References
`corpus/pin-outputs/MANIFEST.md`; `src/lowering/diagnostics.rs:291-415` of
`proofs/solidity-verifier` at the pin `33281c58` (hashes); SPEC §7.4; PLAN §3 decisions 61, 65.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance
open Midfall.Gen.Quotient Midfall.Ir.Qvm
open YulSemantics.EVM (U256)

/-! ### Addresses -/

/-- A hexadecimal number with `0x`, as the contracts print them. -/
def hexNat (s : String) : Option Nat :=
  if s.startsWith "0x" then
    (s.drop 2).toString.toList.foldlM (init := 0) fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
      else none
  else none

/-- The words of a line, without empty ones. -/
def wordsOf (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

/-- **The named addresses of a printed verifier**: its lines
    `uint256 internal constant NAME = 0x…;`. -/
def constantsOf (sol : String) : List (String × Nat) :=
  (sol.splitOn "\n").filterMap fun l => match wordsOf l with
    | "uint256" :: "internal" :: "constant" :: n :: "=" :: v :: _ =>
        (hexNat (v.splitOn ";").head!).map fun x => (n, x)
    | _ => none

/-- The value in the first line `let NAME := 0x…`. -/
def letOf (sol name : String) : Option Nat :=
  (sol.splitOn "\n").findSome? fun l => match wordsOf l with
    | "let" :: n :: ":=" :: v :: _ => if n = name then hexNat v else none
    | _ => none

/-! ### What Rust recorded -/

/-- One identity of the recorded certificate. -/
structure Entry where
  /-- How it is evaluated, in Rust's words. -/
  exec : String
  /-- The hash of its lowered expression. -/
  hash : Nat
  /-- Its gap, none for the main accumulator. -/
  gap : Option Nat

/-- **What Rust recorded for a circuit.** -/
structure Recorded where
  /-- The program. -/
  bytes : List UInt8
  /-- Its listing: byte offset and text of each instruction. -/
  listing : List (Nat × String)
  /-- The constant table. -/
  consts : List Nat
  /-- The identities, in order. -/
  entries : List Entry
  /-- The number of gate, permutation, lookup and trash identities. -/
  counts : List Nat
  /-- The columns of the simple selectors. -/
  cols : List Nat
  /-- The tail of each bucket. -/
  tails : List Nat

/-- Read what Rust recorded. -/
def Recorded.read (dir : System.FilePath) : IO (Except String Recorded) := do
  let hex ← IO.FS.readFile (dir / "quotient_program.hex")
  let txt ← IO.FS.readFile (dir / "quotient_program.txt")
  let kc := jParse (← IO.FS.readFile (dir / "quotient_constants.json"))
  let ct := jParse (← IO.FS.readFile (dir / "quotient_certificate.json"))
  return do
    let kc ← kc
    let ct ← ct
    let hex := hex.trimAscii.toString
    let some n := hexNat ("0x1" ++ hex) | throw "the program is not hexadecimal"
    let bytes := (natToBytesBE n (hex.length / 2 + 1)).data.toList.drop 1
    let consts ← (← jArray kc "constants_be_hex").toList.mapM fun v => do
      let some n := hexNat ("0x" ++ (← jStrVal v)) | throw "bad constant"
      return n
    let entries ← (← jArray ct "entries").toList.mapM fun e => do
      let some h := hexNat (← jString e "expression_hash") | throw "bad hash"
      let gap ← match ← e.getObjVal? "selector_gap" with
        | .null => pure none
        | v => some <$> jNatVal v
      return { exec := ← jString e "execution", hash := h, gap : Entry }
    let listing := (txt.splitOn "\n").filterMap fun l =>
      ((l.splitOn " ").head!.toNat?).map fun o => (o, l)
    return { bytes, listing, consts, entries
             counts := ← ["gate", "permutation", "lookup", "trash"].mapM fun f =>
               jNat ct s!"{f}_identities"
             cols := (← jNatArr ct "simple_selector_cols").toList
             tails := (← jNatArr ct "selector_tail_exponents").toList }

/-! ### The planner's addresses -/

/-- The sizes of the recorded program. No file has the size of the interpreter's stack: it is 0, and
    enters only `TRACE_U256_MPTR`, through a maximum. -/
def sizesOf (rec : Recorded) : Gen.QuotientSizes where
  consts := rec.consts.length
  len := rec.bytes.length
  powers := powerWords (maxPower (rec.entries.map (·.gap)) rec.tails)
  stack := 0

/-- The plan of a key without the checks that `Plan.of` makes; none if the point sets cannot be
    computed. -/
def uncheckedPlan (I : GenInput) (q : Gen.QuotientSizes) : Option Gen.Plan :=
  let F := Features.of I.render
  let P := Gen.ProtocolPlan.ofKey I.vk F
  (Gen.pointSets I.vk P.rotations (Reference.Schedule.queryShape I.vk F)).toOption.map fun sets =>
    { input := I, protocol := P, sets, quotient := q }

/-- **The addresses of the evaluations and challenges**, for a program of the recorded size. -/
def layoutOf (c : Case) (rec : Recorded) : Except String QLayout :=
  match uncheckedPlan c.input (sizesOf rec) with
  | some p => .ok p.qLayout
  | none => .error "a polynomial is opened twice at one point"

/-! ### Differences -/

/-- A number in hexadecimal. -/
def hexS (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The instructions with their byte offsets. -/
def offsets (code : List CInstr) : List (Nat × CInstr) :=
  (code.foldl (fun (o, l) i => (o + i.encode.length, (o, i) :: l)) (0, [])).2.reverse

/-- **The first difference of two byte strings**, with Rust's listing around it and the instructions
    of the Lean program there. Nothing when they are equal. -/
def diffBytes (rec : Recorded) (P : Gen.Quotient.Program r) : List String :=
  let bs := P.bytes
  if bs == rec.bytes then [] else
  let i := (List.zipWith (· == ·) bs rec.bytes).takeWhile id |>.length
  let near (o : Nat) : Bool := i ≤ o + 40 && o ≤ i + 24
  [s!"first difference at byte {i}; lengths: Lean {bs.length}, Rust {rec.bytes.length}"] ++
    ((rec.listing.filter fun l => near l.1).map fun l => s!"  Rust {(l.2.take 200).toString}") ++
    ((offsets P.code).filter fun l => near l.1).map fun l =>
      s!"  Lean {l.1}: {((repr l.2).pretty.take 200).toString}"

/-- The first difference of the constant tables. -/
def diffConsts (rec : Recorded) (P : Gen.Quotient.Program r) : List String :=
  let cs := P.consts.map (·.toNat)
  if cs == rec.consts then [] else
  let i := (List.zipWith (· == ·) cs rec.consts).takeWhile id |>.length
  [s!"constants differ from slot {i}: Lean {cs[i]?.map hexS}, Rust {rec.consts[i]?.map hexS}; \
    lengths {cs.length}, {rec.consts.length}"]

/-! ### The lowered expressions -/

/-- Rust's hash of a lowered expression (`diagnostics.rs:408-415`), as the generator computes it for
    the certificate. The recorded certificates have Rust's. -/
def exprHash (e : QExpr (Fr r)) : Nat :=
  domainHash keccak256 "midfall.qcert.expr.v1" (exprBytes e)

/-! ### The interpreter's test -/

/-- **The interpreter's configuration** for a program of `len` bytes, from the printed addresses and
    the compiler's result: the payload starts at `VK_MPTR` with a header of 32 words; the data
    region is from `CHALLENGE_MPTR` to `SELECTOR_ACC_MPTR`; then the buckets, the accumulator, the
    word of the trace number, the powers, and the stack up to `TRACE_U256_MPTR`. The words of the
    header and of the tail are zero here, `Qvm.wf` only looks at their number. -/
def cfgOf (names : List (String × Nat)) (P : Gen.Quotient.Program r) (len : Nat) : QCfg :=
  let a (n : String) := (names.lookup n).getD 0
  let pre := List.replicate 32 (0 : U256) ++ P.consts
  let vk := a "VK_MPTR"
  let ch := a "CHALLENGE_MPTR"
  let sel := a "SELECTOR_ACC_MPTR"
  let stack := sel + 32 * (P.tails.length + 2 + powerWords P.maxPower)
  { base := vk, pre, chead := 32, ndata := (sel - ch) / 32, yIdx := (a "Y_MPTR" - ch) / 32
    nsel := P.tails.length, ngap := 1, npow := powerWords P.maxPower
    nstack := (a "TRACE_U256_MPTR" - stack) / 32
    tail := Array.replicate (ch - (vk + 32 * pre.length + 32 * ((len + 31) / 32))) 0
    nident := P.natives }

/-- The clauses of `wfStep` that fail for an instruction, in words. -/
def clauses (cfg : QCfg) (len : Nat) (a : QAbs) (i : QInstr) : List String :=
  let bad (b : Bool) (s : String) : List String := if b then [] else [s]
  match i with
  | .pushMem q => bad (cfg.dptr len q) "address" ++
      bad (!a.top || decide (a.depth < cfg.nstack)) "stack full"
  | .pushConstU8 c => bad (cfg.c8 c) "constant" ++
      bad (!a.top || decide (a.depth < cfg.nstack)) "stack full"
  | .add | .mul => bad a.top "no top" ++ bad (decide (1 ≤ a.depth)) "nothing below the top"
  | .neg => bad a.top "no top"
  | .addConstU8 c | .mulConstU8 c => bad a.top "no top" ++ bad (cfg.c8 c) "constant"
  | .addMemU16 q | .mulMemU16 q => bad a.top "no top" ++ bad (cfg.dptr len q) "address"
  | .addConstMem q c => bad a.top "no top" ++ bad (cfg.dptr len q && cfg.c8 c) "operand"
  | .addProd p q => bad a.top "no top" ++ bad (cfg.dptr len p && cfg.dptr len q) "address"
  | .runProdConst ts => bad a.top "no top" ++ bad (decide (ts.length < 65536)) "too long" ++
      bad (ts.all fun t => cfg.dptr len t.1 && cfg.dptr len t.2.1 && cfg.c8 t.2.2) "operand"
  | .lin7 ts => bad (decide (ts.length = 7)) "not seven terms" ++
      bad (ts.all (cfg.t3 len)) "operand" ++
      bad (!a.top || decide (a.depth < cfg.nstack)) "stack full"
  | .modarith7 m => bad (m.ok cfg len) "operands of modarith7" ++ bad m.proved "pairwise group" ++
      bad (!a.top || decide (a.depth < cfg.nstack)) "stack full"
  | .foldSelector s g => bad a.top "no top" ++ bad (decide (a.depth = 0)) "words below the top" ++
      bad (decide (s < cfg.nsel ∧ s < 256)) "bucket" ++ bad (decide (g < cfg.npow)) "power"
  | .native (.ident k) => bad (decide (k < cfg.nident)) "number of the native gate"
  | .native _ => []

/-- The abstract state after an instruction of the compiler; for one the interpreter does not have,
    from its effect on the stack. -/
def absC (a : QAbs) (i : CInstr) : QAbs :=
  let off := a.off + i.encode.length
  match i with
  | .base i => stepAbs a i
  | i => match i.effect with
    | .push => ⟨off, a.pushD, true⟩
    | .binary => ⟨off, a.depth - 1, true⟩
    | .inPlace => ⟨off, a.depth, a.top⟩
    | .fold => ⟨off, a.depth, false⟩
    | .native => ⟨off, 0, false⟩

/-- **The verdict of `Qvm.wf`, and why.** When every instruction of the program is one of the
    interpreter's, the verdict is `Qvm.wf` itself. Otherwise the program is rejected, for the
    instructions the interpreter does not have (listed with their number); the clauses are still
    evaluated for the others. -/
def wfReport (cfg : QCfg) (code : List CInstr) : Bool × List String :=
  let len := (encodeC code).length
  let missing := code.filter fun i => i.toQ.isNone
  let ms := (sortedSet (missing.map (·.op))).map fun o =>
    s!"{hexS o}×{missing.countP (·.op == o)}"
  let ok := match toQL code with
    | some p => Midfall.Ir.Qvm.wf cfg p
    | none => false
  let step := code.foldl (init := (QAbs.init, ([] : List String))) fun (a, l) i =>
    let l := match i with
      | .base q => if wfStep cfg len a q then l else
          s!"byte {a.off}: {", ".intercalate (clauses cfg len a q)}" :: l
      | _ => l
    (absC a i, l)
  (ok, (if ms.isEmpty then [] else [s!"not in the interpreter: {" ".intercalate ms}"]) ++
    (if cfg.ok len then [] else [s!"configuration: end {decide (cfg.endAddr len < 2 ^ 32)}, \
      y {decide (cfg.yIdx < cfg.ndata)}, tail {cfg.tail.size}"]) ++
    step.2.reverse ++ (if step.1.top then ["a value is left on the stack"] else []))

/-! ### The forms a circuit uses -/

/-- Which recogniser found each block of a `modarith7`: `takeBlocks` again, with names. -/
def blockNames : Nat → Terms r → List String
  | 0, _ => []
  | n + 1, ts =>
    let try' (s : String) (f : Terms r → Option (Found r)) (k : Unit → List String) :=
      match f ts with
      | some (_, rest) => s :: blockNames n rest
      | none => k ()
    try' "pairwise" findPair fun _ => try' "factored row" findFactoredRow fun _ =>
      try' "row" findRow fun _ => try' "lin7" findLin fun _ => []

/-- The forms of the terms that `spread` handles, after the blocks are gone. -/
def restNames (ts : Terms r) : List String :=
  (takeBlocks ts.length ts).2.map fun t =>
    if (memTerm t.2).isSome then "word" else if (memPair t.2).isSome then "product"
    else "word × sum"

/-- **The recognisers that fire on an expression**, in the order of `emitC`. The positions in the
    constant table are not looked at: no circuit of the corpus has more than 256 constants. -/
def usesOf : Nat → QExpr (Fr r) → List String
  | 0, _ => ["out of fuel"]
  | n + 1, e =>
    match pow5Base e with
    | some b => "pow5" :: usesOf n b
    | none =>
    let sum (c : Bool) (e : QExpr (Fr r)) : List String :=
      let ts := (affine e 1).2
      ["modarith7", if c then "condition" else "no condition"] ++
        (blockNames ts.length ts ++ restNames ts).map (s!"in modarith7: " ++ ·)
    match (condSplit e).bind fun c => (fuseSum (some c.1) c.2).map fun _ => c.2 with
    | some x => sum true x
    | none =>
    if (fuseSum none e).isSome then sum false e else
    match limbShape e with
    | some (.lin _) => ["whole lin7"]
    | some (.row _ _) => ["whole row"]
    | some (.pair _ _ _) => ["whole pairwise"]
    | none =>
    match splitBlock e with
    | some (_, x) => "block + rest" :: usesOf n x
    | none =>
    match e with
    | .const _ | .mem _ => []
    | .neg a => usesOf n a
    | .mul a b => usesOf n a ++ usesOf n b
    | .add a b =>
        if (addedOf [] b).isSome then "added product (right)" :: usesOf n a
        else if (addedOf [] a).isSome then "added product (left)" :: usesOf n b
        else usesOf n a ++ usesOf n b

/-- Each word of a list with its number of occurrences, in the order of first appearance. -/
def tally (l : List String) : String :=
  ", ".intercalate (l.eraseDups.map fun s => s!"{s} ×{l.count s}")

/-- The largest counts of the groups of the `modarith7` instructions of a program, and their
    flags. -/
def ma7Summary (code : List CInstr) : String :=
  let ms := code.filterMap fun | .base (.modarith7 m) => some m | _ => none
  let mx (f : MA7 → Nat) := (ms.map f).foldl max 0
  if ms.isEmpty then "none" else
  s!"{ms.length}, flags {sortedSet (ms.map (·.flags))}, at most lin {mx (·.lin.length)}, \
    row {mx (·.rows.length)}, pair {mx (·.pairs.length)}, mem {mx (·.mems.length)}, \
    prod {mx (·.prods.length)}"

/-! ### One circuit -/

/-- The result for one circuit. -/
structure Verdict where
  /-- The program is Rust's. -/
  program : Bool
  /-- The constant table is Rust's. -/
  consts : Bool
  /-- Everything else that is compared: expressions, gaps, tails, counts, columns, addresses. -/
  rest : Bool
  /-- `Qvm.wf` holds. -/
  wf : Bool

/-- **Compile, compare, report.** The lines to print, and the result. -/
def checkCase (c : Case) (rec : Recorded) : List String × Verdict :=
  let cs := c.input.vk.cs
  let names := constantsOf c.verifier
  let gates := (cs.gates.toList.map (·.polys.size)).sum
  let native := (rec.entries.zipIdx.filter fun e =>
    e.1.exec.startsWith "NativeIdentity").map (·.2)
  let forms := formsOf gates native
  let fail (s : String) : List String × Verdict := ([s!"FAIL: {s}"], ⟨false, false, false, false⟩)
  match layoutOf c rec with
  | .error e => fail e
  | .ok L =>
  match compile cs c.input.vk.csDegree L forms with
  | .error e => fail s!"the compiler refuses: {repr e}"
  | .ok P =>
  let dp := diffBytes rec P
  let dc := diffConsts rec P
  let formName (f : Form) : String := match f with
    | .inline => "Inline" | .native => "NativeIdentity" | .bytecode => "Interpreted"
  let len := P.bytes.length
  let cfg := cfgOf names P len
  let hashes := P.gates.map fun g => exprHash g.expr
  let checks : List (String × Bool) := [
    ("expression hashes", hashes == (rec.entries.take gates).map (·.hash)),
    ("forms", (forms.zip rec.entries).all fun x => x.2.exec.startsWith (formName x.1)),
    ("`compilable`: false exactly when the program has `fold_main`",
      compilable cs c.input.vk.csDegree L forms == (toQL P.code).isSome),
    ("gaps", P.gaps == rec.entries.map (·.gap)),
    ("tails", P.tails == rec.tails),
    ("selector columns", selectorCols cs == rec.cols),
    ("counts", match countsOf cs c.input.vk.csDegree with
      | .ok k => [gates, k.perm, k.lookup, k.trash] == rec.counts
      | .error _ => false),
    ("q_const_mptr", letOf c.verifier "q_const_mptr" == some cfg.constAddr),
    ("q_program_mptr", letOf c.verifier "q_program_mptr" == some cfg.progAddr),
    ("q_sp", letOf c.verifier "q_sp" == some (cfg.stackAddr len)),
    ("end of the payload", names.lookup "CHALLENGE_MPTR" == some (cfg.dataAddr len))]
  let wrong := (checks.filter (!·.2)).map (·.1)
  let (wf, why) := wfReport cfg P.code
  let ops := (usedOps P.code).map fun o => s!"{hexS o}×{P.code.countP (·.op == o)}"
  let inCode := (forms.zip P.gates).filterMap fun x =>
    if x.1 = .bytecode then some x.2.expr else none
  let uses := inCode.flatMap fun e => usesOf (emitFuel e) e
  let alone := (inCode.flatMap constsOf).toFinset.card
  ([s!"program {if dp.isEmpty then "EQUAL" else "DIFFERENT"} ({len} bytes, {P.code.length} \
      instructions), constants {if dc.isEmpty then "EQUAL" else "DIFFERENT"} ({P.consts.length}), \
      {checks.length} other checks \
      {if wrong.isEmpty then "hold" else s!"FAIL: {wrong}"}, wf {wf}"] ++ dp ++ dc ++
    why.map ("wf: " ++ ·) ++
    [s!"stack {P.maxStack}, highest power {P.maxPower}, native gates {P.natives}, \
      opcodes {" ".intercalate ops}",
      s!"numbers bounded by `compilable`: {(selectorCols cs).length} selectors, {P.gaps.length} \
      identities, {alone} constants",
      s!"modarith7: {ma7Summary P.code}", s!"forms: {tally uses}"],
    ⟨dp.isEmpty, dc.isEmpty, wrong.isEmpty, wf⟩)

/-- Every v1 circuit under `root` (or those named), with a table at the end. Exit code 0 when every
    program, table and other check agrees; the verdict of `Qvm.wf` is reported, not required. -/
def quotientMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut table : List (String × Verdict) := []
  let mut bad := 0
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "vk.json").pathExists do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
        match ← Recorded.read d.path with
        | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
        | .ok rec =>
            let (ls, v) := checkCase c rec
            IO.println s!"{c.name}:"
            for l in ls do IO.println s!"  {l}"
            table := (c.name, v) :: table
            unless v.program && v.consts && v.rest do bad := bad + 1
  IO.println "circuit | program | constants | other | wf"
  for (n, v) in table.reverse do
    IO.println s!"{n} | {v.program} | {v.consts} | {v.rest} | {v.wf}"
  bad := bad + (← missing root only (table.map (·.1)) (·.ownV1))
  IO.println s!"{table.length} circuits, {bad} failures"
  return if bad == 0 && !table.isEmpty then 0 else 1

end Midfall.Corpus
