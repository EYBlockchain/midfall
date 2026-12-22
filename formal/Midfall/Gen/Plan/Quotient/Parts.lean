import Midfall.Gen.Plan.Blocks
import Midfall.Gen.Plan.Quotient.Choice
import Midfall.Gen.Plan.Quotient.Plans
import Midfall.Ir.Blocks.Quotient.Tail

/-!
# Midfall.Gen.Plan.Quotient.Parts: the quotient block, from the key and the memory map

## Purpose
The last step of the quotient's compiler: from the constraint system and the addresses it computes
all that the builder of the quotient block takes, and the helper functions that its lines call.
These are the fields `qHelpers`, `qCfg`, `prog` and `quotient` of `Midfall.Gen.MainPlan`. Layer 3
(`Gen`) of SPEC §5.3.

## Main definitions
* `gateExprs`, `gatesInRange`: the gates' polynomials for the emitter; the test on their addresses.
* `quotientProgram`: the choice of the native gates and the program.
* `quotientSizes`: **what the memory map needs to know of the quotient** (`QuotientSizes`).
* `Plan.qWords`: the addresses that a plan gives.
* `callsP`, `callsL`, `helpersOf`: the helper functions that generated lines call.
* `QuotientMap`: the addresses the block uses. `KeyWords`: the rest of the key's payload.
* `QuotientParts`, `quotientParts`, `QuotientParts.block`: **the block's inputs.**

## The memory map and the program
The program is part of the key's payload, and the memory after the payload holds the evaluations. So
the addresses in the program depend on the program's length. Rust repeats the two computations until
nothing changes (`src/lowering/vk.rs`, at most 8 rounds). Here one round is enough:

1. `quotientSizes`, with the evaluations and challenges at *any* addresses that satisfy the two
   conditions below;
2. the memory map, from these sizes;
3. `quotientProgram` and `quotientParts`, with the addresses of that map.

**Conditions.** (a) Every address in a gate is at least `0x100` and below `0x10000`: then every one
has two bytes in the program and four hexadecimal digits in the text (`gatesInRange`; an error
otherwise). (b) The addresses of step 1 and those of step 3 differ by one number, the same for all:
the compiler does not only print and encode addresses, it also **sorts** products and words by
address, and tests whether addresses are 32 bytes apart or equal (`Affine`, `Shapes`, `Modarith`).
So a map that keeps the order but changes a distance can change the program. In the pinned layout
(b) holds: the evaluations and the challenges are at fixed distances from the end of the payload.
The raised layout moves them all by one number more. The three steps are `Plan.build`
(`Midfall/Gen/Plan/Build.lean`).

**What is checked.** Step 3 does not rely on this argument: it computes the program again and
compares the regions with those the program needs (`checkMap`). If the sizes of step 1 were not
those of step 3, the result would be `CError.memoryMap`, not a wrong contract.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here. A later theorem on the block has `quotientParts … = .ok q` as hypothesis; then
the equations tested by `checkMap` and `gatesInRange` are available without any fact about the
planner.

## Assumptions
None.

## Not covered
* A gate with an address of `0x10000` or more, or below `0x100`: `CError.addressRange`. Rust prints
  such a contract; the program would need opcode 0x02, which is refused in any case.
* A program with an instruction that the interpreter's type does not have: `QError.opcode`.

## References
`src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin `33281c58`: 82-134
(`helper_flags`), 249-287 (sizes, tails), 361-461, 1813-1900; `src/lowering/plan.rs`: 100-140;
`src/lowering/vk.rs` (the fixpoint); `src/lowering/layout/memory.rs`: 560-700. SPEC §7.4;
`docs/SKELETON.md` §7.2, §9.2 (P0).
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2

/-! ### The gates -/

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- **The polynomials of all gates**, in order, for the emitter. -/
def gateExprs : Except CError (List NExpr) :=
  (cs.gates.toList.flatMap (·.polys.toList)).mapM fun e => liftQ (lowerN cs W.toQLayout e)

/-- The addresses an expression reads that are printed as numbers. -/
def _root_.Midfall.Ir.Qvm.NExpr.addrs : NExpr → List Nat
  | .col _ _ _ (.at a) => [a]
  | .const _ | .selector _ | .col _ _ _ (.sym _ _) => []
  | .neg a | .scaled a _ => a.addrs
  | .sum a b | .prod a b => a.addrs ++ b.addrs

/-- **Every address in a gate has two bytes and four digits**, or the first one that has not. -/
def gatesInRange (es : List NExpr) : Except CError Unit :=
  match (es.flatMap NExpr.addrs).find? fun a => ¬ (0x100 ≤ a ∧ a < 0x10000) with
  | none => .ok ()
  | some a => .error (.addressRange a)

/-- **The program**, with the native gates chosen as Rust chooses them; and the gates' polynomials
    with the form of each gate. -/
def quotientProgram : Except CError (Program p × List (Form × NExpr)) := do
  let es ← gateExprs cs W
  gatesInRange es
  let gs ← gateIds cs W.toQLayout
  let forms := formsOf gs.length (← chooseNative gs es)
  let P ← compile cs deg W.toQLayout forms
  .ok (P, forms.zip es)

/-! ### Sizes -/

/-- The words a permutation or lookup body needs: the larger of the two, nothing for a family the
    circuit does not have (Rust `native_callback_scratch_words`, `quotient.rs:1335-1351`). -/
def scratchWords (perm : PermPlan) (ls : List LookupPlan) : Nat :=
  max (if perm.vals.isEmpty then 0 else perm.scratchWords)
    (if ls.isEmpty then 0 else lookupScratchWords ls)

/-- The sizes for a program (Rust `quotient_stack_words_for_build`, `quotient_state_words`,
    `quotient.rs:249-272`). -/
def sizesOf (P : Program p) (perm : PermPlan) (ls : List LookupPlan) : QuotientSizes where
  consts := P.consts.length
  len := P.bytes.length
  powers := powerWords P.maxPower
  stack := max P.maxStack (scratchWords perm ls)

/-- **The sizes, from the key**, with the evaluations and challenges at any addresses as the module
    docstring says. -/
def quotientSizes : Except CError QuotientSizes := do
  let (P, _) ← quotientProgram cs deg W
  .ok (sizesOf P (← permPlan cs deg W) (← lookupPlans cs deg W))

end

/-- **The addresses of the evaluations and challenges**, all from the plan. -/
def _root_.Midfall.Gen.Plan.qWords (p : Plan) : QWords where
  toQLayout := p.qLayout
  sigmas := p.sigmaPtrs
  zs := p.productPtrs
  lookups := p.lookupPtrs
  trash := p.trashPtrs

/-! ### Helpers -/

mutual
/-- The names of the functions a statement calls; of a loop's body, the printed iteration. -/
def callsP : PCode → List String
  | .call _ _ f _ _ => [f]
  | .block b | .ifNZ _ b _ => callsL b
  | .forN _ i _ p b _ => callsL i ++ callsL (p 0) ++ callsL (b 0)
  | .pre _ c | .post _ _ c | .brkRhs c | .flush c | .after c _ => callsP c
  | _ => []
/-- The names of the functions the statements call. -/
def callsL : List PCode → List String
  | [] => []
  | c :: cs => callsP c ++ callsL cs
end

/-- **The helpers that the generated lines `c` call**, in the template's order (Rust `helper_flags`,
    `quotient.rs:91-117`). -/
def helpersOf (c : List PCode) : List PFn :=
  [qPow5PF, qLimb7PF false, qLimb7PF true].filter fun f => (callsL c).contains f.name

/-! ### The block -/

/-- **The addresses the quotient block uses.** -/
structure QuotientMap extends NativePlan where
  /-- `TRASH_CHALLENGE_MPTR`. -/
  tau : Nat
  /-- `Y_MPTR`. -/
  y : Nat
  /-- `QUOTIENT_EVAL_MPTR`. -/
  quotEval : Nat

/-- **The key's payload around the quotient's part**: the words before the table of constants and
    the bytes after the program. -/
structure KeyWords where
  /-- The header. -/
  head : List U256
  /-- The commitments, whole words. -/
  tail : Array UInt8

/-- **The interpreter's memory**: the regions of the map, and the constants. One word after the
    accumulator is not used (the trace number). -/
def interpCfg {p : ℕ} (P : Program p) (A : QuotientMap) (K : KeyWords) : QCfg where
  base := A.vk
  pre := K.head ++ P.consts
  chead := K.head.length
  ndata := (A.sel - A.dataBase) / 32
  yIdx := dataIx A.dataBase A.y
  nsel := P.tails.length
  ngap := 1
  npow := powerWords P.maxPower
  nstack := (A.top - A.stack) / 32
  tail := K.tail
  nident := P.natives

/-- **The regions are where the program needs them**: the interpreter's memory, computed from the
    program's length, and the map have the same addresses, and the stack has room. -/
def checkMap (cfg : QCfg) (len : Nat) (s : QuotientSizes) (A : QuotientMap) : Except CError Unit :=
  match [("data", cfg.dataAddr len, A.dataBase), ("sel", cfg.selAddr len, A.sel),
      ("numer", cfg.numerAddr len, A.numer), ("spow", cfg.spowAddr len, A.spow),
      ("stack", cfg.stackAddr len, A.stack)].find? fun r => r.2.1 ≠ r.2.2 with
  | some r => .error (.memoryMap r.1)
  | none => if A.stack + 32 * s.stack ≤ A.top then .ok () else .error (.memoryMap "top")

/-- The program for the interpreter, or the first instruction it does not have. -/
def baseProg (code : List CInstr) : Except CError (List QInstr) :=
  match toQL code with
  | some prog => .ok prog
  | none => .error (.expr (.opcode (((code.find? (·.toQ.isNone)).map CInstr.op).getD 0)))

/-- **The identities of the gates of one form**, with their gaps. `P` is the program, `gs` are the
    gates' forms and polynomials. -/
def identsOf {p : ℕ} (P : Program p) (gs : List (Form × NExpr)) (f : Form) :
    Except CError (List QIdent) :=
  ((gs.zip (P.gates.zip P.gaps)).filter (·.1.1 = f)).mapM fun x =>
    boundIdent (gateIdent x.1.2 x.2.1.target x.2.2)

/-- **The generated parts**: the inline gates, the native bodies (nothing for a family the circuit
    does not have), the trash arguments, the buckets' tails that are not 0. -/
def partsOf (A : QuotientMap) (inl nat : List QIdent) (perm : PermPlan) (ls : List LookupPlan)
    (ts : List QTrash) (tails : List Nat) : QParts where
  inline := inl.flatMap (identPC A.toMainMap)
  native
    | .perm => if perm.vals.isEmpty then [] else permBodyPC A.toNativePlan perm
    | .lookup => lookupBodyPC A.toNativePlan ls
    | .ident k => ((nat[k]?).map (identPC A.toMainMap)).getD []
  trash := if ts.isEmpty then [] else [trashPC A.toMainMap A.fold A.tau ts]
  tails := tails.zipIdx.filterMap fun t => if t.1 = 0 then none else some ⟨t.2, t.1⟩
  quotEval := A.quotEval

/-- The lines of all generated parts, for a program with `n` native gates. -/
def QParts.lines (q : QParts) (n : Nat) : List PCode :=
  q.inline ++ q.native .perm ++ q.native .lookup ++
    (List.range n).flatMap (fun k => q.native (.ident k)) ++ q.trash

/-- **The compiled quotient**: the program with all its instructions, and what the block's lines are
    printed from. -/
structure QuotientParts (p : ℕ) where
  /-- The program and what the compiler knows of it. -/
  program : Program p
  /-- `MainPlan.qCfg`: the interpreter's memory. -/
  cfg : QCfg
  /-- `MainPlan.quotient`: the generated parts. -/
  parts : QParts
  /-- `MainPlan.qHelpers`: the helpers their lines call. -/
  helpers : List PFn

/-- **The quotient, from the key, the memory map and the program.** `cs` is the constraint system,
    of degree `deg`; `W` are the addresses of the evaluations and challenges, `A` those of the
    regions and named words, `K` is the rest of the key's payload. `c` is
    `quotientProgram cs deg W`: an argument, because `K` has a hash that is computed from it
    (`certificateHash`). -/
def quotientParts {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords) (A : QuotientMap)
    (K : KeyWords) (c : Program p × List (Form × NExpr)) : Except CError (QuotientParts p) := do
  let (P, gs) := c
  let perm ← permPlan cs deg W
  let ls ← lookupPlans cs deg W
  let ts ← trashTerms cs W
  let cfg := interpCfg P A K
  checkMap cfg P.bytes.length (sizesOf P perm ls) A
  let parts := partsOf A (← identsOf P gs .inline) (← identsOf P gs .native) perm ls ts P.tails
  .ok { program := P, cfg, parts, helpers := helpersOf (QParts.lines parts P.natives) }

/-- **The quotient's part of the main block**, or an error when the interpreter does not have an
    instruction of the program. -/
def QuotientParts.block {p : ℕ} (q : QuotientParts p) : Except CError QuotientBlock := do
  .ok { helpers := q.helpers, cfg := q.cfg, parts := q.parts, prog := ← baseProg q.program.code }

end Midfall.Gen.Quotient
