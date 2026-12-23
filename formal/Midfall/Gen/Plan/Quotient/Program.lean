import Midfall.Gen.Plan.Quotient.Compact
import Midfall.Gen.Plan.Quotient.Fold
import Midfall.Gen.Plan.Quotient.Fuse
import Midfall.Gen.Plan.Quotient.Gate

/-!
# Midfall.Gen.Plan.Quotient.Program: the interpreter's program and its constant table

## Purpose
The last pass: from the key's constraint system and the addresses of the evaluations to the bytecode
that the verifier's interpreter runs, and the table of its constants. Layer 3 (`Gen`) of SPEC §5.3;
`docs/quotient-compiler-inventory.md` §10.2, file 8.

The identities are, in this order: one for each polynomial of each gate, those of the permutation
argument, of the lookups, and of the trash arguments. Three things can happen to a gate's identity:
it is computed by generated code before the interpreter starts (`Form.inline`), by generated code
that the interpreter calls (`Form.native`), or by bytecode. **Which one is an argument of
`compile`**, not a result: every choice gives a correct verifier, and the choice Rust makes depends
on the text of the generated code. The permutation and lookup identities are computed by one native
call each, the trash identities after the interpreter.

## Main definitions
* `Form`, `formsOf`: how a gate is evaluated.
* `GateId`, `gateIds`: the gate identities, lowered, with their targets.
* `Counts`, `countsOf`: the number of identities of each family.
* `identityC`, `gatesC`, `tailC`: the code of one identity, of all gates, of the other families.
* `Program`, `compile`, `Program.bytes`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here; the theorems are in `Midfall/Proofs/Quotient/`: the program computes the folds
(`compile_correct`), passes the interpreter's test (`compile_wf`), and exists (`compile_total`).
`gatesC` is a recursion over the list of gates with one case per form, and the proofs are by
induction on it: running the code of the remaining gates, from a state in which the accumulator and
the buckets hold the identities so far, adds the remaining ones; a native call's meaning is a
hypothesis. `compact` and the two checks at the end change nothing in the meaning.

## Assumptions
None. The layout `L` must give the addresses at which the verifier stores the evaluations; that is a
hypothesis of the theorems.

## Not covered
* The choice of the forms (Rust `native_gate_indices`, `quotient.rs:464-692`), which needs the text
  of the generated code: it is an argument here, and computed in
  `Midfall/Gen/Plan/Quotient/Choice.lean`.
* **Refused** (PLAN §3 decision 65), with `QError.opcode` and the opcode, because no circuit of the
  corpus and not Nightfall uses them: positions in the constant table above 255 (0x01, 0x0e, 0x0f),
  addresses above `0xffff` (0x02), memory symbols (0x03), a single `addProdConst` (0x12), a run of
  `addConstMem` (0x16), one row (0x1d), the products of two vectors (0x1e, and as a group of
  `modarith7`: `CError.pairGroup`), the fifth power (0x20), a mixed run (0x22).
* The scratch words that native calls need above the interpreter's stack (Rust
  `native_callback_scratch_words`, `quotient.rs:1335-1351`): `scratchWords`, in
  `Midfall/Gen/Plan/Quotient/Parts.lean`.

## References
`src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin `33281c58`: 361-461
(`quotient_program_plan`), 739-904 (`quotient_identity_parts`), 1901-1926
(`build_quotient_program_items`); `src/lowering/quotient_numerator/vm/mod.rs`: 1116-1228
(`identity_expr`, the native markers, `finish`); `src/lowering/protocol/mod.rs`: 334-346,
568-579 (the counts); `Midfall/Reference/Exec/Verifier.lean`, `partiallyEvaluateIdentities` (the
same order of the identities). SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm Midfall.Halo2

/-! ### Gates -/

/-- **How a gate's identity is evaluated.** -/
inductive Form
  /-- By generated code before the interpreter's loop. -/
  | inline
  /-- By generated code that the loop calls. -/
  | native
  /-- By bytecode. -/
  | bytecode
  deriving DecidableEq, Repr

/-- The number of gate identities computed before the loop (Rust
    `DEFAULT_HYBRID_QUOTIENT_INLINE_IDENTITIES`, `config.rs:12`; `quotient.rs:375`). -/
def inlineGates : Nat := 4

/-- **The forms of `n` gate identities**, from the numbers of the native ones: the first four are
    inline, also if they are listed as native (Rust `quotient.rs:375-403`, where the numbers count
    from the first gate after the inline ones). -/
def formsOf (n : Nat) (native : List Nat) : List Form :=
  (List.range n).map fun i =>
    if i < inlineGates then .inline else if native.contains i then .native else .bytecode

/-- **A gate identity**: where its value goes, and its expression over the verifier's memory. -/
structure GateId (p : ℕ) where
  /-- The accumulator or bucket. -/
  target : Target
  /-- The lowered polynomial. -/
  expr : QExpr (Fr p)

section
variable {p : ℕ}

/-- The identities of one gate: its polynomials in order, all with the gate's target. -/
def gateIdsOf (cs : ConstraintSystem (Fr p)) (L : QLayout) (g : Gate (Fr p)) :
    Except CError (List (GateId p)) := do
  let t ← targetOf (selectorCols cs) g
  g.polys.toList.mapM fun e => do
    let x ← liftQ (lower cs L e)
    .ok ⟨t, x⟩

/-- **The gate identities**, gate after gate (Rust `quotient.rs:752-812`). Every gate is lowered,
    whatever its form, so an error in an inline gate is an error here too. -/
def gateIds (cs : ConstraintSystem (Fr p)) (L : QLayout) : Except CError (List (GateId p)) := do
  let gs ← cs.gates.toList.mapM (gateIdsOf cs L)
  .ok gs.flatten

/-! ### The other families -/

/-- **The number of identities of the three other families.** -/
structure Counts where
  /-- The permutation argument. -/
  perm : Nat
  /-- The lookups. -/
  lookup : Nat
  /-- The trash arguments. -/
  trash : Nat
  deriving DecidableEq, Repr

/-- The number of permutation identities, for a constraint system of degree `deg` with `cols`
    columns in the permutation: with `s` sets of at most `deg - 2` columns, the first and the last
    product, `s - 1` links between sets, and one identity for each set; none without columns (Rust
    `protocol/mod.rs:334-339`, 568-572). -/
def permCount (deg cols : Nat) : Except CError Nat :=
  if deg ≤ 2 then .error (.degree deg)
  else if cols = 0 then .ok 0
  else
    let s := (cols + (deg - 2) - 1) / (deg - 2)
    .ok (2 + (s - 1) + s)

/-- The number of identities of lookup number `i`: two, and one for each chunk (Rust
    `protocol/mod.rs:341-345`, 573). -/
def lookupCount (deg i : Nat) (l : LogupBatchedArgument (Fr p)) : Except CError Nat :=
  match l.numChunks deg with
  | .ok n => .ok (n + 2)
  | .error _ => .error (.lookupChunks i)

/-- The counts of a key (Rust `QuotientIdentityPlan`). -/
def countsOf (cs : ConstraintSystem (Fr p)) (deg : Nat) : Except CError Counts := do
  let perm ← permCount deg cs.permutation.columns.size
  let ls ← cs.lookups.toList.zipIdx.mapM fun l => lookupCount deg l.2 l.1
  .ok ⟨perm, ls.sum, cs.trashcans.size⟩

/-- The number of identities that are not gates. All go to the main accumulator. -/
def Counts.total (c : Counts) : Nat := c.perm + c.lookup + c.trash

/-! ### Code -/

/-- **The code of one identity**: its value, then the instruction that consumes it (Rust
    `identity_expr`, `vm/mod.rs:1116-1132`). -/
def identityC (g : GateId p) (gap : Option Nat) : CEmitter :=
  seqC (emitC (emitFuel g.expr) g.expr) fun T => do
    let i ← foldI g.target gap
    .ok ([i], T)

/-- The call of native gate number `k`. -/
def nativeC (k : Nat) : CEmitter :=
  if 65535 < k then fun _ => .error (.nativeIndex k) else oneC (.base (.native (.ident k)))

/-- **The code of the gates**, in order: nothing for an inline one, a call for a native one, with
    the next number, starting from `k`; the code of the identity for the others (Rust
    `quotient.rs:388-403`, 1901-1926). -/
def gatesC : Nat → List (Form × GateId p × Option Nat) → CEmitter
  | _, [] => fun T => .ok ([], T)
  | k, (.inline, _, _) :: gs => gatesC k gs
  | k, (.native, _, _) :: gs => seqC (nativeC k) (gatesC (k + 1) gs)
  | k, (.bytecode, g, gap) :: gs => seqC (identityC g gap) (gatesC k gs)

/-- The calls for the permutation and lookup identities, each if there are any (Rust
    `quotient.rs:404-413`). The trash identities are computed after the loop. -/
def tailC (c : Counts) : List CInstr :=
  (if c.perm = 0 then [] else [.base (.native .perm)]) ++
    (if c.lookup = 0 then [] else [.base (.native .lookup)])

/-! ### Checks at the end -/

/-- An inline gate comes before every other one. -/
def inlineFirst (fs : List Form) : Bool := (fs.dropWhile (· == .inline)).all (· != .inline)

/-! ### The program -/

/-- **What the compiler gives to the rest of the generator** (Rust `QuotientProgramBuild` and
    `SelectorFoldPlan`). -/
structure Program (p : ℕ) where
  /-- The instructions, with runs compacted. -/
  code : List CInstr
  /-- The constant table, in the order of first use. -/
  consts : List U256
  /-- The gate identities, in order: the native and inline code is generated from them. -/
  gates : List (GateId p)
  /-- For each identity of all families, its gap; none for the main accumulator. -/
  gaps : List (Option Nat)
  /-- For each bucket, its tail. -/
  tails : List Nat
  /-- The largest power of `y` needed. -/
  maxPower : Nat
  /-- The number of native gates. -/
  natives : Nat
  /-- The largest number of words on the stack, the one in the top register included. -/
  maxStack : Nat

/-- **The compiler**: from a constraint system of degree `deg`, the addresses `L`, and the form of
    each gate identity (Rust `quotient_program_plan` with the choice as an argument, then
    `build_quotient_program_items` and `finish`). -/
def compile (cs : ConstraintSystem (Fr p)) (deg : Nat) (L : QLayout) (forms : List Form) :
    Except CError (Program p) := do
  let gates ← gateIds cs L
  let counts ← countsOf cs deg
  if gates.length ≠ forms.length then .error (.formCount gates.length forms.length)
  if !inlineFirst forms then .error .inlineOrder
  let targets := gates.map (·.target) ++ List.replicate counts.total .main
  let gs := gaps (fun _ => none) 0 targets
  let tl := tails (selectorCols cs).length targets
  let (code, consts) ← gatesC 0 (forms.zip (gates.zip gs)) []
  let code ← compact (code ++ tailC counts)
  if let some e := code.findSome? refusal then .error e
  let depth ← maxDepth 0 0 0 code
  .ok { code, consts, gates, gaps := gs, tails := tl, maxPower := maxPower gs tl
        natives := forms.count .native, maxStack := depth }

end

/-- The bytes of the program, before they are padded to whole words (Rust `bytes`). -/
def Program.bytes {p : ℕ} (P : Program p) : List UInt8 := encodeC P.code

end Midfall.Gen.Quotient
