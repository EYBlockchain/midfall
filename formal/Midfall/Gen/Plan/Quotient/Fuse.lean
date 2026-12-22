import Midfall.Gen.Plan.Quotient.Instr
import Midfall.Gen.Plan.Quotient.Modarith
import Midfall.Reference.Exec.Accumulator

/-!
# Midfall.Gen.Plan.Quotient.Fuse: the code of an expression, with the fused instructions

## Purpose
The code of an expression pushes the expression's value on the interpreter's stack; an operand that
is a constant or a memory word is not pushed but combined with the top in place. Rust tries fused
instructions before this plain code, at every node of the tree. This file has the full emission
(Rust `emit_expr`): in this order, a fifth power, one `modarith7`, one limb block, one limb block
plus the rest, and then the plain code, in which a product that is added to something can still
become one instruction. Layer 3 (`Gen`) of SPEC §5.3; `docs/quotient-compiler-inventory.md` §10.2,
file 6.

## Main definitions
* `CEmitter`: what emits code: from the constant table to instructions and the new table.
* `seqC`, `oneC`: one piece of code after another; one instruction.
* `slot8`, `slotsAll`, `slotLin`: positions of constants in the table that fit one byte.
* `blockI`, `fusedI`: the instruction of a limb block, and `modarith7`.
* `Added`, `addedOf`, `Added.code`: a product that is added to the top.
* `QOp`, `leafC`, `binC`: the plain forms of sums and products.
* `emitC`: the emission. `emitFuel`: its bound.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here; the proofs are in `Midfall/Proofs/Quotient/Fuse.lean`. How the shape of the
definitions serves them:
* The table is the only state of Rust's `QuotientProgramBuilder` that decides what is emitted.
  Pieces are joined by `seqC` only, so the table is threaded in one place and "tables only grow" is
  one lemma.
* A fused form that does not get one-byte positions returns `none` with nothing changed. Rust
  predicts the positions first and inserts after; here both are the same computation, so there is
  no lemma "prediction = insertion".
* The recursion is on a bound `n`, not on the tree: after `splitBlock` the rest is a new tree. The
  proof is an induction on `n`, for all expressions; running out is an error, so nothing is claimed
  then.

## Assumptions
None.

## Example
For the gate `q · (a·(a·a) - b)` with `q` a simple selector, `a` at `0x4720`, `b` at `0x4780`:
`push_mem_u16 0x4720`, `mul_mem_u16 0x4720`, `mul_mem_u16 0x4720`, `push_mem_u16 0x4780`, `neg`,
`add`, `mul_const_u8 0`, with the table `[1]`. These are the bytes the Rust generator emits for the
second bytecode gate of the poseidon circuit (compared by `midfall-corpus --quotient`).

## Not covered
Nothing: all forms of Rust are here. `Program.lean` refuses the instructions that are not proved.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
1285-1564 (`emit_expr` and the fused forms), 1590-1744 (added products, `emit_binary_expr`,
`emit_acc_leaf`), 1799-1827 (`const_fits_u8_slot`, `peek_u8_const_slots`), 2574-2589
(`collect_product_leaves`), 2993-3010 (`modarith7_coeffs`). SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm
open Midfall.Halo2 (frWord)

/-- **An emitter**: from the constant table so far, the instructions and the table after them. The
    table is the only state of Rust's `QuotientProgramBuilder` that decides what is emitted. -/
abbrev CEmitter := List U256 → Except CError (List CInstr × List U256)

/-- One piece of code after another; the second starts with the table the first one leaves. -/
def seqC (e f : CEmitter) : CEmitter := fun T => do
  let (c, T) ← e T
  let (d, T) ← f T
  .ok (c ++ d, T)

/-- One instruction, which needs no new constant. -/
def oneC (i : CInstr) : CEmitter := fun T => .ok ([i], T)

/-! ### One-byte positions in the constant table -/

/-- The position of `w`, when it fits one byte; the table is extended if `w` is new. -/
def slot8 (T : List U256) (w : U256) : Option (Nat × List U256) :=
  match slot T w with
  | .ok (i, T) => if i ≤ 255 then some (i, T) else none
  | .error _ => none

/-- **The constants of a list of operands**, from left to right, with the table threaded through:
    `f` is the operand with positions in the place of its constants. None when one position does not
    fit: the caller then goes on with the old table (Rust `peek_u8_const_slots`,
    `vm/mod.rs:1809-1827`, then `const_slot` for each). -/
def slotsAll {α β : Type} (f : α → List U256 → Option (β × List U256)) :
    List α → List U256 → Option (List β × List U256)
  | [], T => some ([], T)
  | a :: as, T => do
      let (b, T) ← f a T
      let (bs, T) ← slotsAll f as T
      some (b :: bs, T)

section
variable {p : ℕ}

/-- A linear combination with positions in the place of the coefficients. The keys are addresses or
    pairs of addresses. -/
def slotLin {κ : Type} (ts : Lin p κ) (T : List U256) : Option (List (Nat × κ) × List U256) :=
  slotsAll (fun t T => (slot8 T (frWord t.1)).map fun s => ((s.1, t.2), s.2)) ts T

/-! ### Fused instructions -/

/-- **The instruction of one limb block** (Rust `emit_limb_shape`, `vm/mod.rs:1435-1485`). -/
def blockI (T : List U256) : Block p → Option (CInstr × List U256)
  | .lin ts => do
      let (xs, T) ← slotLin ts T
      some (.base (.lin7 xs), T)
  | .row l ts => do
      let (xs, T) ← slotLin ts T
      some (.row7 l xs, T)
  | .pair l r cs => do
      let (xs, T) ← slotsAll (fun c T => slot8 T (frWord c)) cs T
      some (.pair7 l r xs, T)

/-- The code of one limb block. An error when its constants do not get one-byte positions. -/
def blockC (b : Block p) : CEmitter := fun T => match blockI T b with
  | some (i, T) => .ok ([i], T)
  | none => .error .constSlot

/-- The constant of `modarith7`: no operand when it is zero. -/
def seedI (T : List U256) (c : Fr p) : Option (Option Nat × List U256) :=
  if c = 0 then some (none, T) else (slot8 T (frWord c)).map fun s => (some s.1, s.2)

/-- **`modarith7`** (Rust `emit_modarith7_shape`, `vm/mod.rs:1489-1564`). The positions are taken in
    the order of the operands: constant, linear blocks, rows, products of vectors, words,
    products. -/
def fusedI (T : List U256) (m : Fused p) : Option (CInstr × List U256) := do
  let (seed, T) ← seedI T m.seed
  let (lin, T) ← slotsAll slotLin m.lin T
  let (rows, T) ← slotsAll (fun r T => (slotLin r.2 T).map fun x => ((r.1, x.1), x.2)) m.rows T
  let (pairs, T) ← slotsAll (fun q T => (slotsAll (fun c T => slot8 T (frWord c)) q.2.2 T).map
    fun x => ((q.1, q.2.1, x.1), x.2)) m.pairs T
  let (mems, T) ← slotLin m.mems T
  let (prods, T) ← slotLin m.prods T
  some (.base (.modarith7 ⟨m.cond, seed, lin, rows, pairs, mems, prods⟩), T)

/-! ### A product that is added to the top -/

/-- **A product that one instruction can add to the top** (Rust `QuotientProductAdd`). -/
inductive Added (p : ℕ)
  /-- Two words and a constant. -/
  | prodConst (l r : Nat) (c : Fr p)
  /-- A word and a constant. -/
  | constMem (q : Nat) (c : Fr p)
  /-- Two words. -/
  | prod (l r : Nat)

/-- **The expression as an added product**, if it is one and its constant would now get a one-byte
    position: a product of constants and memory words, with one or two words and at most one
    constant, but not a single word alone (Rust `product_add_macro`, `vm/mod.rs:1610-1645`, on
    `collect_product_leaves`, 2574-2589). -/
def addedOf (T : List U256) (e : QExpr (Fr p)) : Option (Added p) :=
  match factors e with
  | some ⟨[c], [l, r], []⟩ => if (slot8 T (frWord c)).isSome then some (.prodConst l r c) else none
  | some ⟨[c], [q], []⟩ => if (slot8 T (frWord c)).isSome then some (.constMem q c) else none
  | some ⟨[], [l, r], []⟩ => some (.prod l r)
  | _ => none

/-- The code of an added product (Rust `emit_product_add`, `vm/mod.rs:1648-1671`). -/
def Added.code : Added p → CEmitter
  | .prodConst l r c => fun T => match slot8 T (frWord c) with
    | some (i, T) => .ok ([.addProdConst l r i], T)
    | none => .error .constSlot
  | .constMem q c => fun T => match slot8 T (frWord c) with
    | some (i, T) => .ok ([.base (.addConstMem q i)], T)
    | none => .error .constSlot
  | .prod l r => oneC (.base (.addProd l r))

/-! ### Plain code -/

/-- Push a memory word (Rust `vm/mod.rs:1304-1318` and `emit_mem_literal`, 1579-1587). -/
def pushMemC (m : QMem) : CEmitter := match m with
  | .lit q =>
      if q ≤ 65535 then oneC (.base (.pushMem q))
      else if q < 2 ^ 32 then oneC (.pushMemU32 q)
      else fun _ => .error (.address q)
  | .token t => oneC (.pushToken t)

/-- The two binary operations. -/
inductive QOp
  /-- Addition. -/
  | add
  /-- Multiplication. -/
  | mul
  deriving DecidableEq, Repr

/-- The instruction that replaces the two topmost words by their sum or product. -/
def QOp.instr : QOp → CInstr
  | .add => .base .add
  | .mul => .base .mul

/-- The instruction that combines the top with constant `c`, for a one-byte position or a longer
    one. -/
def QOp.constI (o : QOp) (c : Nat) : CInstr :=
  match o with
  | .add => if c ≤ 255 then .base (.addConstU8 c) else .addConst c
  | .mul => if c ≤ 255 then .base (.mulConstU8 c) else .mulConst c

/-- The instruction that combines the top with the word at a two-byte address. -/
def QOp.memI (o : QOp) (q : Nat) : CInstr :=
  match o with
  | .add => .base (.addMemU16 q)
  | .mul => .base (.mulMemU16 q)

/-- **Combine the top with an operand that needs no push**: a constant, or a memory word (Rust
    `quotient_leaf`, `vm/mod.rs:2561-2567`, and `emit_acc_leaf`, 1713-1744). None for any other
    operand. When a memory word has no two-byte address, it is pushed and combined, as
    `emit_binary_expr` does then. -/
def leafC (o : QOp) : QExpr (Fr p) → Option CEmitter
  | .const x => some fun T => do
      let (c, T) ← liftQ (slot T (frWord x))
      .ok ([o.constI c], T)
  | .mem (.lit q) => some <|
      if q ≤ 65535 then oneC (o.memI q) else seqC (pushMemC (.lit q)) (oneC o.instr)
  | .mem m => some (seqC (pushMemC m) (oneC o.instr))
  | _ => none

/-- **The code of a sum or product of `a` and `b`** (Rust `emit_binary_expr`,
    `vm/mod.rs:1679-1711`), from the emitters `ea`, `eb` of the two. When the right operand needs no
    push: the left one, then the right one in place; else when the left one needs none: the right
    one, then the left one in place; else both, then the stack operation. -/
def binC (o : QOp) (ea eb : CEmitter) (a b : QExpr (Fr p)) : CEmitter :=
  match leafC o b, leafC o a with
  | some l, _ => seqC ea l
  | none, some l => seqC eb l
  | none, none => seqC (seqC ea eb) (oneC o.instr)

/-! ### The emission -/

/-- **One fused instruction for the whole expression**: `modarith7`, else one limb block (Rust
    `try_emit_modarith7_shape`, `try_emit_limb_shape`, `vm/mod.rs:1381-1413`). A form whose
    constants do not get one-byte positions counts as not found. -/
def wholeI (T : List U256) (e : QExpr (Fr p)) : Option (CInstr × List U256) :=
  ((fuse e).bind (fusedI T)).or ((limbShape e).bind (blockI T))

/-- **One limb block and the rest**, if there is one and its constants would now get one-byte
    positions (Rust `try_emit_limb_decomposition`, `vm/mod.rs:1359-1373`). -/
def splitC (T : List U256) (e : QExpr (Fr p)) : Option (Block p × QExpr (Fr p)) :=
  (splitBlock e).filter fun s => (blockI T s.1).isSome

/-- **The code of an expression**, with fused instructions (Rust `emit_expr`,
    `vm/mod.rs:1285-1346`): it pushes the expression's value. The first argument bounds the depth
    of the recursion, see `emitFuel`. -/
def emitC : Nat → QExpr (Fr p) → CEmitter
  | 0, _ => fun _ => .error .fuel
  | n + 1, e => fun T =>
    match pow5Base e with
    | some b => seqC (emitC n b) (oneC .pow5) T
    | none =>
    match wholeI T e with
    | some (i, T) => .ok ([i], T)
    | none =>
    match splitC T e with
    | some (b, rest) => seqC (seqC (emitC n rest) (blockC b)) (oneC (.base .add)) T
    | none =>
    match e with
    | .const x => do
        let (c, T) ← liftQ (slot T (frWord x))
        .ok ([if c ≤ 255 then .base (.pushConstU8 c) else .pushConst c], T)
    | .mem m => pushMemC m T
    | .add a b =>
        match addedOf T b, addedOf T a with
        | some x, _ => seqC (emitC n a) x.code T
        | none, some x => seqC (emitC n b) x.code T
        | none, none => binC .add (emitC n a) (emitC n b) a b T
    | .mul a b => binC .mul (emitC n a) (emitC n b) a b T
    | .neg a => seqC (emitC n a) (oneC (.base .neg)) T

end

/-- The number of nodes. -/
def QExpr.size {F : Type} : QExpr F → Nat
  | .const _ | .mem _ => 1
  | .add a b | .mul a b => a.size + b.size + 1
  | .neg a => a.size + 1

/-- **The bound for `emitC`**: four times the number of nodes, plus four.

    Why it is enough (an argument, not a theorem; nothing depends on it, because running out is an
    error). Every step but `splitBlock` goes to a part of the tree. `splitBlock` replaces the tree
    by the sum of what is left of its terms, at least seven fewer; that sum is a chain, so the depth
    until a term is reached is at most the number of terms plus three. The terms are disjoint parts
    of the tree, and none of them is again a sum. -/
def emitFuel {F : Type} (e : QExpr F) : Nat := 4 * e.size + 4

end Midfall.Gen.Quotient
