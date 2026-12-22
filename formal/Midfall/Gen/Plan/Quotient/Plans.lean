import Midfall.Gen.Plan.Quotient.Gate
import Midfall.Ir.Blocks.Quotient.Permutation
import Midfall.Ir.Blocks.Quotient.Lookup

/-!
# Midfall.Gen.Plan.Quotient.Plans: the permutation, the lookups and the trash arguments

## Purpose
The identities that are not gates are computed by three generated bodies, written by the builders
`permBodyPC`, `lookupBodyPC` and `trashPC` from a plan. This file computes the three plans from the
constraint system and the addresses of the evaluations. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `QWords`: where all the evaluations that the quotient reads are in memory.
* `frDelta`: δ, the generator of the cosets of the permutation argument.
* `permPlan`, `lookupPlans`, `trashTerms`: **the three plans**.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here. Each plan is a map over a list of the key.

## Assumptions
None. The lists of `QWords` must be in the order of the key's columns, sets and arguments; that is a
hypothesis of the theorems. Their lengths are tested here (`CError.words`).

## Not covered
A lookup of degree so high that no input fits in a chunk: Rust panics, here it is
`CError.lookupChunks`.

## References
`src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin `33281c58`: 1358-1534,
1542-1755, 1762-1806 (what the emitters read); `src/lowering/protocol/mod.rs`: 333-339 (the sets);
`src/lowering/encoding/mod.rs`: 226-293; `proofs/src/plonk/logup.rs`: 326-338. SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2

/-- **The addresses of the words the quotient reads**: those of the gates (`QLayout`) and those of
    the three other families (Rust `Data`, `encoding/mod.rs:226-293`). -/
structure QWords extends QLayout where
  /-- `permutation_evals`: for each column of the permutation argument, in the key's order. -/
  sigmas : List Nat
  /-- `permutation_z_evals`: for each set, its product at `x`, at `ωx`, and at `ω^last x` for all
      sets but the last. -/
  zs : List (Nat × Nat × Option Nat)
  /-- `lookup_evals`: for each lookup, the multiplicities, the helpers (one for each chunk), the
      accumulator at `x` and at `ωx`. -/
  lookups : List (Nat × List Nat × Nat × Nat)
  /-- `trashcan_evals`: for each trash argument. -/
  trash : List Nat

/-- **δ**, `7 ^ (2 ^ 32)` modulo the field's order: `ff`'s `PrimeField::DELTA`, the field's
    generator to the power of the largest power of two that divides the order minus one. -/
def frDelta : Nat := (List.range 32).foldl (fun a _ => a * a % frMod) 7

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- The kind of a column. -/
def colKind (c : Column) : ColKind :=
  match c.columnType with
  | .advice _ => .advice
  | .fixed => .fixed
  | .instance => .instance

/-- **The permutation plan**, for a constraint system of degree `deg`: a set has `deg - 2` columns
    (Rust `permutation_chunk_len`, `protocol/mod.rs:334`). The values of the columns are their
    evaluations at the current row. -/
def permPlan : Except CError PermPlan := do
  let cols := cs.permutation.columns.toList
  let chunk := deg - 2
  let vals ← cols.mapM fun c => liftQ (evalWord cs W.toQLayout (colKind c) c.index 0)
  if chunk = 0 then .error (.degree deg)
  if W.sigmas.length ≠ cols.length then .error (.words "permutation evaluation")
  if W.zs.length ≠ (cols.length + chunk - 1) / chunk then .error (.words "permutation product")
  .ok { vals, chunk, delta := frDelta, sigmas := W.sigmas.map .at
        zs := W.zs.map fun z => (.at z.1, .at z.2.1, z.2.2.map .at) }

/-- Expressions for the emitter, in order. -/
def lowerAll (es : Array (Expression (Fr p))) : Except CError (List NExpr) :=
  es.toList.mapM fun e => liftQ (lowerN cs W.toQLayout e)

/-- **The plan of lookup number `i`**, with its words `w`: its inputs cut into chunks as the
    verifier cuts them (`chunk_by_degree`), its table and its selector. -/
def lookupPlan (i : Nat) (l : LogupBatchedArgument (Fr p)) (w : Nat × List Nat × Nat × Nat) :
    Except CError LookupPlan := do
  let c ← match l.chunkByDegree deg with
    | .ok c => .ok c
    | .error _ => .error (.lookupChunks i)
  let chunks ← c.inputExpressionChunks.toList.mapM fun ins => ins.toList.mapM (lowerAll cs W)
  if w.2.1.length ≠ chunks.length then .error (.words "lookup helper")
  .ok { m := .at w.1, hs := w.2.1.map .at, z := .at w.2.2.1, zNext := .at w.2.2.2, chunks
        table := ← lowerAll cs W c.tableExpressions
        selector := ← liftQ (lowerN cs W.toQLayout c.selector) }

/-- **The plans of the lookups.** -/
def lookupPlans : Except CError (List LookupPlan) := do
  let ls := cs.lookups.toList
  if W.lookups.length ≠ ls.length then .error (.words "lookup")
  (ls.zip W.lookups).zipIdx.mapM fun x => lookupPlan cs deg W x.2 x.1.1 x.1.2

/-- **The lines of one trash argument**, whose evaluation is at `ev`: its constraints compressed by
    the trash challenge, then its selector, in one scope and with `q_pow5`
    (`structured_trash_loop_block`, `quotient.rs:1778-1795`). -/
def trashTerm (t : TrashArgument (Fr p)) (ev : Nat) : Except CError QTrash := do
  let es ← lowerAll cs W t.constraintExpressions
  let s ← liftQ (lowerN cs W.toQLayout t.selector)
  let comp := compress true "q_trash_tau" es none {}
  let sel := (s.eval true).emit comp.2
  .ok { steps := sel.2.lines, comp := comp.1, sel := sel.1, evalP := ev }

/-- **The lines of the trash arguments.** -/
def trashTerms : Except CError (List QTrash) := do
  let ts := cs.trashcans.toList
  if W.trash.length ≠ ts.length then .error (.words "trash evaluation")
  (ts.zip W.trash).mapM fun x => trashTerm cs W x.1 x.2

end

end Midfall.Gen.Quotient
