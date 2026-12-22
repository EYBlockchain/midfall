# Trials of the design

The record of the trials of PLAN.md §7.1: what each set out to prove, the estimate written before
the work started, the measured cost, and what was learnt.

## T1. One compiler pass: gate expression to interpreter instructions

**Scope.** The lowering of a gate expression to the compiler's expression type, the constant table,
and the emission of the plain forms (`quotient-compiler-inventory.md` §10.2, files 1, 5 and 6
without `modarith7`), with the theorem that `Qvm.run` on the emitted instructions pushes the value
the Reference verifier's evaluator gives the expression.

### Estimate, written before any Lean (2026-12-22)

Non-blank lines without comments and docstrings, the unit of the inventory's table. "Inventory" is
the inventory's figure; "estimate" is the one the trial is held to (stop at twice its total).

| File | Inventory: definitions | Inventory: proof | Estimate: definitions | Estimate: proof |
| --- | --- | --- | --- | --- |
| 1, `Expr`: expression type, value, lowering | 120 | 180 | 120 | 180 |
| 5, `Consts`: the constant table | 90 | 180 | 50 | 90 |
| 6, `Emit`: plain forms only | 220 with `modarith7` | 550 with `modarith7` | 100 | 350 |
| **Total** | | | **270** | **620** |

- File 5 is estimated below the inventory because `peek` (predicting slots without inserting) is
  used only by the recognisers, which are outside the trial.
- File 6 includes what no file of the inventory lists: how to speak of a piece of a program under
  `Qvm.run`, which is defined on whole programs from the empty stack.
- The worked example is extra and is not counted against the estimate.
- **Stop line:** 1,780 lines in total.

### Measured (2026-12-22)

Same unit. The proof column holds everything under `Midfall/Proofs/Quotient/` but the example.

| File | Estimate: definitions | Measured: definitions | Estimate: proof | Measured: proof |
| --- | --- | --- | --- | --- |
| 1, `Expr` | 120 | 84 | 180 | 238 (`Lower` 175, `Selector` 63) |
| 5, `Consts` | 50 | 10 | 90 | 20 (in `Proofs/Quotient/Emit`) |
| 6, `Emit` | 100 | 71 | 350 | 344 (`Piece` 137, `Emit` 162, `Gate` 45) |
| **Total** | **270** | **165** | **620** | **602** |

The example (`Example.lean`, 132 lines) is not counted. 767 lines in total, against an estimate of
890 and a stop line of 1,780. Hours were not measured.

### Outcome

The theorem is proved (`gate_correct`, `gate_run`), with the axioms `propext`, `Classical.choice`
and `Quot.sound` only. No headline statement, instruction or interpreter meaning was changed.

**What was learnt**

1. *The form that composes is `Pushes`*: a piece of code pushes a word from every state, spills the
   old top, and changes nothing else. A whole-program statement about `Qvm.run` does not support an
   induction on expressions, because `Qvm.run` starts from the empty stack.
2. *Later recognisers can be put in front of the plain emitter* through `Emits` and
   `emitBin_correct`, which does not look at how the operands were emitted.
3. *The instruction set is too small for the corpus.* On the 147 gate polynomials that become
   bytecode in the 25 `cs.json` files, the plain path accepts 55. For 47 of these the bytes are
   Rust's; for 8 Rust uses a fused form. It refuses 92. With three more basic instructions,
   `push_const_u8` (0x09), `add_const_u8` (0x0c) and `mul` (0x07), it would need no other opcode for
   any of the 147. `fold_main` (0x0a) is needed as well, by the pass that folds.
4. *The Reference finds an evaluation by the query's number, the generator by column and rotation.*
   The lowering tests that the two agree and returns an error otherwise. The statement about memory
   (`EvalWords`) also needs the key's query lists to have no repetition, and no clause of the
   supported class says so today.

**Superseded (task Q4 of `docs/SKELETON.md` §9.4).** The full compiler has its own theorems:
`compile_correct` (all gates, folds and native calls), `compile_wf` and `compile_total`
(`Midfall/Proofs/Quotient/{Correct,Wf,Total}.lean`). So `Piece`, `PieceMore`, `Emit` and `Gate`,
with `gate_correct`, `gate_run` and the lemmas on `Pushes` over `Qvm.run`, are deleted. The better
form is an abstract machine (`Machine.lean`): a stack of field elements, the accumulators, and one
step per instruction. The trial's form speaks of `Qvm.run`, so every lemma about the compiler
carries words, the spilled top, stack slots and what is unchanged in memory. On the machine, code
that is appended is run afterwards, and a lemma about the compiler is an equation in the field. The
interpreter enters once, in one lemma with a case per instruction (`step_sim`), and `Qvm.wf` the
same way (`wfFrom_ok`). The idea of point 1 stays: `Pushes` is now a statement on the machine
(`Fuse.lean`). What moved over unchanged is the lowering (`Lower.lean`, `Selector.lean`).

## T2. One algebra block, the evaluation of `f`

**Statement aimed at.** For every list of non-empty point sets, the meaning of `fEvalPC`
(`Midfall/Ir/Blocks/Opening/FEval.lean`) ends normally with the representative of `fEval`'s value
at `F_EVAL_MPTR` when `fEval` returns a value, and rejects when `fEval` returns a fault.

### Estimate (2026-12-22, before any line of the proof)

| Step | Definitions | Proofs | What it is |
| --- | --- | --- | --- |
| 0. Names and local scopes | 15 | 100 | indexed names with different bases differ; rules for a block's own variables in front of the outer ones; unrolled blocks, forwards and backwards, with an invariant |
| 1. Code to field values | 40 | 270 | one lemma per part of a set's block, the set, the list of sets, the whole block |
| 2. Words to `ZMod r` | 10 | 75 | `mulmod`, `addmod`, `sub(r, ·)` on representatives; `scalar_inv` with the store it leaves |
| 3. Pure algebra | 25 | 220 | the Reference's interpolation evaluated at a point; its batched inversion; prefix products; the barycentric form; when the shared product is zero |
| 4. Link to `fEval` | 5 | 60 | the fold over the reversed list; the faults |
| Total | 95 | 725 | stop at 1,640 lines in all |

The builder (Part A) is not counted here.

### Measured (2026-12-22, after the last proof compiled)

| Step | Definitions | Proofs | Estimate (both) | Measured (both) | Where |
| --- | --- | --- | --- | --- | --- |
| 0. Names and local scopes | 10 | 173 | 115 | 183 | `Local.lean`, the names of the shared inversion in `Meaning/FEvalSet.lean` |
| 1. Code to field values | 29 | 435 | 310 | 464 | `Meaning/FEvalSet.lean`, `Meaning/FEval.lean` |
| 2. Words to `ZMod r` | 4 | 56 | 85 | 60 | `Field/Word.lean` |
| 3. Pure algebra | 9 | 230 | 245 | 239 | `Field/Interpolation.lean`, `Field/SetValue.lean` (first part) |
| 4. Link to `fEval` | 13 | 103 | 65 | 116 | `Field/SetValue.lean` (second part), the list lemmas and `fEval_ok_iff` in `Meaning/FEval.lean` |
| Total | 65 | 997 | 820 | 1,062 | 1.3 times the estimate; the stop was at 1,640 |

All paths are under `Midfall/Proofs/Algebra/`. With comments and docstrings the six files have about
1,770 lines.

**Reading.** The mathematics cost what was estimated. The excess is in the code steps (0 and 1): each
part of a set's block needs its invariant stated, and carrying facts about earlier variables past
later ones takes one line per variable family. Step 4 also grew because the statement "it fails
exactly when" (`fEval_ok_iff`, `fEval_reject_iff`) was added to the estimate's scope.

**What another algebra block does not pay again.** Steps 0 (without the 19 lines about this
block's names) and 2: about 225 lines. The Reference's interpolation and batched inversion
(`Field/Interpolation.lean`, 189 lines) serve only blocks whose Reference side calls them.

### Outcome

The theorem is proved (`fEval_sem`), with the axioms `propext`, `Classical.choice` and `Quot.sound`
only, for every list of non-empty point sets. No core definition and no headline statement changed.

**What was learnt**

1. *The question on `x3` is settled.* When `x3` is an opening point, or a point repeats, the Reference
   fails and the contract reverts inside `scalar_inv(0)`; the two conditions are the same
   (`fEval_ok_iff`, `fEval_reject_iff`). No fourth excluded event is needed.
2. *State what a block reads as "this word represents this field element"*, one field per thing read,
   and compute in the field directly. A recursion on words first, as SPEC §11 suggested, is not
   needed.
3. *Write the algebra as a file of its own* about functions `Nat → F`, before touching code.
4. *`scalar_inv` needs a statement with its store* (`si_field`): the older `si_inv_link` says nothing
   about memory afterwards and so does not compose.
