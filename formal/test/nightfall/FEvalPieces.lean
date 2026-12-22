import Harness
import Midfall.Ir.Blocks.Opening.FEval

/-!
# FEvalPieces: the evaluation of `f` in the opening

## Purpose
The deployed lines 3019–3186 (the opening's sub-block 8, with the three comment lines before it),
printed by `Midfall.Ir.fEvalPC` and compared, and the check on the block.

## Main definitions
* `nightfallFEval`: the plan of the deployed contract.
* `flushLines`: the printer for a block whose inner blocks are not indented.
* `fEvalPieces`, `fEvalChecks`: the comparison and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. The three comment lines 3019–3021 are written here: they belong to the frame that
the package `pcs` prints around every sub-block.

## References
`test/nightfall/README.md`; Rust `src/lowering/kzg/mod.rs:1285-1511`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen

/-- **The deployed plan.** V l.n is line n of the verifier. The rotations are those of the points
    `x·ω^k` that lines 2797–2817 store: `-10`, `-1`, `0` and `1`; the sets are read from lines
    3032–3182. -/
def nightfallFEval : FEvalPlan where
  dataA := challengeMptr
  x2A := 0x6a80                        -- V l.101
  x3A := 0x6aa0                        -- V l.102
  qCptrA := 0x82c0                     -- V l.142
  rotA := 0x7020                       -- V l.132
  evalsA := 0x7bc0                     -- V l.138
  fEvalA := 0x6e60                     -- V l.125
  nRot := 4                            -- V l.3027–3030
  sets := rotIndices [-10, -1, 0, 1] [[0], [0, -1], [0, 1], [0, 1, -1], [0, 1, -10]]

/-- The lines of statements whose top-level blocks do not indent what is inside, as Rust pushes the
    lines of a set (`mod.rs:1352`). A decoration of the printed tree should say this; there is none
    (see the docstring of `Midfall.Ir.Blocks.Opening.FEval`, "Layout of the text"). -/
def flushLines (ind : Nat) : List Cst → List String
  | [] => []
  | .block b :: cs => [sp ind ++ "{"] ++ linesL ind b ++ [sp ind ++ "}"] ++ flushLines ind cs
  | c :: cs => c.lines ind ++ flushLines ind cs

/-- The sub-block as a list of statements, without its outer braces. -/
def fEvalBody : List Cst :=
  match toCstL [fEvalPC nightfallFEval 0] with
  | [.block b] => b
  | _ => []

/-- The comparison of this part. -/
def fEvalPieces (_ : Deployed) : Except String (List Piece) :=
  return [⟨"opening sub-block 8, f(x3)", 3019, 3186, "\n".intercalate (
    linesL 16 [.trivia (c' "Generated PCS sub-block 8. These lines are"),
      .trivia (c' "emitted by the multi-prepare lowering pass and are kept"),
      .trivia (c' "grouped so gas checkpoints can attribute their cost.")] ++
    [sp 16 ++ "{"] ++ linesL 20 fEvalBody ++ [sp 16 ++ "}"]), false⟩]

/-- The check runs: the block is accepted; it is rejected when one evaluation is annotated as the
    wrong word (the plan's region starts a word too early), and when a set names a rotation point
    that is not declared. -/
def fEvalChecks (_ : Deployed) : Except String (List CheckRun) :=
  let run := fun (tag : String) (P : FEvalPlan) (ok : Bool) =>
    ({ tag, fns := [siSig], start := segStart, code := [fEvalPC P 0], accept := ok } : CheckRun)
  return [run "sub-block 8" nightfallFEval true,
    run "sub-block 8, words annotated one off" { nightfallFEval with dataA := challengeMptr - 32 }
      false,
    run "sub-block 8, an undeclared point" { nightfallFEval with nRot := 3 } false,
    run "sub-block 8, an empty set" { nightfallFEval with sets := [[0], []] } false]

end Midfall.Nightfall
