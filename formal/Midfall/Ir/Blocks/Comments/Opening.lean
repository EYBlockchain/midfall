import Midfall.Ir.Blocks.Comments.Helpers
import Midfall.Ir.Blocks.Opening.Plan

/-!
# Midfall.Ir.Blocks.Comments.Opening: the comments printed in the multi-open section

## Purpose
The comment lines that the builders of the multi-open section (`Midfall.Ir.Blocks.Opening.*`)
print, kept as data so that the builders read as code. Each definition is the list of lines
printed before one statement; its docstring says which and where it is in the deployed contract.
Most of these comments name a number of the schedule (a count, an index), so they are functions of
it. They are `abbrev`s, so that `simp` sees through them in the proofs about the printed text, as it
did when the lines were written in the builders. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `banner`, `subBlock`: the section and its sub-blocks.
* `rotations`, `x1Powers`: sub-blocks 1 and 2.
* `evalSet`, `evalSetRolled`: the sub-blocks of the point sets.
* `fEval`, `fEvalSet`: the evaluation of `f`.
* `finalMsm`, `pairingInputs`: the last two sub-blocks.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/Pcs.yul`;
`proofs/solidity-verifier/src/lowering/kzg/mod.rs`. The line numbers are those of the deployed
`Halo2VerifierFee12345B8.sol` (deployed lines 2785–3411).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Opening

/-- The section's banner, before its block; its first line is shifted by the include tag's four
    spaces (`Pcs.yul:1-10`; deployed lines 2785–2794). -/
abbrev banner : List Trivia :=
  [.shifted 4 bar, c' "PCS computation (multi-prepare emitter from Step 5).", c' "",
   c' "The Rust lowering stage has already expanded the KZG multi-open",
   c' "equation into a sequence of generated Yul sub-blocks. Those",
   c' "blocks populate:",
   c' "  - F_EVAL_MPTR / V_MPTR scalar batching values;",
   c' "  - FINAL_COM_MPTR for the fused commitment MSM;",
   c' "  - PAIRING_LHS_MPTR and PAIRING_RHS_MPTR for the final pairing.", c' bar]

/-- Before sub-block `n`, counted from 1 (`Pcs.yul:13-20`; deployed lines 2796–2798 for the first
    of the ten). -/
abbrev subBlock (n : Nat) : List Trivia :=
  [c' s!"Generated PCS sub-block {n}. These lines are",
   c' "emitted by the multi-prepare lowering pass and are kept",
   c' "grouped so gas checkpoints can attribute their cost."]

/-- Before `let x`, the first statement of sub-block 1; `n` is the number of distinct rotations
    (deployed line 2800). -/
abbrev rotations (n : Nat) : List Trivia :=
  [c' s!"{n} distinct rotation(s)"]

/-- Before `let x1`, the first statement of sub-block 2; `n` is the number of powers (deployed line
    2826). -/
abbrev x1Powers (n : Nat) : List Trivia :=
  [c' s!"pre-compute {n} x1 power(s)"]

/-- Before the first sum of point set `s`, whose `n` commitments are added without a loop (deployed
    lines 2901, 2915). -/
abbrev evalSet (s n : Nat) : List Trivia :=
  [c' s!"q_eval_set[{s}]: {n} commitment(s)"]

/-- Before the table of point set `s`, whose `m` commitments are added in a loop (deployed lines
    2841–2842, 2929–2930, 2985–2986). -/
abbrev evalSetRolled (s m : Nat) : List Trivia :=
  [c' s!"q_eval_set[{s}]: {m} commitment(s) (rolled, m>={rollThreshold})",
   c' "stage per-(commit, rotation) eval source addresses"]

/-- Before `let x2`, the first statement of the evaluation of `f`, over `n` point sets (deployed
    line 3023). -/
abbrev fEval (n : Nat) : List Trivia :=
  [c' s!"f_eval via Horner over {n} reversed set(s)"]

/-- Before the block of point set `s`, of `k` points, in the evaluation of `f` (deployed lines
    3032, 3076, 3120, 3149, 3178). -/
abbrev fEvalSet (s k : Nat) : List Trivia :=
  [c' s!"--- set {s} (cardinality {k}) ---"]

/-- Before the first statement of the final multiplication, of `n` terms (deployed lines
    3191–3192). -/
abbrev finalMsm (n : Nat) : List Trivia :=
  [c' "build final_com and v (KZG single-opening proof, fused MSM)",
   c' s!"final MSM input length from circuit/VK shape: {n} term(s)"]

/-- Before the copy of `pi` to `PAIRING_LHS_MPTR`, the first statement of the last sub-block
    (deployed lines 3385–3386). -/
abbrev pairingInputs : List Trivia :=
  [c' "Scale z*pi - vG before the final pairing check",
   c' "pairing inputs (LHS = pi; RHS = final_com - v*G + x3*pi)"]

end Midfall.Ir.Comments.Opening
