import Midfall.Ir.Blocks.Opening.EvalSets
import Midfall.Ir.Blocks.Opening.FinalMsm
import Midfall.Ir.Blocks.Opening.PairingInputs
import Midfall.Ir.Blocks.Opening.Rotations

/-!
# Midfall.Ir.Blocks.Opening.Segment: the multi-open section

## Purpose
The whole "PCS computation" block of the contract: its banner, and the sub-blocks in order, each in
braces of its own and under its three comment lines. The evaluation of `f` (the sub-block before the
last two) is a parameter, since it is built elsewhere (`Midfall.Ir.Blocks.Opening.FEval`). Layer 2
(`Ir`) of SPEC §5.3.

## Main definitions
* `subBlockPC n body`: sub-block `n`, for any body.
* `openingBodies`, `openingPC`: the bodies in order, and the section. They use `nf + 5` precompile
  call sites, from `site`: the `nf` of the evaluation of `f`, one for the last multi-scalar
  multiplication, four for the pairing's points.

`subBlockPC 3 body` prints

```
// Generated PCS sub-block 3. These lines are
// emitted by the multi-prepare lowering pass and are kept
// grouped so gas checkpoints can attribute their cost.
{
    body
}
```

The numbers follow from the number `n` of point sets: 1 the rotation points, 2 the powers of `x1`,
3 to `n + 2` the batched evaluations, `n + 3` the evaluation of `f`, `n + 4` the last multi-scalar
multiplication, `n + 5` the pairing's points.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
`OpeningSchedule.wf`.

## Not covered
* No point set: Rust then prints an empty section (`mod.rs:822-824`); `wf` excludes it.
* The gas checkpoints between the sub-blocks and the trace after the last one
  (`Pcs.yul:21-23`, `:27-39`): options that the first version of the certified generator excludes.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/Pcs.yul:1-25`; Rust
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:808-1773` (`computations`); deployed contract
lines 2785–3411. SPEC §8.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **Sub-block `n`** (counted from 1), with its comment (`Pcs.yul:13-20`). -/
def subBlockPC (n : Nat) (body : List PCode) : PCode :=
  .pre [c' s!"Generated PCS sub-block {n}. These lines are",
        c' "emitted by the multi-prepare lowering pass and are kept",
        c' "grouped so gas checkpoints can attribute their cost."] (.block body)

/-- The section's banner (`Pcs.yul:1-10`). Its first line is four spaces further in: the partial is
    included at that indentation (hazard H11 of `docs/generator-inventory.md`). -/
def openingBanner : List Trivia :=
  [.shifted 4 bar, c' "PCS computation (multi-prepare emitter from Step 5).", c' "",
   c' "The Rust lowering stage has already expanded the KZG multi-open",
   c' "equation into a sequence of generated Yul sub-blocks. Those",
   c' "blocks populate:",
   c' "  - F_EVAL_MPTR / V_MPTR scalar batching values;",
   c' "  - FINAL_COM_MPTR for the fused commitment MSM;",
   c' "  - PAIRING_LHS_MPTR and PAIRING_RHS_MPTR for the final pairing.", c' bar]

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- **The bodies of the sub-blocks, in order** (`computations`, `mod.rs:845-1772`). `fEval` is the
    body of the evaluation of `f`, which makes `nf` precompile calls. -/
def openingBodies (site nf : Nat) (fEval : List PCode) : List (List PCode) :=
  [S.rotationsPC, S.x1PowersPC] ++ (S.sets.zipIdx.map fun (P, s) => S.evalSetPC s P) ++
  [fEval, S.finalMsmPC (site + nf), S.pairingInputsPC (site + nf + 1)]

/-- **The multi-open section.** -/
def openingPC (site nf : Nat) (fEval : List PCode) : PCode :=
  .pre openingBanner (.block
    ((S.openingBodies site nf fEval).zipIdx.map fun (b, i) => subBlockPC (i + 1) b))

end OpeningSchedule

end Midfall.Ir
