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

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Opening`; the code
refers to them by name.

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
* `subBlocks_toACode`: numbered sub-blocks with their comments dropped are one block per body.
* `openingPC_toACode`: the section with the decorations dropped is one block of these blocks. The
  check's proof (`Midfall.Proofs.Coverage.open_ok`) and the semantics' proof
  (`Midfall.Proofs.Algebra.Stages.openingC_eq`) both rewrite with it.

## Proof strategy
Induction on the list of bodies: the number of a sub-block is in its comment only, which goes.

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
  .pre (Comments.Opening.subBlock n) (.block body)

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- **The bodies of the sub-blocks, in order** (`computations`, `mod.rs:845-1772`). `fEval` is the
    body of the evaluation of `f`, which makes `nf` precompile calls. -/
def openingBodies (site nf : Nat) (fEval : List PCode) : List (List PCode) :=
  [S.rotationsPC, S.x1PowersPC] ++ (S.sets.zipIdx.map fun (P, s) => S.evalSetPC s P) ++
  [fEval, S.finalMsmPC (site + nf), S.pairingInputsPC (site + nf + 1)]

/-- **The multi-open section.** -/
def openingPC (site nf : Nat) (fEval : List PCode) : PCode :=
  .pre Comments.Opening.banner (.block
    ((S.openingBodies site nf fEval).zipIdx.map fun (b, i) => subBlockPC (i + 1) b))

end OpeningSchedule

/-- **Numbered sub-blocks, with their comments dropped**, are one block per body, whatever the
    first number `n`. -/
theorem subBlocks_toACode (l : List (List PCode)) (n : Nat) :
    toACodeL ((l.zipIdx n).map fun (b, i) => subBlockPC (i + 1) b) =
      l.map fun b => ACode.block (toACodeL b) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih => rw [List.zipIdx_cons, List.map_cons, toACodeL, ih]; rfl

/-- **The multi-open section with the decorations dropped**: one block, of one block per body of
    `openingBodies`, in order. -/
theorem OpeningSchedule.openingPC_toACode (S : OpeningSchedule) (site nf : Nat)
    (fEval : List PCode) : (S.openingPC site nf fEval).toACode =
      .block ((S.openingBodies site nf fEval).map fun b => ACode.block (toACodeL b)) := by
  rw [OpeningSchedule.openingPC, PCode.toACode, PCode.toACode, subBlocks_toACode]

end Midfall.Ir
