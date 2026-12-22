import Midfall.Gen.Plan.Protocol
import Midfall.Ir.Blocks.Opening.Plan

/-!
# Midfall.Gen.Plan.ProofLayout: where the parts of a proof are

## Purpose
`LayoutPlan` (`Midfall.Gen.MemoryMap`) gives the start of every region of memory, and the total
length of a proof. This file adds what it does not have: where each section of the proof starts in
the calldata, and where one given commitment or one given evaluation is, by its name. Layer 3
(`Gen`) of SPEC §5.3.

## Main definitions
* `LayoutPlan.limbsCptr`, `evalsCptr`, `fComCptr`, `qEvalsCptr`, `piCptr`: the sections of the proof
  in the calldata.
* `LayoutPlan.permCommsBase`, `LayoutPlan.fixedCommsBase`: the commitments of the key in memory.
* `comRef`: where a commitment is, in the form the opening block takes. `evalRef`: the same for an
  evaluation.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. `comRef` and `evalRef` are total: for a commitment or an evaluation that the proof does not
have, they give the address after the last one. The planner asks only for those of its own queries,
and the test `midfall-corpus --plan` checks that the proof has all of them.

## Not covered
The generated text has only the start and the end of the proof as numbers (`PROOF_CPTR`,
`NUM_INSTANCE_CPTR`): the parser moves a cursor. The offsets of the sections are for the statements
about it; the test compares them with the generator's section lengths.

## References
`proofs/solidity-verifier/src/lowering/abi/proof.rs` at the pin `33281c58`: 122-245
(`ProofCalldataLayout::from_protocol`); `src/lowering/encoding/mod.rs:310-545` (`Data::new`).
`docs/SKELETON.md` §5 (task P2).
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Halo2 Midfall.Ir

namespace LayoutPlan

variable (p : LayoutPlan)

/-! ### Sections in the calldata (`abi/proof.rs:197-243`) -/

/-- The first limb of the quotient's commitment, after all other commitments
    (`quotient_comm_cptr`). -/
def limbsCptr : Nat := proofCptr + g1Bytes * (p.commitmentG1s - p.numQuotients)
/-- The first evaluation (`eval_cptr`). -/
def evalsCptr : Nat := proofCptr + g1Bytes * p.commitmentG1s
/-- The commitment to `f` (`w_cptr`). -/
def fComCptr : Nat := p.evalsCptr + 32 * p.numEvals
/-- The first of the evaluations at `x3`, one for each point set (`q_eval_cptr`). -/
def qEvalsCptr : Nat := p.fComCptr + g1Bytes
/-- The proof of the last opening. The number of public inputs follows it. -/
def piCptr : Nat := p.qEvalsCptr + 32 * p.numPointSets

/-! ### Commitments of the key in memory (`encoding/mod.rs:319-333`) -/

/-- The first permutation commitment, for `n` of them: they are the end of the key's payload. -/
def permCommsBase (n : Nat) : Nat := p.challengeMptr - g1Bytes * n
/-- The first of `m` fixed commitments: they are before the `n` permutation commitments. -/
def fixedCommsBase (m n : Nat) : Nat := p.permCommsBase n - g1Bytes * m

end LayoutPlan

/-! ### One commitment, one evaluation -/

/-- **Where a commitment is** (`Data::new`, `encoding/mod.rs:362-404`). Those of the proof are in
    memory by kind, in the order of `LayoutPlan`'s bases; within a kind, an advice commitment is at
    the position of its column in the order of the phases. The committed instance is the point at
    infinity, and the linearized polynomial (`none`) has no commitment of its own. -/
def comRef (p : LayoutPlan) (P : ProtocolPlan) : Option CommitSlot → ComRef
  | some (.advice _ c) => .point (p.commsBase + g1Bytes * P.advicePhases.flatten.idxOf c)
  | some (.lookupM _ l) => .point (p.lookupMBase + g1Bytes * l)
  | some (.permProduct _ i) => .point (p.permZBase + g1Bytes * i)
  | some (.lookupHelper _ l j) =>
      .point (p.lookupHelperBase + g1Bytes * ((P.helpers.take l).sum + j))
  | some (.lookupAcc _ l) => .point (p.lookupZBase + g1Bytes * l)
  | some (.trash _ i) => .point (p.trashcanBase + g1Bytes * i)
  | some (.fixed c) => .point (p.fixedCommsBase P.fixedColumns P.permColumns + g1Bytes * c)
  | some (.sigma i) => .point (p.permCommsBase P.permColumns + g1Bytes * i)
  | some (.instance_ _ _) | some (.anon _) => .identity
  | none => .linearization

/-- **Where the evaluation of a polynomial at a rotation is** (`encoding/mod.rs:435-520`): the word
    of its position in the proof; the linearized polynomial's is computed by the contract. -/
def evalRef (p : LayoutPlan) (P : ProtocolPlan) : Option CommitSlot → Int → EvalRef
  | some s, rot => .proof (p.evalsMptr + 32 * P.evals.idxOf (s, rot))
  | none, _ => .linearization

end Midfall.Gen
