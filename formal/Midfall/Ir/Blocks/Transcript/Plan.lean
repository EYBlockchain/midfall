import Midfall.Ir.Blocks.Regions

/-!
# Midfall.Ir.Blocks.Transcript.Plan: the data the transcript segment depends on

## Purpose
The plan record of the transcript segment (the deployed contract's "Transcript: VK digest +
instances + proof" up to the parser's final checks): what varies with the circuit and with the
memory and calldata layout, and nothing else. It holds counts, flags and addresses only, never
Yul text: every printed line comes from a builder (`Midfall.Ir.Blocks.Transcript.Segment`). Each
field names the Rust render-model field it stands for. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `UserPhase`: one user phase (advice count, challenge count, first challenge slot).
* `TranscriptPlan`: the record.
* Derived quantities, as the Rust layout derives them: `numLookups`, `numUserChallenges`, the
  commitment bases (`lookupMBase`, `permZBase`, `lookupHelperBase`, `lookupZBase`,
  `trashcanBase`, `quotientBase`), the challenge addresses (`chAt`), and the proof's byte length
  (`proofLen`).

## Main statements
None (definitions only). The text test checks `proofCptr + proofLen = numInstanceCptr` for the
Nightfall record.

## Proof strategy
Not applicable.

## Assumptions
The constant names printed by the segment (`THETA_MPTR`, `LOOKUP_M_COMMS_MPTR_BASE`, …) are
fixed by the template and are not fields. The two widths `g1_bytes = 128` and `word_bytes = 32`
(`TemplateConstants`, `render/models.rs:29-33`) are EIP-2537 and EVM constants, not fields: the
builders use them as numbers, and the proofs about the G1 loop depend on them.

## References
Rust render model `proofs/solidity-verifier/src/lowering/render/models.rs` (struct
`Halo2Verifier`, lines 419–530; `UserPhase`, lines 355–365), the proof calldata layout
`src/lowering/abi/proof.rs` (lines 13–90), the memory layout `src/lowering/layout/memory.rs`
(lines 417–482, 680–756), the user-phase list `src/lowering/artifacts.rs:122-133`; template
`templates/partials/verifier/TranscriptProofParser.yul`.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- One user phase, as `UserPhase` (`render/models.rs:358-365`) has it. -/
structure UserPhase where
  /-- The number of advice commitments of the phase; Rust `advice_bytes`
      (`render/models.rs:360`) is `128` times it (`artifacts.rs:127`). -/
  adviceCount : Nat
  /-- Rust `num_challenges` (`render/models.rs:361`): the user challenges squeezed after the
      phase's advice. -/
  numChallenges : Nat
  /-- Rust `challenge_offset` (`render/models.rs:364`): the word of the phase's first challenge
      under `CHALLENGE_MPTR`. -/
  challengeOffset : Nat
  deriving Repr

/-- **The plan record of the transcript segment.** -/
structure TranscriptPlan where
  /-- Rust `num_instances` (`render/models.rs:438`): the public-instance count, printed in
      decimal and, times 32, with the `hex` filter. -/
  numInstances : Nat
  /-- Rust `user_phases` (`render/models.rs:464`), in order. -/
  userPhases : List UserPhase
  /-- The helper count of each lookup, in order: Rust
      `codegen_layout.proof.lookups[i].helpers.item_count` (`abi/proof.rs:47-48`, filled from
      `lookup_chunks` at `abi/proof.rs:166-190`). Its length is the lookup count. -/
  lookupHelpers : List Nat
  /-- Rust `num_permutation_zs` (`render/models.rs:467`). -/
  numPermutationZs : Nat
  /-- Rust `num_trashcans` (`render/models.rs:469`). -/
  numTrashcans : Nat
  /-- Rust `num_quotients` (`render/models.rs:470`): the quotient limb commitments. -/
  numQuotients : Nat
  /-- Rust `num_evals` (`render/models.rs:471`): the proof evaluations. -/
  numEvals : Nat
  /-- Rust `codegen_layout.proof.q_evals.item_count` (`abi/proof.rs:75`, `num_point_sets` at
      `abi/proof.rs:221`): one `q_eval` per point set. -/
  numPointSets : Nat
  /-- Rust `truncated_challenges` (`render/models.rs:517`): mask `x3` to 128 bits. -/
  truncatedChallenges : Bool
  /-- Rust `memory.transcript_mptr` (`layout/memory.rs:427`): `TRANSCRIPT_MPTR`. -/
  transcriptMptr : Nat
  /-- Rust `memory.vk_mptr + vk_header.vk_digest` (`Constants.sol:55`): `VK_DIGEST_MPTR`. -/
  vkDigestMptr : Nat
  /-- Rust `instance_cptr` (`render/models.rs:460`): `INSTANCE_CPTR`. -/
  instanceCptr : Nat
  /-- Rust `num_instance_cptr` (`render/models.rs:457`): `NUM_INSTANCE_CPTR`. -/
  numInstanceCptr : Nat
  /-- Rust `proof_cptr` (`render/models.rs:448`): `PROOF_CPTR`. -/
  proofCptr : Nat
  /-- Rust `challenge_mptr` (`render/models.rs:446`): `CHALLENGE_MPTR`. -/
  challengeMptr : Nat
  /-- Rust `theta_mptr` (`render/models.rs:447`): `THETA_MPTR`; the other named challenges
      follow it word by word (`ThetaSlot`, `layout/mod.rs:489-510`). -/
  thetaMptr : Nat
  /-- Rust `comms_mptr_base` (`render/models.rs:476`): `ADVICE_COMMS_MPTR_BASE`; the other
      commitment bases follow it (`layout/memory.rs:747-756`). -/
  commsMptrBase : Nat
  /-- Rust `reversed_evals_mptr` (`render/models.rs:481`): `REVERSED_EVALS_MPTR`. -/
  reversedEvalsMptr : Nat
  /-- Rust `memory.f_com_mptr` (`layout/memory.rs:451`): `F_COM_MPTR`. -/
  fComMptr : Nat
  /-- Rust `memory.pi_mptr` (`layout/memory.rs:452`): `PI_MPTR`. -/
  piMptr : Nat
  /-- Rust `memory.q_eval_cptr_mptr` (`layout/memory.rs:472`): `Q_EVAL_CPTR_MPTR`. -/
  qEvalCptrMptr : Nat
  deriving Repr

namespace TranscriptPlan

variable (p : TranscriptPlan)

/-- Rust `num_lookups` (`render/models.rs:466`), here the length of `lookupHelpers`. -/
def numLookups : Nat := p.lookupHelpers.length

/-- The advice commitments of all phases (Rust `total_advices`, `layout/memory.rs:686`). -/
def totalAdvices : Nat := (p.userPhases.map UserPhase.adviceCount).sum

/-- The helper commitments of all lookups (Rust `lookup_helper_chunks_total`). -/
def totalHelpers : Nat := p.lookupHelpers.sum

/-- Rust `num_user_challenges` (`render/models.rs:465`). -/
def numUserChallenges : Nat := (p.userPhases.map UserPhase.numChallenges).sum

/-- `LOOKUP_M_COMMS_MPTR_BASE` (`layout/memory.rs:748`). -/
def lookupMBase : Nat := p.commsMptrBase + 128 * p.totalAdvices
/-- `PERM_Z_COMMS_MPTR_BASE` (`layout/memory.rs:749`). -/
def permZBase : Nat := p.lookupMBase + 128 * p.numLookups
/-- `LOOKUP_HELPER_COMMS_MPTR_BASE` (`layout/memory.rs:750-751`). -/
def lookupHelperBase : Nat := p.permZBase + 128 * p.numPermutationZs
/-- `LOOKUP_Z_COMMS_MPTR_BASE` (`layout/memory.rs:752-753`). -/
def lookupZBase : Nat := p.lookupHelperBase + 128 * p.totalHelpers
/-- `TRASHCAN_COMMS_MPTR_BASE` (`layout/memory.rs:754`). -/
def trashcanBase : Nat := p.lookupZBase + 128 * p.numLookups
/-- `QUOTIENT_LIMB_COMMS_MPTR_BASE` (`layout/memory.rs:755-756`). -/
def quotientBase : Nat := p.trashcanBase + 128 * p.numTrashcans

/-- The word of the region `data` at the address `a` (`Midfall.Ir.Blocks.Regions`). -/
def dIx (a : Nat) : Nat := dataIx p.challengeMptr a

/-- The index under `CHALLENGE_MPTR` of the named challenge `k` words after `THETA_MPTR`
    (`ThetaSlot`: theta 0, beta 1, gamma 2, trash 3, y 4, x 5, x1 6, x2 7, x3 8, x4 9). An
    annotation: the word `data[i]` is at `CHALLENGE_MPTR + 32 i`. -/
def chIdx (k : Nat) : Nat := (p.thetaMptr - p.challengeMptr) / 32 + k

/-- The address of the named challenge `k` words after `THETA_MPTR`. -/
def chAt (k : Nat) : Nat := p.thetaMptr + 32 * k

/-- The proof's byte length, section by section as `ProofCalldataLayout::from_protocol` lays it
    out (`abi/proof.rs:121-224`): commitments, evaluations, `f_com`, `q_evals`, `pi`. -/
def proofLen : Nat :=
  128 * (p.totalAdvices + p.numLookups + p.numPermutationZs + p.totalHelpers + p.numLookups +
    p.numTrashcans + p.numQuotients) + 32 * p.numEvals + 128 + 32 * p.numPointSets + 128

end TranscriptPlan

end Midfall.Ir
