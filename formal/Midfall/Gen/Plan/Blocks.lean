import Midfall.Gen.Main
import Midfall.Gen.Shell
import Midfall.Gen.Plan.Opening
import Midfall.Gen.Plan.ProofLayout

/-!
# Midfall.Gen.Plan.Blocks: the plan of every block outside the quotient

## Purpose
The last step of the planner: from the lists of `ProtocolPlan` and the point sets to the records
that the block builders take. Every address comes from one `LayoutPlan`, and every number from one
place. Layer 3 (`Gen`) of SPEC §5.3.

The verifier's memory begins, after low scratch, with the key's payload, and the payload contains
the quotient's program. So every address after it depends on the program's length, and the planner
takes four sizes of the program as an argument (`QuotientSizes`). It takes nothing else that is not
in `GenInput`.

## Main definitions
* `QuotientSizes`: what the memory map needs to know of the quotient.
* `Plan`, `Plan.of`: the input with its lists, its point sets and these sizes; or a refusal.
* `Plan.addresses`, `Plan.layout`: the memory map, without and with the opening's scratch.
* `Plan.opening`, `Plan.fEval`, `Plan.transcript`, `Plan.lagrange`, `Plan.acc`, `Plan.pairing`,
  `Plan.lin`, `Plan.keyLoad`, `Plan.shell`: the records.
* `QuotientBlock`: the interpreter's part of it. `Plan.main`: the record of the whole main block,
  given its quotient part.
* `Plan.qLayout`, `Plan.sigmaPtrs`, `Plan.productPtrs`, `Plan.lookupPtrs`, `Plan.trashPtrs`: the
  addresses of the evaluations, for the quotient's own planner.

The key contract is in `Midfall.Gen.Plan.Key`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable. For later: all records are functions of a `Plan`, not fields of it, so two records
that need the same address have the same expression in them.

## Assumptions
None. The four sizes must be those of the program that is in the key; `Plan.keyPlan` tests two of
them, the other two are tested by the quotient's planner.

## Not covered
* The Rust generator tests that memory regions in use at the same time do not overlap
  (`self.map.validate()`, `layout/memory.rs:1022`). The planner has no such test. The last stage of
  the generator has one, and refuses a map that fails it (`MainMap.ok`, `Midfall.Gen.Assemble`).

## References
`proofs/solidity-verifier/src/lowering` at the pin `33281c58`: `artifacts.rs:115-330` (the render
model), `plan.rs:391-401`, `layout/memory.rs:555-939`, `kzg/mod.rs:631-785`,
`encoding/mod.rs:310-545`. `docs/SKELETON.md` §9.2.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Halo2 Midfall.Spec Midfall.Ir Midfall.Ir.Qvm

/-! ### The plan -/

/-- **What the memory map needs to know of the quotient.** -/
structure QuotientSizes where
  /-- The number of constants in the key's payload (`quotient_const_words`, `vk.rs:298`). -/
  consts : Nat
  /-- The length of the program in bytes, before it is filled up to whole words. -/
  len : Nat
  /-- The words of the table of powers of `y` (`Quotient.powerWords`). -/
  powers : Nat
  /-- The words of the interpreter's stack, or of the scratch of the native identities if that is
      more (`quotient_stack_words_for_build`, `quotient.rs:249-257`). In the direct quotient: all
      its scratch, the vectors and tables of the gates included. -/
  stack : Nat
  /-- The part of `stack` that the gates of the direct quotient use, at its start; the interpreter
      has none. -/
  gate : Nat := 0
  deriving DecidableEq, Repr

/-- The words of the program in the payload (`quotient_program_words`, `vk.rs:300`). -/
def QuotientSizes.programWords (q : QuotientSizes) : Nat := (q.len + 31) / 32

/-- **A key that the planner accepts**, with all that the blocks are computed from. -/
structure Plan where
  /-- The generator's input. -/
  input : GenInput
  /-- The lists read off the key. -/
  protocol : ProtocolPlan
  /-- The point sets of the opening argument. -/
  sets : List PointSet
  /-- The sizes of the quotient's program. -/
  quotient : QuotientSizes

/-- **The plan of an input, or why there is none.** Only the addresses depend on the sizes `q`; no
    refusal does. -/
def Plan.of (I : GenInput) (q : QuotientSizes) : Except PlanError Plan := do
  let protocol ← ProtocolPlan.of I
  let sets ← openingSets I protocol
  return { input := I, protocol, sets, quotient := q }

namespace Plan

variable (p : Plan)

/-! ### The memory map -/

/-- The number of public inputs. -/
def ni : Nat := p.input.config.numInstances

/-- The number of public inputs after the accumulator's own: the scalars of the fixed bases, none
    without an accumulator (`fixed_scalar_count`, `api.rs:198-213`). -/
def accTail : Nat :=
  match p.input.config.accumulator with
  | none => 0
  | some e => p.ni - (e.offset + accPayloadWords e.kind)

/-- **The memory map without the scratch of the opening block.** Its four sizes are 0 here. Only
    `LayoutPlan.smokeBytes` and `LayoutPlan.traceMptr` use them, so every other address is that of
    `Plan.layout`; the opening schedule is computed from these. -/
def addresses : LayoutPlan :=
  let P := p.protocol
  { mode := p.input.render.layout
    userAdvices := P.advicePhases.map List.length
    userChallenges := P.challengePhases.flatten.length
    lookupHelpers := P.helpers
    numPermutationZs := P.permSets
    numTrashcans := P.trash
    numQuotients := P.limbs
    numSimpleSelectors := P.selectors.length
    numEvals := P.evals.length
    numPointSets := p.sets.length
    numInstances := p.ni
    rotationLast := P.rotationLast
    payloadWords := vkHeaderWords + p.quotient.consts + p.quotient.programWords +
      4 * P.fixedColumns + 4 * P.permColumns
    quotientStateWords := 2 + p.quotient.powers
    quotientStackWords := p.quotient.stack
    quotientGateWords := p.quotient.gate
    qEvalSourceWords := 0
    qComTraceTerms := 0
    finalMsmTerms := 0
    accMsmTerms := if p.input.config.accumulator.isSome then p.accTail + 1 else 0 }

/-- The address of a fixed column's commitment, in the key's payload. -/
def fixedCom (c : Nat) : Nat :=
  p.addresses.fixedCommsBase p.protocol.fixedColumns p.protocol.permColumns + g1Bytes * c

/-- **The opening schedule**: the point sets with the addresses of their commitments and
    evaluations. -/
def opening : OpeningSchedule :=
  let m := p.addresses
  { sets := p.sets.map fun s =>
      { rots := s.rots
        coms := s.coms.map fun c =>
          { com := comRef m p.protocol c, evals := s.rots.map (evalRef m p.protocol c) } }
    numQuotients := p.protocol.limbs
    selectorComs := p.protocol.selectors.map p.fixedCom
    truncated := p.input.render.truncatedChallenges
    lowMptr := m.low
    vkMptr := m.vkMptr
    challengeMptr := m.challengeMptr
    thetaMptr := m.thetaMptr
    limbMptr := m.quotientLimbBase
    selMptr := m.selectorAccMptr }

/-- **The memory map**, with the sizes of the opening block's scratch: the longest table of
    evaluation addresses, the largest set commitment, and the final multiplication
    (`memory_requirements`, `kzg/mod.rs:741-785`). -/
def layout : LayoutPlan :=
  let S := p.opening
  { p.addresses with
    qEvalSourceWords := (S.tabs.map (·.2.length)).foldl max 0
    qComTraceTerms := (S.sets.map fun s => (s.coms.map (S.comTerms ·.com)).sum).foldl max 0
    finalMsmTerms := S.msmTerms }

/-- The address of `scalar_inv`'s frame, 8 words below the payload (`scalar_inv_scratch_mptr`,
    `layout/memory.rs:437`). -/
def invFrame : Nat := p.layout.vkMptr - 8 * 32

/-! ### The sections of the main block -/

/-- The phases of the transcript: the sizes of the phases, and for each the number of challenges
    before it, from `n` on (`user_phases`, `artifacts.rs:122-133`). -/
def phasesFrom : Nat → List (Nat × Nat) → List UserPhase
  | _, [] => []
  | n, (a, c) :: ps =>
      { adviceCount := a, numChallenges := c, challengeOffset := n } :: phasesFrom (n + c) ps

/-- **The transcript.** -/
def transcript : TranscriptPlan :=
  let m := p.layout
  { numInstances := p.ni
    userPhases := phasesFrom 0 ((p.protocol.advicePhases.map List.length).zip
      (p.protocol.challengePhases.map List.length))
    lookupHelpers := m.lookupHelpers
    numPermutationZs := m.numPermutationZs
    numTrashcans := m.numTrashcans
    numQuotients := m.numQuotients
    numEvals := m.numEvals
    numPointSets := m.numPointSets
    truncatedChallenges := p.input.render.truncatedChallenges
    transcriptMptr := m.low
    vkDigestMptr := m.vkSlot .digest
    instanceCptr := m.instanceCptr
    numInstanceCptr := m.numInstanceCptr
    proofCptr := proofCptr
    challengeMptr := m.challengeMptr
    thetaMptr := m.thetaMptr
    commsMptrBase := m.commsBase
    reversedEvalsMptr := m.evalsMptr
    fComMptr := m.slot .fCom
    piMptr := m.slot .pi
    qEvalCptrMptr := m.window .qEvalCptr }

/-- **The Lagrange evaluations** and the evaluation of the public inputs. -/
def lagrange : LagrangePlan :=
  let m := p.layout
  { k := p.protocol.k
    numInstances := p.ni
    numNegLagranges := m.rotationLast
    vkMptr := m.vkMptr
    challengeMptr := m.challengeMptr
    thetaMptr := m.thetaMptr
    instanceCptr := m.instanceCptr
    batchInvMptr := m.selectorAccMptr }

/-- The numbers below `n` in the order of their decimal digits, as text: 0, 1, 10, 11, 2. -/
def textOrder (n : Nat) : List Nat :=
  (List.range n).mergeSort fun a b => decide (toString a ≤ toString b)

/-- **The bases of the scalars after the accumulator**: for each, its address and whether the scalar
    is negated (`acc_fixed_bases`, `artifacts.rs:143-189`). They are `-G`, the fixed and the
    permutation commitments. Rust sorts them by their names, `-G`, `self_vk_fixed_com_{i}`,
    `self_vk_perm_com_{i}`, as text. -/
def accBases : List (Nat × Bool) :=
  if p.accTail = 0 then [] else
  [(p.layout.vkSlot .g1, true)] ++
  (textOrder p.protocol.fixedColumns).map (fun i => (p.fixedCom i, false)) ++
  (textOrder p.protocol.permColumns).map fun i =>
    (p.layout.permCommsBase p.protocol.permColumns + g1Bytes * i, false)

/-- **The public accumulator**, if there is one. Its multiplication has its input after the
    commitments, but not below `0x7000` (`ACC_MSM_MIN_SCRATCH_BYTES`,
    `layout/memory.rs:821-826`). -/
def acc : Option AccPlan :=
  let m := p.layout
  p.input.config.accumulator.map fun e =>
    { kind := match e.kind with
        | .pointAndScalar => .pointAndScalar
        | .pointPair => .pointPair
      offset := e.offset
      limbs := e.numLimbs
      limbBits := e.numLimbBits
      fixedBases := p.accBases
      scratchPtr := max m.selectorAccMptr 0x7000
      invMptr := m.selectorAccMptr
      instanceCptr := m.instanceCptr
      vkMptr := m.vkMptr
      challengeMptr := m.challengeMptr
      thetaMptr := m.thetaMptr }

/-- **The final pairing.** -/
def pairing : PairingPlan :=
  let m := p.layout
  { lowMptr := m.low
    framePtr := m.finalPairingStart
    batchPtr := m.pairingBatchStart
    vkMptr := m.vkMptr
    challengeMptr := m.challengeMptr
    thetaMptr := m.thetaMptr }

/-- **The linearization.** -/
def lin : LinPlan :=
  let m := p.layout
  { k := p.protocol.k
    dataBase := m.challengeMptr
    xMptr := m.slot .x
    quotMptr := m.slot .quotient }

/-- **The evaluation of `f`** in the opening block. -/
def fEval : FEvalPlan :=
  let m := p.layout
  let S := p.opening
  { dataA := m.challengeMptr
    x2A := m.slot .x2
    x3A := m.slot .x3
    qCptrA := m.window .qEvalCptr
    rotA := m.window .rotPoints
    evalsA := m.window .qEvalSet
    fEvalA := m.slot .fEval
    nRot := S.distinctRots.length
    sets := rotIndices S.distinctRots (S.sets.map (·.rots))
    siA := p.invFrame }

/-- **The key's check and load**, for the hashes of the key contract and of the certificate. Without
    an accumulator its numbers are 0 (`artifacts.rs:190-207`). -/
def keyLoad (codehash certHash : Nat) : VkLoadPlan :=
  let m := p.layout
  let acc := fun (f : AccumulatorEncoding → Nat) => (p.input.config.accumulator.map f).getD 0
  { vkA := m.vkMptr
    words := m.payloadWords
    codehash
    numInstances := p.ni
    k := p.protocol.k
    hasAcc := acc fun _ => 1
    accOffset := acc (·.offset)
    accLimbs := acc (·.numLimbs)
    accBits := acc (·.numLimbBits)
    certHash
    proofLen := m.proofLen
    proofLenC := proofCptr - 32
    numInstanceC := m.numInstanceCptr
    instanceC := m.instanceCptr }

/-- **The text around the main block**, with the quotient's constants. The name in the Rust template
    is `Halo2Verifier`. -/
def shell (codehash certHash : Nat) (quotientConsts : List SolConst)
    (name : String := "Halo2Verifier") : ShellPlan :=
  { name, layout := p.layout, pins := { vkCodehash := some codehash, certHash }, quotientConsts }

/-! ### The main block -/

/-- **The interpreter's part of the main block.** -/
structure _root_.Midfall.Gen.QuotientBlock where
  /-- The helper functions, in the template's order. -/
  helpers : List PFn
  /-- The interpreter's memory. -/
  cfg : QCfg
  /-- The interpreter's program. -/
  prog : List QInstr
  /-- The generated parts. -/
  parts : QParts

/-- The interpreter's part for the main block: the helpers right before the block. -/
def _root_.Midfall.Gen.QuotientBlock.section (q : QuotientBlock) : QuotientSection where
  intro := Comments.Quotient.helpers
  helpers := q.helpers
  glue := some bar
  code := quotientBlockPC q.cfg q.prog q.parts

/-- **The whole main block.** -/
def main (codehash certHash : Nat) (q : QuotientSection) : MainPlan :=
  { mode := p.input.render.layout
    siA := p.invFrame
    key := p.keyLoad codehash certHash
    acc := p.acc
    transcript := p.transcript
    lagrange := p.lagrange
    quotient := q
    lin := p.lin
    opening := p.opening
    fEval := p.fEval
    pairing := p.pairing }

/-! ### For the quotient's planner

The addresses of the evaluations and of the challenges. These are the only ones that a gate, the
permutation, a lookup or a trash argument reads; the regions are those of `Plan.layout`. -/

/-- The address of evaluation `i` of the proof. -/
def evalPtr (i : Nat) : Nat := p.addresses.evalsMptr + 32 * i

/-- **The address of the evaluation of a polynomial at a rotation**; none if the proof does not have
    it. A simple selector's column is not opened, so it has none. -/
def evalPtr? (s : CommitSlot) (rot : Int) : Option Nat := (p.protocol.evalIndex s rot).map p.evalPtr

/-- **The addresses that the gates read** (`Data`, `encoding/mod.rs:226-293`). The only memory token
    is that of the public inputs' evaluation. -/
def qLayout : Quotient.QLayout where
  fixed := fun c rot => p.evalPtr? (.fixed c) rot
  advice := fun c rot => p.evalPtr? (.advice 0 c) rot
  committed := fun c rot => p.evalPtr? (.instance_ 0 c) rot
  challenge := fun j => (p.protocol.challengePhases.flatten.idxOf? j).map fun i =>
    p.addresses.challengeMptr + 32 * i
  token := fun t => if t = Quotient.instanceEvalToken then p.addresses.slot .instanceEval else 0
  numCommitted := 1

/-- The address of an evaluation that every proof of the plan has. -/
def evalAt (s : CommitSlot) (rot : Int) : Nat := p.evalPtr (p.protocol.evals.idxOf (s, rot))

/-- The evaluation of each column of the permutation argument (`permutation_evals`). -/
def sigmaPtrs : List Nat := (List.range p.protocol.permColumns).map fun i => p.evalAt (.sigma i) 0

/-- For each permutation product, its evaluation at the row, at the next row, and, except for the
    last product, at the last usable row (`permutation_z_evals`). -/
def productPtrs : List (Nat × Nat × Option Nat) :=
  (List.range p.protocol.permSets).map fun i =>
    (p.evalAt (.permProduct 0 i) 0, p.evalAt (.permProduct 0 i) 1,
      p.evalPtr? (.permProduct 0 i) (-(p.protocol.rotationLast : Int)))

/-- For each lookup, the evaluations of its multiplicities, of its helpers, and of its running sum
    at the row and at the next one (`lookup_evals`). -/
def lookupPtrs : List (Nat × List Nat × Nat × Nat) :=
  p.protocol.helpers.mapIdx fun l n =>
    (p.evalAt (.lookupM 0 l) 0, (List.range n).map fun j => p.evalAt (.lookupHelper 0 l j) 0,
      p.evalAt (.lookupAcc 0 l) 0, p.evalAt (.lookupAcc 0 l) 1)

/-- The evaluation of each trash argument (`trashcan_evals`). -/
def trashPtrs : List Nat := (List.range p.protocol.trash).map fun i => p.evalAt (.trash 0 i) 0

end Plan

end Midfall.Gen
