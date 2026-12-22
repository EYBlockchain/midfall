import Midfall.Proofs.Algebra.Stages.Garbage.Writes
import Midfall.Proofs.Algebra.Stages.EarlyCode

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Early: the accumulator's check and the transcript return not

## Purpose
The accumulator's check, the transcript and the batching have no `return`. So an accepting run goes
through each of them, and the verdict is reached. `Late.lean` has the other sections. Layer: algebra
(SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `anyIx`: no condition on the words of `data` that are written.

## Main statements
* `acc_only`, `transcript_only`, `accBatch_only`: the three sections, for every plan;
  `transcript_retFree`: the second in the form that `sections_retFree` uses.

## Proof strategy
One lemma for each builder, computed by the tactic `only_in`. The transcript's phases and lookups
are recursions; their lemmas are inductions. The method and the order of the lemmas are those of
the count of precompile calls (`Proofs/Coverage/Sections/Quiet.lean`, `Sites.lean`).

## Assumptions
None: every plan, whatever its addresses.

## Not covered
Which words of `data` these sections write. For the transcript: `transcript_words`
(`TranscriptWords.lean`).

## References
`Ir/Blocks/Accumulator.lean`, `Ir/Blocks/Transcript/*.lean`, `Ir/Blocks/Pairing.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Ir

/-- No condition on the words of `data` that are written: only "no `return`" remains. -/
def anyIx : ℕ → Prop := fun _ => True

/-- Every word satisfies it. -/
theorem any_ix (i : ℕ) : anyIx i := trivial

/-- The same as a rule for `simp`. -/
@[simp] theorem anyIx_iff (i : ℕ) : anyIx i ↔ True := Iff.rfl

/-! ### The accumulator's check -/

/-- The copy of a named point. -/
theorem copyTo_only (g : G1Slot) (dst : PExpr) (r : RegionName) (i k f : ℕ) :
    OnlyIn anyIx (g.copyTo dst r i k f).toACode := by simp only [G1Slot.copyTo]; only_in

/-- The decoder of a coordinate. -/
theorem accCoord_only (kind : AccKind) (n : ℕ) : Only anyIx (accCoordPF kind n).body := by
  have h1 : Only anyIx (accPackingPF (coordWords n)).body := by simp only [accPackingPF]; only_in
  have h2 : Only anyIx (accShiftedPF kind n).body := by simp only [accShiftedPF]; only_in
  have h3 : Only anyIx accIsPm1PF.body := by simp only [accIsPm1PF]; only_in
  simp only [accCoordPF]
  only_in

/-- The decoder of a point. -/
theorem accPoint_only (kind : AccKind) (n i : ℕ) : Only anyIx (accPointPF kind n i).body := by
  have := accCoord_only kind n
  cases kind <;> simp only [accPointPF, accPointCorePC, accPointWordsPC] <;> only_in

/-- The load of one side of the accumulator. -/
theorem accLoad_only (P : AccPlan) (side : String) (slot : G1Slot) (src : String) :
    Only anyIx (accLoadPC P side slot src) := by
  have := accPoint_only P.kind P.limbs slot.ix
  simp only [accLoadPC]
  only_in

/-- The pairs of the fixed bases. -/
theorem accTails_only (P : AccPlan) : Only anyIx (accTailsPC P) := by
  simp only [accTailsPC, accTailPC, nextPairPC]
  only_in

/-- **The accumulator's validation has no `return`.** -/
theorem accValidate_only (P : AccPlan) (s : ℕ) : OnlyInL anyIx (accValidateI P s) := by
  have h1 : Only anyIx (accSetupPC P) := by
    have := accLoad_only P
    simp only [accSetupPC]
    cases P.kind <;> only_in
  have h2 : Only anyIx (accRhsPC P) := by
    have := accLoad_only P
    simp only [accRhsPC]
    cases P.kind <;> only_in
  have h3 : OnlyIn anyIx (accRhsPairPC P).toACode := by
    have := copyTo_only
    simp only [accRhsPairPC, nextPairPC]
    cases P.kind <;> only_in
  have h4 : OnlyIn anyIx (accLhsMsmPC P s).toACode := by
    have := copyTo_only
    simp only [accLhsMsmPC, flagCallIfPC]
    cases P.kind <;> only_in
  have h5 : Only anyIx (accRhsMsmPC P (s + 1)) := by simp only [accRhsMsmPC]; only_in
  have h6 := accTails_only P
  simp only [accValidateI, accValidatePF]
  only_in

/-- **The accumulator's check has no `return`**, with an accumulator or without. -/
theorem acc_only (p : Midfall.Gen.Plan) : OnlyInL anyIx (accC p) := by
  unfold accC
  cases p.acc with
  | none => simp only [toACodeL, OnlyInL]
  | some A =>
      have := accValidate_only A 0
      simp only [accPrecheckPC, requireSuccess]
      only_in

/-! ### The transcript -/

/-- `common_uncompressed_g1`. -/
theorem g1I_only (t : ℕ) : OnlyInL anyIx (g1I t) := by simp [g1I, OnlyInL, OnlyIn, rangeI]
/-- `common_word`. -/
theorem cwI_only (t : ℕ) : OnlyInL anyIx (cwI t) := by simp [cwI, OnlyInL, OnlyIn]
/-- `squeeze_to`. -/
theorem sqI_only (tm w : ℕ) (r : RegionName) (i : ℕ) : OnlyInL anyIx (squeezeI tm w r i) := by
  simp [squeezeI, OnlyInL, OnlyIn]
/-- `transcript_init`. -/
theorem tiI_only (tm : ℕ) : OnlyInL anyIx (tiI tm) := by simp [tiI, OnlyInL, OnlyIn]

/-- The read of one point. -/
theorem g1Read_only (pre note : List Trivia) (dst : PExpr) (wk : Option String) (r : RegionName)
    (t a : ℕ) : Only anyIx (g1ReadPC pre note dst wk r t a) := by
  have := g1I_only
  simp only [g1ReadPC]
  cases wk <;> only_in

/-- The loop that reads points. -/
theorem g1Loop_only (pre : List Trivia) (wk : String) (r : RegionName) (note : List Trivia)
    (n t0 a0 : ℕ) : OnlyIn anyIx (g1LoopPC pre wk r note n t0 a0).toACode := by
  have := g1Read_only
  simp only [g1LoopPC]
  only_in

/-- A squeeze. -/
theorem sqCall_only (a : PExpr) (tm w ic : ℕ) (rc : RegionName) :
    OnlyIn anyIx (sqCallPC a tm w ic rc).toACode := by
  have := sqI_only
  simp only [sqCallPC]
  only_in

/-- The loop that reads scalars. -/
theorem frLoop_only (chk : List Trivia) (spill : Bool) (n t0 e0 : ℕ) (ev : RegionName) :
    OnlyIn anyIx (frLoopPC chk spill n t0 e0 ev).toACode := by
  have := cwI_only
  simp only [frLoopPC, frBodyPC]
  cases spill <;> only_in

/-- The user phases, whatever their number and sizes. -/
theorem phases_only (p : TranscriptPlan) :
    ∀ (us : List UserPhase) (k tw a : ℕ), Only anyIx (phasesPC p k tw a us)
  | [], _, _, _ => only_nil
  | u :: us, k, tw, a => by
      have := phases_only p us
      have := g1Loop_only
      have := sqCall_only
      simp only [phasesPC, advLoopPC, userSqPC]
      only_in

/-- The lookups' reads. -/
theorem lookups_only : ∀ (ns : List ℕ) (i tw h z : ℕ), Only anyIx (lookupsPC i tw h z ns)
  | [], _, _, _, _ => only_nil
  | n :: ns, i, tw, h, z => by
      have := lookups_only ns
      have := g1Loop_only
      have := g1Read_only
      simp only [lookupsPC]
      only_in

/-- **The transcript has no `return`.** -/
theorem transcript_only (p : TranscriptPlan) : Only anyIx (transcriptPC p) := by
  have := phases_only p
  have := lookups_only
  have := g1Loop_only
  have := g1Read_only
  have := sqCall_only
  have := frLoop_only
  have := cwI_only
  have := tiI_only
  have := g1I_only
  simp only [transcriptPC, namedSqPC, headPC, idAbsorbPC, instBlockPC, proofCursorPC, x3MaskPC,
    closePC]
  only_in

/-- The same of the code itself, for `RetFreeL`. -/
theorem transcript_retFree (P : TranscriptPlan) : RetFreeL (toACodeL (transcriptPC P)) :=
  ((toACodeL_only _).2 (transcript_only P)).retFree

/-! ### The batching -/

/-- **The batching of the accumulator with the opening has no `return`.** -/
theorem accBatch_only (P : PairingPlan) (s : ℕ) : OnlyIn anyIx (accBatchPC P s).toACode := by
  have := copyTo_only
  simp only [accBatchPC, foldAccPC, flagCallIfPC]
  only_in

end Midfall.Proofs.Algebra.Stages
