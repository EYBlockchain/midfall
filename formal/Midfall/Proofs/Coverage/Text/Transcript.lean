import Midfall.Proofs.Coverage.Text.Code

/-!
# Midfall.Proofs.Coverage.Text.Transcript: the transcript block passes the text test

## Purpose
The block that reads the proof can be printed and read back, for every list of phases and of
lookups. Layer: coverage (SPEC §3).

## Main definitions
* `TranscriptAgree`: the plan has the memory map's addresses.

## Main statements
* `okL_transcript`: the block passes the test.

## Proof strategy
Induction on the list of phases and on the list of lookups; the rest is `simp` with `text_ok`.

## Assumptions
`TranscriptAgree`, proved for the planner's record in `Midfall.Proofs.Coverage.Text.Values`.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-- What the transcript's plan has to agree on with the memory map. -/
structure TranscriptAgree (m : LayoutPlan) (p : TranscriptPlan) : Prop where
  low : m.low = p.transcriptMptr
  digest : m.vkSlot .digest = p.vkDigestMptr
  instance_ : m.instanceCptr = p.instanceCptr
  numInstance : m.numInstanceCptr = p.numInstanceCptr
  proof : proofCptr = p.proofCptr
  challenge : m.challengeMptr = p.challengeMptr
  theta : m.thetaMptr = p.thetaMptr
  comms : m.commsBase = p.commsMptrBase
  evals : m.evalsMptr = p.reversedEvalsMptr
  fCom : m.slot .fCom = p.fComMptr
  pi : m.slot .pi = p.piMptr
  qEvalCptr : m.window .qEvalCptr = p.qEvalCptrMptr
  lookupM : m.lookupMBase = p.lookupMBase
  permZ : m.permZBase = p.permZBase
  lookupHelper : m.lookupHelperBase = p.lookupHelperBase
  lookupZ : m.lookupZBase = p.lookupZBase
  trashcan : m.trashcanBase = p.trashcanBase
  quotient : m.quotientLimbBase = p.quotientBase

/-- Comments before the first statement of a list. -/
@[text_ok] theorem okL_withPre {T : Table} {cm : Bool} (t : List Trivia) (l : List PCode)
    (ht : t.all (triviaOk cm) = true) : okL T cm (withPre t l) = okL T cm l := by
  cases l <;> simp only [withPre, text_ok, ht]

/-- The phases of the user, by induction on their list. -/
theorem okL_phases {p : TranscriptPlan} (h : m.challengeMptr = p.challengeMptr) :
    ∀ (us : List UserPhase) (k tw a : Nat),
      okL (tab m code cert X) true (phasesPC p k tw a us) = true
  | [], _, _, _ => rfl
  | u :: us, k, tw, a => by
      simp only [phasesPC, okL_append, okL_cons, okL_phases h us, advLoopPC, g1LoopPC, g1ReadPC,
        phaseHdr, userSqPC, sqCallPC, text_ok, h]

/-- The helper commitments of the lookups, by induction on their list. -/
theorem okL_lookups : ∀ (ns : List Nat) (i tw h z : Nat),
    okL (tab m code cert X) true (lookupsPC i tw h z ns) = true
  | [], _, _, _, _ => rfl
  | n :: ns, i, tw, h, z => by
      simp only [lookupsPC, okL_cons, okL_lookups ns, g1LoopPC, g1ReadPC, text_ok]

/-- **The transcript block**, for every plan with the memory map's addresses. -/
theorem okL_transcript {p : TranscriptPlan} (A : TranscriptAgree m p) :
    okL (tab m code cert X) true (transcriptPC p) = true := by
  have hf := A.fCom
  have hp := A.pi
  simp only [LayoutPlan.slot, ThetaSlot.word, A.theta] at hf hp
  simp only [transcriptPC, headPC, idAbsorbPC, instBlockPC, proofCursorPC, namedSqPC, sqCallPC,
    g1LoopPC, g1ReadPC, frLoopPC, frBodyPC, x3MaskPC, closePC, bar, okL_phases A.challenge,
    okL_lookups, TranscriptPlan.chAt, LayoutPlan.slot, ThetaSlot.word, text_ok, hf, hp, A.digest,
    A.instance_, A.numInstance, A.proof, A.theta, A.comms, A.evals, A.qEvalCptr, A.lookupM, A.permZ,
    A.lookupHelper, A.lookupZ, A.trashcan, A.quotient, ite_self]
end Midfall.Proofs.Coverage.Text
