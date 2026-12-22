import Midfall.Gen.Plan.Build
import Midfall.Proofs.Coverage.Text.FEval
import Midfall.Proofs.Coverage.Text.Opening
import Midfall.Proofs.Coverage.Text.Quotient

/-!
# Midfall.Proofs.Coverage.Text.Values: each named constant has the value that the records use

## Purpose
The builders print an address by the name of a constant, and take the address from their record. The
test compares it with the value that the contract declares. This file shows that they are equal for
every plan of the generator. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `transcriptAgree`, `openingAgree`, `fEvalAgree`, `quotientAgree`, `tokenOk`: the records have the
  memory map's addresses.
* `phases_of_plan`: each phase of the planner has its list of challenges.

## Proof strategy
The planner takes all addresses from one memory map, `Plan.layout`, so nearly all equations hold by
definition. The exception is the transcript: it has its own sum of the commitments, over the phases
paired with their challenges. Both sums agree because the two lists have the same length
(`sum_phases`).

## Assumptions
None beyond the hypotheses; `phases_of_plan` proves the one on the phases.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Gen/Plan/Blocks.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Halo2 Midfall.Spec

/-- The advices of the phases are all advices, if each phase has a list of challenges. -/
theorem sum_phases : ∀ (as cs : List Nat) (n : Nat), as.length = cs.length →
    ((Plan.phasesFrom n (as.zip cs)).map UserPhase.adviceCount).sum = as.sum
  | [], _, _, _ => rfl
  | a :: as, c :: cs, n, h => by
      simp only [List.zip_cons_cons, Plan.phasesFrom, List.map_cons, List.sum_cons,
        sum_phases as cs (n + c) (Nat.succ.inj h)]

variable {p : Plan}

/-- **The transcript's plan has the memory map's addresses.** -/
theorem transcriptAgree (h : p.protocol.advicePhases.length = p.protocol.challengePhases.length) :
    TranscriptAgree p.layout p.transcript := by
  have hs : p.transcript.totalAdvices = p.layout.totalAdvices :=
    sum_phases _ _ 0 (by simp only [List.length_map, h])
  have h1 : p.layout.lookupMBase = p.transcript.lookupMBase := by
    rw [TranscriptPlan.lookupMBase, hs]; rfl
  have h2 : p.layout.permZBase = p.transcript.permZBase := by
    rw [TranscriptPlan.permZBase, ← h1]; rfl
  have h3 : p.layout.lookupHelperBase = p.transcript.lookupHelperBase := by
    rw [TranscriptPlan.lookupHelperBase, ← h2]; rfl
  have h4 : p.layout.lookupZBase = p.transcript.lookupZBase := by
    rw [TranscriptPlan.lookupZBase, ← h3]; rfl
  have h5 : p.layout.trashcanBase = p.transcript.trashcanBase := by
    rw [TranscriptPlan.trashcanBase, ← h4]; rfl
  have h6 : p.layout.quotientLimbBase = p.transcript.quotientBase := by
    rw [TranscriptPlan.quotientBase, ← h5]; rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6⟩

/-- The opening's schedule has the memory map's addresses. -/
theorem openingAgree (p : Plan) : OpeningAgree p.layout p.opening := ⟨rfl, rfl, rfl, rfl⟩
/-- So has the plan of `f_eval`. -/
theorem fEvalAgree (p : Plan) : FEvalAgree p.layout p.fEval := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- So has the quotient's. -/
theorem quotientAgree (p : Plan) : QuotientAgree p.layout p.quotientMap where
  sel := rfl
  theta := rfl
  beta := rfl
  gamma := rfl
  x := rfl
  l0 := rfl
  lLast := rfl
  lBlind := rfl
  tau := rfl
  y := rfl
  yData := ⟨p.layout.userChallenges + ThetaSlot.word .y, by
    change p.layout.thetaMptr + _ = p.layout.challengeMptr + _
    rw [LayoutPlan.thetaMptr]; omega⟩
  quotEval := rfl
  fold := rfl

/-- The evaluation of the instance column is where its constant says. -/
theorem tokenOk {X : MoreConsts} (p : Plan) (code cert : Nat) :
    TokenOk (tab p.layout code cert X) p.qWords.toQLayout := by
  have h : p.qWords.token Quotient.instanceEvalToken = p.layout.slot .instanceEval := by
    simp only [Plan.qWords, Plan.qLayout, ite_true]; rfl
  simp only [TokenOk, h, nameLit, beq_self_eq_true]

/-- **What the planner's success says about the phases.** -/
theorem phases_of_plan {I : GenInput} {q : QuotientSizes} (h : Plan.of I q = .ok p) :
    p.protocol.advicePhases.length = p.protocol.challengePhases.length := by
  unfold Plan.of at h
  obtain ⟨P, h1, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  unfold ProtocolPlan.of at h1
  obtain ⟨_, -, h1⟩ := bind_ok h1
  obtain ⟨_, -, h1⟩ := bind_ok h1
  dsimp only at h1
  split at h1
  · cases h1
  cases h1
  simp only [ProtocolPlan.ofKey, List.length_map]
end Midfall.Proofs.Coverage.Text
