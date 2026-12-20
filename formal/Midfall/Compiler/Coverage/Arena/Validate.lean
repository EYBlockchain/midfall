import Midfall.Compiler.Coverage.Arena.Slice

/-! The verifier-specific low-memory and capacity checks follow from the region proof and physical addresses. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

variable {x y : MemoryRegion} {xs ys : List MemoryRegion}
  {lo hi mid i j n k : Nat} {m : VerifierMemoryLayout}

structure Fixed (m : VerifierMemoryLayout) : Prop where
  constructor_ : m.constructorSmokeScratchMptr = lowMemoryScratchStart
  transcript : m.transcriptMptr = transcriptBufferStart
  pcs : m.pcsPairingScratchMptr = pcsPairingScratchStart
  verifier : m.verifierReturnMptr = verifierReturnBufferStart
  quotient : m.quotientReturnMptr = quotientReturnBufferStart
  batch : m.accumulatorPairingBatchMptr = accumulatorPairingBatchPtr
  final : m.finalPairingScratchMptr = finalPairingScratchStart
  inverse : m.scalarInvScratchMptr = (ptrValue m.vkMptr).asUsizeNat - modexpScratchBytes

theorem visit {α S ε : Type} {xs : List α} {st : S}
    {step : α → S → Except ε (ForInStep S)}
    (h : ∀ a ∈ xs, step a st = .ok (.yield st)) :
    forIn xs st step = .ok st := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons,h a (by simp)]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem validation (hf : Fixed m) (hm : Slice 4096 hi m.map.regions)
    (hr : m.pcs.rotPointsWords ≤ m.thetaWindows.rotPointsCapWords)
    (hx : m.pcs.x1PowersWords ≤ m.thetaWindows.x1PowersCapWords)
    (hc : m.pcs.qComWords = 0)
    (he : m.pcs.qEvalSetWords ≤ m.thetaWindows.qEvalSetCapWords) :
    m.validate = .ok () ∧ m.map.wellFormedBool = true := by
  refine ⟨?_,hm.valid.2⟩
  unfold VerifierMemoryLayout.validate
  simp only [hf.constructor_,hf.transcript,hf.pcs,hf.verifier,hf.quotient,hf.batch,hf.final,
    hf.inverse,bne_self_eq_false,Bool.false_eq_true,ite_false,hc,
    not_lt_of_ge hr,not_lt_of_ge hx,not_lt_of_ge he,Nat.not_lt_zero]
  refine Runs.bind.mpr ⟨_,rfl,?_⟩
  refine Runs.bind.mpr ⟨_,visit ?_,?_⟩
  · intro a ha
    have h : ¬ a.start < lowMemoryScratchStart := Nat.not_lt.mpr (hm.words a ha).2.1
    simp only [h,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]
    rfl
  · exact hm.valid.1

theorem check (hf : Fixed m) (hw : m.thetaWindows = ThetaWindowLayout.compatibility)
    (h : Slice 4096 hi (Spill.adjust m).map.regions) (hc : m.pcs.qComWords = 0) :
    (Spill.adjust m).validate = .ok () ∧ (Spill.adjust m).map.wellFormedBool = true := by
  obtain ⟨hr,hx,he⟩ := Spill.capacities hw
  exact validation ⟨hf.constructor_,hf.transcript,hf.pcs,hf.verifier,hf.quotient,hf.batch,hf.final,
    hf.inverse⟩ h hr hx hc he

end Arena


#assert_axioms Arena.visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.validation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
