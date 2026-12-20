import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Model

/-! Operand validation for the real loaded words. Every arithmetic memory access is either a mapped evaluation in the concrete proof window or a public evaluation in the challenge window. The generic bound is independent of all deployment addresses. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan} {z : PlannedQuotient}
  {x y : Halo2VerifyingKey} {p : Ptr} {m memory : VerifierMemoryLayout} {dat : Data}
  {model : QuotientOperandModel} {a : ConstraintSystemMeta}
  {n j k b : Nat} {cs : Array Nat} {δ : FrR}
variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

theorem token_allowed (h : ∀ pc, checkQuotientMemOperand model.read pc
    (.token qMemInstanceEval 0) = .ok ()) : Allowed model (.token qMemInstanceEval) := by
  constructor
  · intro t ht
    change some qMemInstanceEval = some t at ht
    cases ht
    rfl
  · intro pc
    simp only [reads,forEachM,checkQuotientOperand,h,bind,Except.bind]

theorem offset_allowed (h : ∀ pc, checkQuotientMemOperand model.read pc
    (.token qMemTheta (Vk.Relative.offset j)) = .ok ()) :
    Allowed model (Vk.Relative.operand j) := by
  constructor
  · intro t ht
    change some qMemTheta = some t at ht
    cases ht
    rfl
  · intro pc
    simp only [Vk.Relative.operand,reads,forEachM,checkQuotientOperand,h,bind,Except.bind]

theorem allowed (hi : Initial v n b cs)
    (h : Concrete dat p memory) (hr : quotientReadModel a dat x p memory = .ok model.read)
    (he : a.numEvals = (schedule v b cs).evals.length)
    (u : Slot) (hu : u ∈ querySlots v.cs) :
    Allowed model (Vm.alloc (input (schedule v b cs) y (Arithmetic.symbolic m) k) u) := by
  rw [relative_eq]
  have hv := ready_relative hi y m k
  rcases index hi hu with ⟨i,hn⟩ | rfl
  · rw [allocation hv hu (relative_lookup hn ..)]
    apply offset_allowed
    exact Vk.Relative.operand_check hr h.located h.aligned i (by rw [he]; exact hn.bound)
  · rw [allocation hv hu (public_lookup ..)]
    exact token_allowed (h.public_allowed hr)

theorem checked (h : Evidence v f rows parts) (hm : Model v f parts model)
    (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan)
    (hc : model.numConsts = z.build.consts.length)
    (hs : z.build.maxStack ≤ model.stackWords) :
    validateQuotientProgramOperands (bytesToList z.build.bytes) model = .ok () := by
  let ops := program z.plan.selectorFold 0 z.plan.items
  have hw : Octets (bytes ops) := (assembled h.emitted h.linked h.ready h.exact hq hb).1
  have he : bytesToList z.build.bytes = bytes ops := by
    rw [hb]
    exact exact_bytes hw
  have ht : Run model 0 0 ops 0 z.build.maxStack := by
    rw [hb] at hc ⊢
    dsimp only [ops]
    rw [hq]
    exact compiled h hm (List.Subset.refl _) (by rw [Nat.zero_add,hc,hq]; exact le_refl _)
  rw [he]
  exact ht.valid hw hs

theorem operand_model (hi : Initial i.vk i.numInstances b cs)
    (h : Evidence i.vk (entry i (schedule i.vk b cs)) rows parts)
    (hd : Concrete dat p memory) (ha : a = (schedule i.vk b cs).metadata.setNumPointSets k)
    (hr : quotientReadModel a dat x p memory = .ok model.read)
    (hc : model.numSelectorBuckets = a.numSimpleSelectors)
    (hp : model.selectorMaxPower = (foldPlan parts).maxPower) :
    Model i.vk (entry i (schedule i.vk b cs)) parts model := by
  refine ⟨?_,?_,hp⟩
  · let m := VerifierMemoryLayout.new i.meta_ (Vk.base i) (ptrMemory (valueFromNat 0))
      verifierMemoryLayoutConfigDefault
    exact allowed (m := m) (y := Vk.base i) (k := 0) hi hd hr (by rw [ha]; rfl)
  · rw [hc,ha,h.linked.counts.columns,sortedNats,List.length_mergeSort]
    exact hi.fits.selectors

theorem accepted (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hd : Concrete dat p memory) (ha : a = (schedule i.vk b cs).metadata.setNumPointSets k)
    (hm : quotientOperandModel a dat x p memory z.build z.plan.selectorFold = .ok model)
    (hs : StackRoom memory z.build) (hq : z.plan = w.plan) (hb : z.build = w.build) :
    validateQuotientProgramOperands (bytesToList z.build.bytes) model = .ok () := by
  obtain ⟨rows,he⟩ := h.evidence
  rw [h.frame] at he
  have hf := fields hm
  have hq' : z.plan = choice (entry i (schedule i.vk b cs)).meta_ parts := by
    rw [hq,h.plan,h.frame]
  have hb' : z.build = build z.plan := by rw [hb,h.build,hq]
  have hp : model.selectorMaxPower = (foldPlan parts).maxPower := by
    rw [hf.power,hq']
    rfl
  exact checked he (operand_model hi he hd ha hf.read hf.selectors hp) hq' hb' hf.consts
    (hf.capacity hs).2

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.token_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.offset_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.operand_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.accepted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

