import Midfall.Compiler.Coverage.Flow.Assemble
import Midfall.Compiler.Coverage.Pcs.NativeWidth

/-! Concrete address bounds for the symbolic PCS interpreter. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


def atPlan (v : Key) (n a : Nat) (cs : Array Nat) (k : Nat) (l : Vm.Plan) :=
  ofInput v n a cs k l.vk.len

theorem header_start (z : Site) : 4096 ≤ z.v := by
  have ht := z.start_bound
  unfold buf at ht
  omega

theorem selector_limit (h : Assembler v n a cs k cfg l) :
    selBase (schedule v a cs) (atPlan v n a cs k l).a < 2^201 := by
  have ht := h.initial.top_bound h.points
  have hi := h.initial.key.instances
  have hp := h.initial.commitments
  have he := h.initial.evals
  have hc := h.capacity
  simp only [selBase,atPlan,Site.a,Site.evals,Site.t,Site.v,ofInput,alignUp]
  omega

theorem spill_ptr (ho : Origin z l cfg) (he : NativeSchedule.evalCount v = z.s.evals.length)
    (hp : p ∈ Weights.spills v l) : z.t+7040 ≤ p ∧ p + 32 ≤ z.a := by
  rw [Weights.spills,ho.addresses.reversedEvals,pn_offset,he] at hp
  obtain ⟨hl,hu,_⟩ := Bind.pointer_range hp
  exact ⟨hl,hu.trans z.evals_le⟩

theorem far (h : Assembler v n a cs k cfg l) :
    ∀ p ∈ Weights.spills v l, p ≠ pn l.memory.instanceEvalMptr := by
  intro p hp
  rw [h.origin.addresses.instanceEval,pn_offset]
  have := (spill_ptr h.origin h.evals hp).1
  omega

theorem selectors (h : Assembler v n a cs k cfg l) :
    ∀ i ∈ l.sortedSimple, i < v.fixedCommitments.size := by
  rw [h.sorted,QuotientFold.sortedNats]
  intro i hi
  have hh := (List.mergeSort_perm ..).mem_iff.mp hi
  rw [h.initial.key.domain.wf.fixedCommitmentsMatch]
  exact List.mem_range.mp (List.mem_filter.mp hh).1

theorem selector_ptr (h : Assembler v n a cs k cfg l) (hi : i ∈ l.sortedSimple) :
    l.memory.selectorAccMptr ≤ selectorSlot l i ∧
    selectorSlot l i + 32 ≤ l.memory.quotientTmpMptr := by
  have hs := List.idxOf_lt_length_of_mem hi
  rw [h.length] at hs
  have ht := temp_bound (schedule v a cs) (atPlan v n a cs k l).a
  change selBase _ _ + 32*v.cs.numSimpleSelectors ≤ _ at ht
  rw [selectorSlot,h.origin.scratch.selector,h.origin.scratch.temp]
  rw [show (ofInput v n a cs k l.vk.len).s = schedule v a cs from rfl]
  unfold atPlan at ht
  omega

theorem scalar_ptr (h : Assembler v n a cs k cfg o.out.plan) :
    ∀ p ∈ Opening.scalarInputs v o, 2 < p ∧ p < r := by
  let z := atPlan v n a cs k o.out.plan
  have ht : 4096 ≤ z.v := header_start z
  have hv := z.v_le
  have ha := z.evals_le
  have hm : z.a + 128*z.s.commitments.length ≤ selBase z.s z.a := selector_bound _ _
  have hu : selBase z.s z.a < 2^201 := selector_limit h
  have hr : 2^202 < r := by decide +kernel
  have hd : Addresses z.s o.out.plan.memory z.v z.t z.a := h.origin.addresses
  intro p hp
  rw [Opening.scalarInputs,List.mem_append,List.mem_append] at hp
  rcases hp with (hp|hp)|hp
  · simp only [Opening.header,Opening.splitSlot,resultSlot,Source.quotientSlot,VkHeaderSlot.word,
      hd.vk,hd.x,hd.x1,hd.x2,hd.x3,hd.x4,hd.quotient,hd.quotientEval,pn_offset,
      show ∀ t, LoweringV3.cAddr (Layout.atOffset t) = t from pn_offset,
      List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hs := List.idxOf_lt_length_of_mem hi
    rw [h.length] at hs
    have hi' := h.initial.key.selectors
    have hf := h.initial.dimensions.fixed
    rw [selectorSlot,show o.out.plan.memory.selectorAccMptr = selBase z.s z.a from
      h.origin.scratch.selector]
    omega
  · have hp' : z.t+7040 ≤ p ∧ p + 32 ≤ z.a := spill_ptr h.origin h.evals hp
    omega

#assert_axioms scalar_ptr [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
