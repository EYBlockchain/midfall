import Midfall.Compiler.Coverage.Flow.PcsIndex

/-! Advice and committed-instance query arrays coincide with the generator's leading PCS block. -/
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


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Direct.Structured (querySlots queryLayout)
open Coverage (site)
variable (δ : Fr r)

theorem Frame.advice_one (h : Frame v n a cs k cfg l) (hi : v.cs.adviceQueries.toList[i]? = some q) :
    let c := collector v (schedule v a cs) l δ
    adviceQueryFn c.vk 1 c.advice c.adv 0 (i,q) =
      .ok [emit v (schedule v a cs) l (.advice (Coverage.site q))] := by
  intro c
  have hq := List.mem_of_getElem? hi
  have hu : Direct.Slot.advice q.1.index q.2.int ∈ querySlots v.cs :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q,hq,rfl⟩)))
  obtain ⟨w,hw,hv⟩ := resolve h hu (x := hashMapGet l.data.adviceEvals (q.1.index,q.2.int)) rfl
  have hb : q.1.index < l.data.adviceComms.length := by
    rw [h.allocated,Flow.advice_points h.addrs,ecRange,List.length_map,List.length_range]
    exact (h.initial.key.queries.bounds q hq).2.1
  obtain ⟨p,hp⟩ := Pcs.bound hb
  have hg : queryFromPlan (.advice (Coverage.site q)) (schedule v a cs).metadata l.data =
      .ok (Generator.Query.new p q.2.int w) := by
    rw [queryFromPlan]
    refine consume (Pcs.read hp _) ?_
    rw [show (Coverage.site q).tuple = (q.1.index,q.2.int) from rfl,hw]; rfl
  rw [query_eq hg]
  refine consume (at_mapped (h.advice (δ := δ)).symm hp _)
    (consume (at_mapped (advice_array ..) hi _) ?_)
  simp only [native,Generator.Query.new,hv,point_rot]
  rfl

theorem Frame.instance_one (h : Frame v n a cs k cfg l)
    (hi : v.cs.instanceQueries.toList[i]? = some q) :
    let c := collector v (schedule v a cs) l δ
    instanceQueryFn 1 c.vk 1 c.committed c.inst 0 (i,q) = .ok
      (if q.1.index < 1 then [emit v (schedule v a cs) l
        (.committedInstance (Coverage.site q))] else []) := by
  intro c
  by_cases hb : q.1.index < 1
  · have hq := List.mem_of_getElem? hi
    have hu : Direct.Slot.instanceCol q.1.index q.2.int ∈ querySlots v.cs :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    have h0 : q.1.index < (queryLayout l).frame.meta_.numCommittedInstances := by
      change q.1.index < l.meta_.numCommittedInstances
      rw [h.seated.metadata]; exact hb
    obtain ⟨w,hw,hv⟩ := resolve h hu
      (x := hashMapGet l.data.committedInstanceEvals (q.1.index,q.2.int))
      (by rw [Direct.Layout.resolve,ite_eq_left h0]; rfl)
    have hb' : q.1.index < l.data.committedInstanceComms.length := by
      rw [h.allocated]; exact hb
    obtain ⟨p,hp⟩ := Pcs.bound hb'
    have hg : queryFromPlan (.committedInstance (Coverage.site q)) (schedule v a cs).metadata l.data =
        .ok (Generator.Query.new p q.2.int w) := by
      rw [queryFromPlan]
      refine consume (Pcs.read hp _) ?_
      rw [show (Coverage.site q).tuple = (q.1.index,q.2.int) from rfl,hw]; rfl
    simp only [instanceQueryFn,hb,↓reduceIte,query_eq hg]
    refine consume (at_mapped (h.committed (δ := δ)).symm hp _)
      (consume (at_mapped (inst_array ..) hi _) ?_)
    simp only [native,Generator.Query.new,hv,point_rot]
    rfl
  · simp only [instanceQueryFn,hb,↓reduceIte]; rfl

#assert_axioms Frame.instance_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.advice_one [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
