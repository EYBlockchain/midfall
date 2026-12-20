import Midfall.Compiler.Coverage.Flow.PcsAdvice

/-! Filter virtual fixed columns and public input rows in the same order as the generator. -/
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
variable (δ : Fr r)

theorem Frame.fixed_one (h : Frame v n a cs k cfg l) (hi : v.cs.fixedQueries.toList[i]? = some q)
    (hf : Weights.ordinary v.cs q = true) :
    let c := collector v (schedule v a cs) l δ
    fixedQueryFn c.vk 1 c.fixed (i,q) =
      .ok (emit v (schedule v a cs) l (.fixed (Coverage.site q))) := by
  intro c
  have hq := List.mem_of_getElem? hi
  have hf' : v.cs.hasSimpleSelectorCol q.1.index = false :=
    by simpa only [Weights.ordinary,Bool.not_eq_true'] using hf
  have hu : Direct.Slot.fixed q.1.index q.2.int ∈ querySlots v.cs := by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨q,hq,?_⟩)))
    rw [hf']; rfl
  obtain ⟨w,hw,hv⟩ := resolve h hu (x := hashMapGet l.data.fixedEvals (q.1.index,q.2.int)) rfl
  have hb : q.1.index < l.data.fixedComms.length := by
    rw [h.allocated,fixed_points h.addrs,ecRange,List.length_map,List.length_range]
    exact (h.initial.key.queries.fixed q hq).2.1
  obtain ⟨p,hp⟩ := Pcs.bound hb
  have hg : queryFromPlan (.fixed (Coverage.site q)) (schedule v a cs).metadata l.data =
      .ok (Generator.Query.new p q.2.int w) := by
    rw [queryFromPlan]
    refine consume (Pcs.read hp _) ?_
    rw [show (Coverage.site q).tuple = (q.1.index,q.2.int) from rfl,hw]; rfl
  rw [query_eq hg]
  refine consume (at_mapped (h.fixed_eq (δ := δ)).symm hp _)
    (consume (at_mapped (fixed_array ..) hi _) ?_)
  simp only [native,Generator.Query.new,hv,point_rot,fixedAt,hf',Bool.false_eq_true,↓reduceIte]
  rfl

theorem Frame.ordinary (h : Frame v n a cs k cfg l) :
    (schedule v a cs).ordinary =
      (v.cs.fixedQueries.toList.filter (Weights.ordinary v.cs)).map Coverage.site := by
  rw [Streams.ordinary]
  change ((v.cs.fixedQueries.toList.map Coverage.site).filter _) = _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro q hq
  have hb := (h.initial.key.queries.fixed q hq).2.1
  simp [Weights.ordinary,Coverage.site,QueryKey.new,schedule,hb]

theorem Frame.fixedRows (h : Frame v n a cs k cfg l) :
    (collector v (schedule v a cs) l δ).fixedRows =
      .ok (((schedule v a cs).ordinary.map PcsQuerySource.fixed).map
        (emit v (schedule v a cs) l)) := by
  let qs := (List.range v.cs.fixedQueries.size).zip v.cs.fixedQueries.toList
  have hs : qs.map Prod.snd = v.cs.fixedQueries.toList := List.map_snd_zip (by simp)
  rw [h.ordinary]
  conv => rhs; rw [← hs,List.filter_map,List.map_map,List.map_map,List.map_map]
  apply Pcs.mapped
  rintro ⟨i,q⟩ hq
  obtain ⟨hi,hf⟩ := List.mem_filter.mp hq
  exact h.fixed_one δ (index_zip hi) hf

theorem selected {α β : Type} (f : α → β) (p : α → Bool) (xs : List α) :
    (xs.map (fun q => if p q then [f q] else [])).flatten = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp only [List.map_cons,h,Bool.false_eq_true,
      ↓reduceIte,List.filter_cons,List.flatten_cons,ih,List.singleton_append,List.nil_append]

theorem Frame.leading (h : Frame v n a cs k cfg l) :
    let c := collector v (schedule v a cs) l δ
    ∃ adv inst,
      ((List.range c.vk.cs.adviceQueries.size).zip c.vk.cs.adviceQueries.toList).mapM
        (adviceQueryFn c.vk 1 c.advice c.adv 0) = .ok adv ∧
      ((List.range c.vk.cs.instanceQueries.size).zip c.vk.cs.instanceQueries.toList).mapM
        (instanceQueryFn 1 c.vk 1 c.committed c.inst 0) = .ok inst ∧
      adv.flatten ++ inst.flatten = (Pcs.leading (schedule v a cs)).map
        (emit v (schedule v a cs) l) := by
  intro c
  let s := schedule v a cs
  let f := emit v s l
  refine ⟨_,_,traverse (fun q => [f (.advice (Coverage.site q))])
    Array.length_toList (fun _ _ hi => h.advice_one δ hi),traverse
    (fun q => if decide (q.1.index < 1) then [f (.committedInstance (Coverage.site q))] else [])
    Array.length_toList (fun _ _ hi => ?_),?_⟩
  · simpa only [decide_eq_true_eq] using h.instance_one δ hi
  · rw [selected, Pcs.leading,List.map_append]
    rw [← List.flatMap_def,Pcs.flat_single _ (fun q => f (.advice (Coverage.site q)))]
    rw [Streams.committed,show (schedule v a cs).instanceQ =
      v.cs.instanceQueries.toList.map Coverage.site from rfl,List.filter_map]
    simp only [List.map_map]
    change _ = (List.map _ (v.cs.adviceQueries.toList.map Coverage.site)) ++ _
    rw [List.map_map]
    rfl

#assert_axioms Frame.fixedRows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.leading [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
