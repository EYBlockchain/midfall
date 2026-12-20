import Midfall.Compiler.Coverage.Flow.PcsSigma

/-! Trash commitment/evaluation zipping and the final linearization query. -/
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


variable (δ : Fr r)

theorem zipRows {α β γ : Type} {xs : List α} {ys : List β}
    {f : Nat × α → γ} {g : β → γ} (hx : xs.length = n) (hy : ys.length = n)
    (he : ∀ i x y, xs[i]? = some x → ys[i]? = some y → f (i,x) = g y) :
    ((List.range n).zip xs).map f = ys.map g := by
  apply List.ext_getElem (by simp [hx,hy])
  intro i hi hj
  rw [List.getElem_map,List.getElem_zip,List.getElem_range,List.getElem_map]
  exact he _ _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)

theorem range_at {n i j : Nat} (h : (List.range n)[i]? = some j) : i = j := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_range]

theorem Frame.trash_at (h : Frame v n a cs k cfg l) {x : Trash.Evaluated (Fr r) Nat}
    (hx : (collector v (schedule v a cs) l δ).trash.toList[i]? = some x) :
    (x.queries 1 0 i).toList = [emit v (schedule v a cs) l (.trash i)] := by
  let s := schedule v a cs
  change (Opening.trashImages l (model v (schedule v a cs) l δ).trash)[i]? = some x at hx
  rw [h.t_terms,Opening.trashImages,List.getElem?_map,List.getElem?_zipIdx,
    List.getElem?_map] at hx
  cases hw : l.data.trashcanEvals[i]? with
  | none => rw [hw] at hx; contradiction
  | some w =>
    rw [hw] at hx
    have hl : l.data.trashcanEvals.length = s.trash := by
      rw [h.allocated]
      change (Allocation.tPart _ _).length = _
      rw [Allocation.tPart,Allocation.span,List.length_map,List.length_range]
    have hi : i < s.trash := (List.getElem?_eq_some_iff.mp hw).choose.trans_eq hl
    have hp : l.data.trashcanComms[i]? =
        some (concrete (pn l.memory.trashcanCommsMptrBase + 128*i)) := by
      rw [h.allocated,trash_points h.addrs,h.addrs.trashcanComms,pn_offset,ecRange,
        List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range]; exact hi),
        List.getElem_range,Option.map_some]
    have hg : queryFromPlan (.trash i) s.metadata l.data = .ok (Generator.Query.new
        (concrete (pn l.memory.trashcanCommsMptrBase + 128*i)) 0 w) := by
      rw [queryFromPlan]
      exact consume (Pcs.read hp _) (consume (Pcs.read hw _) rfl)
    cases hx
    rw [query_eq hg]
    simp only [native,Generator.Query.new,point_zero,comm,ref,base,concrete,Nat.zero_add]
    rfl

theorem Frame.trash (h : Frame v n a cs k cfg l) :
    let s := schedule v a cs
    let t := (collector v s l δ).trash
    ((List.range t.size).zip t.toList).flatMap (fun z => (z.2.queries 1 0 z.1).toList) =
      ((List.range s.trash).map PcsQuerySource.trash).map (emit v s l) := by
  intro s t
  have hs : t.size = s.trash := by
    rw [← Array.length_toList]
    change (Opening.trashImages l (model v (schedule v a cs) l δ).trash).length = _
    rw [Opening.trashImages,List.length_map,List.length_zipIdx,h.t_terms,List.length_map,h.allocated]
    change (Allocation.tPart _ _).length = _
    rw [Allocation.tPart,Allocation.span,List.length_map,List.length_range]
  rw [hs,List.map_map,← Pcs.flat_single,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply zipRows (Array.length_toList.trans hs) List.length_range
  intro i x j hx hj
  cases range_at hj
  exact h.trash_at δ hx

theorem Frame.linear (h : Frame v n a cs k cfg l) :
    emit v (schedule v a cs) l .linearization = Opening.linearImage l := by
  have hg : queryFromPlan .linearization (schedule v a cs).metadata l.data =
      .ok (Generator.Query.new l.data.computedQuotientComm 0 l.data.computedQuotientEval) := rfl
  have he : Direct.wordAddress l.data.computedQuotientEval = none := by rw [h.allocated]; rfl
  have hn : resultSlot l ≠ pn l.memory.instanceEvalMptr := by
    rw [resultSlot,h.addrs.quotientEval,h.addrs.instanceEval,pn_offset,pn_offset]
    omega
  rw [query_eq hg]
  simp only [native,Generator.Query.new,point_zero,value,evalAddr,he,Option.getD_none,
    Opening.language,hn,↓reduceIte]
  rfl

#assert_axioms Frame.trash [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
