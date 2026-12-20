import Midfall.Compiler.Coverage.Flow.PcsLookups

/-! Native logup openings use the same multiplication and helper slots in row order. -/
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
variable {x : Logup.Evaluated (Fr r) Nat}

theorem Frame.lookup_at (h : Frame v n a cs k cfg l) (hi : (schedule v a cs).chunks[i]? = some j)
    (hx : (collector v (schedule v a cs) l δ).lookup.toList[i]? = some x) :
    (x.queries v.domain 1 0 i).toList = (Streams.lSources (i,j)).map (emit v (schedule v a cs) l) := by
  let s := schedule v a cs
  obtain ⟨m,hs,z,e,hm,hhs,hz,he,hj,hj',rfl⟩ := h.lookup_row δ hi hx
  have h₁ : queryFromPlan (.lookupMultiplicity i) s.metadata l.data =
      .ok (Generator.Query.new m 0 e.1) := by
    rw [queryFromPlan]
    exact consume (Pcs.read he _) (consume (Pcs.read hm _) rfl)
  have h₂ : queryFromPlan (.lookupAccumulator i 0) s.metadata l.data =
      .ok (Generator.Query.new z 0 e.2.2.1) := by
    rw [queryFromPlan]
    exact consume (Pcs.read he _) (consume (v := e.2.2.1) rfl (consume (Pcs.read hz _) rfl))
  have h₃ : queryFromPlan (.lookupAccumulator i 1) s.metadata l.data =
      .ok (Generator.Query.new z 1 e.2.2.2) := by
    rw [queryFromPlan]
    exact consume (Pcs.read he _) (consume (v := e.2.2.2) rfl (consume (Pcs.read hz _) rfl))
  simp only [Logup.Evaluated.queries,lookupRow,lEval,List.size_toArray,List.length_map,hj,
    Streams.lSources,List.map_append,List.map_cons,List.map_map]
  rw [query_eq h₁,query_eq h₂,query_eq h₃]
  simp only [native,Generator.Query.new,point_zero]
  apply congrArg₂ List.append _ rfl
  apply congrArg₂ List.append rfl
  apply by_index (by simp [hj]) (by simp [hj'])
  intro j p w hp hw
  obtain ⟨c,hc,rfl⟩ := Pcs.index_map hp
  obtain ⟨e',he',rfl⟩ := Pcs.index_map hw
  have hg : queryFromPlan (.lookupHelper i j) s.metadata l.data =
      .ok (Generator.Query.new c 0 e') := by
    rw [queryFromPlan]
    exact consume (Pcs.read he _) (consume (Pcs.read hhs _) (consume (Pcs.read hc _)
      (consume (Pcs.read he' _) rfl)))
  dsimp only [Function.comp_def]
  rw [query_eq hg]
  simp only [native,Generator.Query.new,point_zero]
  rfl

theorem Frame.lookup (h : Frame v n a cs k cfg l) :
    let s := schedule v a cs
    let ls := (collector v s l δ).lookup
    ((List.range ls.size).zip ls.toList).flatMap (fun x => (x.2.queries v.domain 1 0 x.1).toList)
      = (s.indexed.map Streams.lSources).flatten.map (emit v s l) := by
  intro s ls
  have he : ls.size = s.chunks.length := h.lookup_size δ
  rw [he,List.map_flatten,List.map_map,List.flatMap_def]
  apply congrArg List.flatten
  apply zipRows (Array.length_toList.trans he) (by simp [Streams.indexed])
  rintro i x ⟨j,u⟩ hx hj
  obtain ⟨hp,hu⟩ := List.getElem?_zip_eq_some.mp hj
  cases range_at hp
  exact h.lookup_at δ hu hx

#assert_axioms Frame.lookup [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
