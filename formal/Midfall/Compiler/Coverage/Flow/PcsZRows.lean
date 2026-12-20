import Midfall.Compiler.Coverage.Flow.PcsEvaluations

/-! Permutation current/next pairs and reversed last-row queries tie to the same symbolic cells. -/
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


open Allocation (zPart zAt zResult ZResult)
variable (δ : Fr r)

theorem over_indices {α β : Type} {xs : List α} {g : Nat × α → Except Fault β}
    (f : Nat → β) (hn : xs.length = n)
    (h : ∀ i x, xs[i]? = some x → g (i,x) = .ok (f i)) :
    ((List.range n).zip xs).mapM g = .ok ((List.range n).map f) := by
  have he : (List.range n).map f = ((List.range n).zip xs).map (f ∘ Prod.fst) := by
    rw [← List.map_map,List.map_fst_zip (by simp [hn])]
  rw [he]
  apply Pcs.mapped
  rintro ⟨i,x⟩ hi
  exact h i x (index_zip hi)

theorem Frame.z_size (h : Frame v n a cs k cfg l) :
    l.data.permutationZEvals.length = (schedule v a cs).sets := by
  rw [h.allocated]
  change (zPart _ _).length = _
  rw [zPart,List.length_map,List.length_range]

theorem Frame.z_comms (h : Frame v n a cs k cfg l) :
    (collector v (schedule v a cs) l δ).perm.coms.permutationProductCommitments.toList =
    l.data.permutationZComms.map base := by
  change Opening.slots _ (model v (schedule v a cs) l δ).sets.length = _
  rw [h.z_terms,List.length_map,h.z_size,h.allocated,perm_points h.addrs,base_map,
    h.addrs.permZComms,pn_offset]

theorem Frame.z_sets (h : Frame v n a cs k cfg l) :
    (collector v (schedule v a cs) l δ).perm.sets.toList =
    l.data.permutationZEvals.map (zEval l) := h.z_terms δ

theorem Frame.z_extra (h : Frame v n a cs k cfg l) (hi : i + 1 < (schedule v a cs).sets)
    {x : ZResult} (hx : l.data.permutationZEvals[i]? = some x) : ∃ w, x.2.2 = some w := by
  rw [h.allocated] at hx
  change (zPart _ _)[i]? = some x at hx
  rw [zPart,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range]; omega),
    List.getElem_range,Option.map_some] at hx
  rw [← Option.some.inj hx]
  simp only [zAt,zResult,show (i+1 != (schedule v a cs).sets) = true from
    bne_iff_ne.mpr (Nat.ne_of_lt hi),↓reduceIte]
  exact ⟨_,rfl⟩

theorem z_pair (s : Streams) {p : EcPoint} {x : ZResult}
    (hp : l.data.permutationZComms[i]? = some p)
    (hx : l.data.permutationZEvals[i]? = some x) :
    (Pcs.pair i).map (emit v s l) =
      [VerifierQuery.new 1 CommitmentLabel.noLabel (.permProduct 0 i) (base p) (value l x.1),
       VerifierQuery.new (v.domain.rotateOmega 1 .next) CommitmentLabel.noLabel
        (.permProduct 0 i) (base p) (value l x.2.1)] := by
  have hc : queryFromPlan (.permutationZ i .cur) s.metadata l.data =
      .ok (Generator.Query.new p 0 x.1) := by
    rw [queryFromPlan]
    exact consume (Pcs.read hx _) (consume (v := (0,x.1)) rfl (consume (Pcs.read hp _) rfl))
  have hn : queryFromPlan (.permutationZ i .next) s.metadata l.data =
      .ok (Generator.Query.new p 1 x.2.1) := by
    rw [queryFromPlan]
    exact consume (Pcs.read hx _) (consume (v := (1,x.2.1)) rfl (consume (Pcs.read hp _) rfl))
  rw [Pcs.pair,List.map_cons,List.map_singleton,query_eq hc,query_eq hn]
  simp only [native,Generator.Query.new,point_zero]
  rfl

theorem Frame.z_last (h : Frame v n a cs k cfg l) {p : EcPoint} {x : ZResult}
    {w : Generator.Word} (hw : x.2.2 = some w)
    (hp : l.data.permutationZComms[i]? = some p)
    (hx : l.data.permutationZEvals[i]? = some x) :
    emit v (schedule v a cs) l (.permutationZ i .last) =
      VerifierQuery.new (v.domain.rotateOmega 1
        (.value (Permutation.negI32 (Permutation.asI32 (a + 1)))))
        CommitmentLabel.noLabel (.permProduct 0 i) (base p) (value l w) := by
  let s := schedule v a cs
  have hg : queryFromPlan (.permutationZ i .last) s.metadata l.data =
      .ok (Generator.Query.new p s.rotation w) := by
    rcases x with ⟨c,n,w'⟩
    change w' = some w at hw
    subst w'
    rw [queryFromPlan]
    exact consume (Pcs.read hx _) (consume (v := (s.rotation,w)) rfl (consume (Pcs.read hp _) rfl))
  rw [query_eq hg,Pcs.times h.initial.dimensions.blind.2]
  rfl

#assert_axioms Frame.z_last [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
