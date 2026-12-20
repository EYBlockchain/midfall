import Midfall.Compiler.Coverage.Flow.PcsProduct

/-! The joint matrix passes all shape checks after set sorting. -/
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


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section


open Opening (Bucket Buckets)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry} {e₀ : CommitmentEntry}
    {init : List (List CommitmentEntry)} {srcSets out : Generator.IntermediateSets}
    {ps : List (List Int)} {ord m : List Nat}

open Vm.Execution (plus times)
open Opening (Point)
variable {lin : Point} {weights : List Vm.Term} {cols : List ColumnData}

def item (v : Key) (l : Vm.Plan) (weights : List Vm.Term) (xs : List Int)
    (es : List CommitmentEntry) : Opening.StaticRow :=
  (pointArray v xs,matrix l weights (es.map content))

theorem joint_tables (v : Key) (l : Vm.Plan) (lin : Point) (ws : List Vm.Term)
    (bs : List (List CommitmentEntry)) (ps : List (List Int)) :
    (joint v l lin ws bs ps).tables =
      (ps.zip bs).map (fun p => item v l ws p.1 p.2) := by
  simp only [joint,Opening.Joint.tables,fields,List.map_map,List.zip_map]
  rfl

theorem joint_valid (l : Vm.Plan) (lin : Point) (ws : List Vm.Term)
    (hi : Pcs.Indexed n out) (hg : Pcs.Groups out bs)
    (hn : ∀ xs ∈ out.pointSets, (xs.map (Pcs.point v)).Nodup)
    (hm : ∃ xs ∈ out.pointSets, 1 < xs.length) :
    (joint v l lin ws bs out.pointSets).valid out.pointSets.length = true := by
  rw [Opening.Joint.valid,joint_tables]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [joint,fields,List.length_map,List.length_zip,List.size_toArray,hg.size,min_self]
    exact ⟨trivial,trivial,trivial,trivial⟩
  · intro x hx
    obtain ⟨⟨r,es⟩,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hp⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨hr,he⟩ := List.getElem?_zip_eq_some.mp hp
    exact ⟨(point_size v r).trans (group_product l [] ws hi hg he hr).2.symm,
      hn r (List.mem_of_getElem? hr)⟩
  · obtain ⟨xs,hx,hl⟩ := hm
    obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨es,he⟩ := Pcs.bound (show i < bs.length from hg.size.symm ▸
      (List.getElem?_eq_some_iff.mp hx).choose)
    have hp : (xs,es) ∈ out.pointSets.zip bs := List.mem_of_getElem?
      (List.getElem?_zip_eq_some.mpr ⟨hx,he⟩)
    exact ⟨item v l ws xs es,List.mem_map_of_mem hp,show 1 < (pointArray v xs).size by
      rw [point_size]; exact hl⟩

theorem Specs.valid (h : Specs v n a cs k cfg l)
    (ha : Aligned (runRows (schedule v a cs) l) srcSets)
    (he : Reindex srcSets out) (hi : Pcs.Indexed 2000 out) (hg : Pcs.Groups out bs)
    (lin : Point) (ws : List Vm.Term) :
    (joint v l lin ws bs out.pointSets).valid (Opening.nSets l) = true := by
  rw [h.sets,← h.width ha,← he.size]
  refine joint_valid l lin ws hi hg ?_ ?_
  · exact fun _ hx => h.stream.noCollisions ha.tables (he.points.perm.mem_iff.mpr hx)
  · obtain ⟨xs,hx,hl⟩ := h.stream.nontrivial ha.tables h.repeat
    exact ⟨xs,he.points.perm.mem_iff.mp hx,hl⟩

#assert_axioms Specs.valid [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
