import Midfall.Compiler.Coverage.Flow.PcsMatrix

/-! Building the native joint matrix is total, with the compiler's commitment order. -/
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

def joint (v : Key) (l : Vm.Plan) (lin : Point) (weights : List Vm.Term)
    (bs : List (List CommitmentEntry)) (ps : List (List Int)) : Opening.Joint :=
  ⟨((fields bs).map (combination l lin weights)).toArray,
    ((fields bs).map (matrix l weights)).toArray,(ps.map (pointArray v)).toArray⟩

theorem group_product (l : Vm.Plan) (qs : List Generator.Query) (weights : List Vm.Term)
    (hi : Pcs.Indexed n srcSets) (hg : Pcs.Groups srcSets bs)
    (hes : bs[i]? = some es) {xs : List Int} (hx : srcSets.pointSets[i]? = some xs) :
    Opening.evalsProduct weights (bucket l qs es) = some (matrix l weights (es.map content)) ∧
      (matrix l weights (es.map content)).size = xs.length :=
  matrix_eq l qs weights (hg.limits hi (List.mem_of_getElem? hes)).1 fun _ h =>
    (hg.width hi hes hx h).2.1

theorem option_map {α β γ : Type} {xs : List α} {f : α → β} {g : β → Option γ} {u : α → γ}
    (he : ∀ x ∈ xs, g (f x) = some (u x)) :
    (xs.map f).mapM g = some (xs.map u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,he _ List.mem_cons_self,
      ih (fun _ hx => he _ (List.mem_cons_of_mem _ hx))]
    rfl

theorem evals_product (l : Vm.Plan) (qs : List Generator.Query) (weights : List Vm.Term)
    (hi : Pcs.Indexed n srcSets) (hg : Pcs.Groups srcSets bs) :
    (table l qs bs).toList.mapM (Opening.evalsProduct weights) =
      some ((fields bs).map (matrix l weights)) := by
  rw [fields,List.map_map]
  apply option_map (f := bucket l qs)
  intro es he
  obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨xs,hx⟩ := Pcs.bound (show i < srcSets.pointSets.length from hg.size ▸ hi')
  exact (group_product l qs weights hi hg (List.getElem?_eq_getElem hi') hx).1

theorem points_product (l : Vm.Plan) (qs : List Generator.Query) (weights : List Vm.Term)
    (lin : Point) (bs : List (List CommitmentEntry)) :
    (table l qs bs).map (Opening.commitment lin weights) =
      ((fields bs).map (combination l lin weights)).toArray := by
  simp only [table,List.map_toArray,fields,List.map_map,Function.comp_def,commitment_eq]

theorem Reindex.build (h : Reindex srcSets out) (hi : Pcs.Indexed n srcSets)
    (hg : Pcs.Groups srcSets bs) (hg' : Pcs.Groups out bs') (v : Key) (l : Vm.Plan)
    (qs : List Generator.Query) (weights : List Vm.Term) (lin : Point) :
    Opening.build lin weights (table l qs bs) (srcSets.pointSets.map (pointArray v)).toArray =
      some (joint v l lin weights bs' out.pointSets) := by
  have hf := h.fields hg hg'
  have he := evals_product l qs weights hi hg
  simp only [Opening.build,he,Option.bind_eq_bind,Option.bind,native_order]
  rw [← Opening.select_map,points_product,(hf.map _).select,(hf.map _).select,(h.points.map _).select]
  rfl

#assert_axioms Reindex.build [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
