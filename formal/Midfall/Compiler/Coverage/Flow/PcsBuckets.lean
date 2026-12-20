import Midfall.Compiler.Coverage.Flow.PcsSort

/-! Native batching is a vector image of the generated commitment buckets. -/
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

def bucket (l : Vm.Plan) (qs : List Generator.Query) (es : List CommitmentEntry) : Bucket :=
  (es.map (encodeCD l qs)).toArray

def table (l : Vm.Plan) (qs : List Generator.Query) (bs : List (List CommitmentEntry)) : Buckets :=
  (bs.map (bucket l qs)).toArray

theorem bucket_size (l : Vm.Plan) (qs : List Generator.Query) (es : List CommitmentEntry) :
    (bucket l qs es).size = es.length := by rw [bucket,List.size_toArray,List.length_map]

theorem most (l : Vm.Plan) (qs : List Generator.Query) (bs : List (List CommitmentEntry)) :
    Opening.most (table l qs bs) = (bs.map List.length).foldl max 0 := by
  simp only [Opening.most,table,List.map_map,Function.comp_def,bucket_size]

theorem get_bucket (l : Vm.Plan) (qs : List Generator.Query) (hi : i < bs.length) :
    (table l qs bs).getD i #[] = bucket l qs bs[i] := by
  rw [table,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem push_bucket (l : Vm.Plan) (qs : List Generator.Query) (hi : e₀.setIndex < bs.length) :
    Opening.pushData (table l qs bs) (encodeCD l qs e₀) =
      table l qs (bs.set e₀.setIndex (bs[e₀.setIndex] ++ [e₀])) := by
  have hj : e₀.setIndex < (bs.map (bucket l qs)).length := by rw [List.length_map]; exact hi
  rw [Opening.pushData,Opening.appendAt,show (encodeCD l qs e₀).setIndex = e₀.setIndex from rfl,
    get_bucket _ _ hi,table,table,List.map_set,arraySetD,
    dite_eq_left (by rw [List.size_toArray]; exact hj)]
  rw [List.set_toArray _ _ _ hj]
  simp only [bucket,List.map_append,List.map_singleton,List.push_toArray]

theorem bucket_loop (l : Vm.Plan) (qs : List Generator.Query)
    (hb : ∀ e ∈ es, e.setIndex < init.length) (he : es.foldlM Pcs.appendSlot init = .ok bs) :
    (es.map (encodeCD l qs)).foldl Opening.pushData (table l qs init) = table l qs bs := by
  induction es generalizing init with
  | nil => cases he; rfl
  | cons x xs ih =>
    have hi := hb x List.mem_cons_self
    have hs : Pcs.appendSlot init x = .ok (init.set x.setIndex (init[x.setIndex] ++ [x])) :=
      consume (Midfall.LoweringV3.listGetMut_eq_ok _ _ _ hi) (Pcs.put _ _ _ _ hi)
    rw [List.foldlM_cons,hs] at he
    rw [List.map_cons,List.foldl_cons,push_bucket _ _ hi]
    exact ih (by rw [List.length_set]; exact fun _ hx => hb _ (List.mem_cons_of_mem _ hx)) he

theorem native_buckets (l : Vm.Plan) (qs : List Generator.Query)
    (hb : Pcs.Bounded srcSets)
    (hg : commitmentsBySet srcSets srcSets.pointSets.length = .ok bs) :
    Opening.buckets (bucket l qs srcSets.commitments) srcSets.pointSets.length = table l qs bs := by
  have he : arrayReplicate srcSets.pointSets.length (#[] : Bucket) =
      table l qs (List.replicate srcSets.pointSets.length []) := by
    rw [arrayReplicate,table,List.map_replicate]
    rfl
  rw [Opening.buckets,he]
  exact bucket_loop _ _ (by rw [List.length_replicate];exact hb) hg

#assert_axioms native_buckets [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
