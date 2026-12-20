import Midfall.Compiler.Coverage.Flow.PcsSelection

/-! A rectangular matrix model of the q evaluation and commitment products. -/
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
abbrev ColumnData := EcPoint × List Generator.Word
variable {lin : Point} {weights : List Vm.Term} {cols : List ColumnData}

def scalar (l : Vm.Plan) (w : Generator.Word) := Opening.scalarAt (value l w)

def vector (l : Vm.Plan) (p : ColumnData) := p.2.map (scalar l)

def combineRow (acc : List Vm.Term) (p : List Vm.Term × Vm.Term) :=
  List.zipWith (fun x y => plus x (times y p.2)) acc p.1

def matrix (l : Vm.Plan) (weights : List Vm.Term) (cols : List ColumnData) :=
  let vals := cols.map (vector l)
  ((vals.zip weights).foldl combineRow (List.replicate (vals.head?.getD []).length (.lit 0))).toArray

def combination (l : Vm.Plan) (lin : Point) (weights : List Vm.Term) (cols : List ColumnData) :=
  Opening.combinePoints (cols.map fun c => Opening.pointOf lin (tagged l.data c.1)) weights

theorem fold_product (xs : List (List Vm.Term)) (hs : ∀ row ∈ xs, row.length = n)
    (acc : List Vm.Term) (ha : acc.length = n) (weights : List Vm.Term) :
    Opening.evalsFold acc.toArray (((xs.map List.toArray).zip weights)) =
      some (((xs.zip weights).foldl combineRow acc).toArray) ∧
    ((xs.zip weights).foldl combineRow acc).length = n := by
  induction xs generalizing acc weights with
  | nil => exact ⟨rfl,ha⟩
  | cons x xs ih =>
    cases weights with
    | nil => exact ⟨rfl,ha⟩
    | cons w ws =>
      have hx := hs x List.mem_cons_self
      have hacc : (combineRow acc (x,w)).length = n := by
        rw [combineRow,List.length_zipWith,ha,hx,min_self]
      simp only [List.map_cons,List.zip_cons_cons,Opening.evalsFold,List.size_toArray,hx,ha,
        lt_self_iff_false,↓reduceIte,List.foldl_cons]
      exact ih (fun _ hp => hs _ (List.mem_cons_of_mem _ hp)) _ hacc _

theorem matrix_eq (l : Vm.Plan) (qs : List Generator.Query) (weights : List Vm.Term)
    (hne : 0 < es.length) (hs : ∀ c ∈ es, c.evals.length = n) :
    Opening.evalsProduct weights (bucket l qs es) = some (matrix l weights (es.map content)) ∧
      (matrix l weights (es.map content)).size = n := by
  let vals := (es.map content).map (vector l)
  have hv : ∀ x ∈ vals, x.length = n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    rw [vector,List.length_map]
    exact hs c hc
  have he : (bucket l qs es).map Opening.evals = (vals.map List.toArray).toArray := by
    simp only [bucket,List.map_toArray,vals,List.map_map]
    apply congrArg List.toArray
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_def,Opening.evals,encodeCD,List.map_toArray,List.map_map]
    rfl
  obtain ⟨x,xs,hx⟩ : ∃ x xs, vals = x :: xs := List.exists_cons_of_ne_nil
    (by intro hh;have hh' : vals.length = es.length := by simp [vals]
        rw [hh,List.length_nil] at hh';omega)
  rw [hx] at hv he
  have hl := hv x List.mem_cons_self
  have ha := fold_product (x::xs) hv (List.replicate n (.lit 0)) (List.length_replicate ..) weights
  change (es.map content).map (vector l) = x::xs at hx
  rw [Opening.evalsProduct,he]
  simp only [matrix,hx]
  simp only [List.map_cons,List.getElem?_toArray,List.getElem?_cons_zero,List.size_toArray,
    List.head?_cons,Option.getD_some,hl]
  exact ha

theorem commitment_eq (l : Vm.Plan) (qs : List Generator.Query) (weights : List Vm.Term)
    (es : List CommitmentEntry) :
    Opening.commitment lin weights (bucket l qs es) = combination l lin weights (es.map content) := by
  rw [Opening.commitment,bucket,combination,List.map_map,List.map_map]
  rfl

#assert_axioms matrix_eq [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
