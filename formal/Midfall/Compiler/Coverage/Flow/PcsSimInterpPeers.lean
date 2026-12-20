import Midfall.Compiler.Coverage.Flow.PcsSimInterpRows

/-! Match the source's skipped-index traversal exactly with the verifier's ordered list of interpolation peers. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}

open Pcs.Render (others)
open Opening (peers)

theorem enum_get {α : Type} (xs : List α) (fallback : α) :
    enumIdx xs = (List.range xs.length).map (fun i => (i,xs.getD i fallback)) := by
  apply List.ext_getElem
  · simp [enumIdx]
  intro i hi _
  have hx : i < xs.length := by simpa [enumIdx] using hi
  simp [enumIdx,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]

theorem basis_peers (j : Nat) :
    peers (make l i ps as₀).points (.lit 0) j =
      (others ps j).map (point l) := by
  rw [peers,others,size,enum_get ps 0,List.filterMap_map,List.map_filterMap,
    ←List.filterMap_eq_filter,List.map_filterMap]
  apply List.filterMap_congr
  intro k hk
  have hh := List.mem_range.mp hk
  have hg := at_row (l := l) (i := i) (as₀ := as₀) (List.getElem?_eq_getElem hh)
  by_cases he : k = j
  · simp [he]
  · simp [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    rw [Array.getD_eq_getD_getElem?] at hg
    exact hg

def bases (l : Vm.Plan) (ps : List Int) := (make l 0 ps []).basisTerms

theorem bases_eq : (make l i ps as₀).basisTerms = bases l ps := rfl
theorem bases_size : (bases l ps).length = ps.length := by
  rw [bases,Row.basisTerms,List.length_map,List.length_range,size]

def factors (l : Vm.Plan) (r : Int) (ps : List Int) :=
  ps.map fun k => minus (point l r) (point l k)

theorem bases_at (hr : ps[j]? = some r₀') :
    (bases l ps)[j]? = some (product (factors l r₀' (others ps j))) := by
  rw [bases,Row.basisTerms,size,List.getElem?_map,List.getElem?_eq_getElem (by
    rw [List.length_range]; exact (List.getElem?_eq_some_iff.mp hr).choose),
    List.getElem_range,Option.map_some,at_row hr,basis_peers,List.map_map]
  rfl

#assert_axioms enum_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms basis_peers [propext, Classical.choice, Quot.sound] native []
#assert_axioms bases_at [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
