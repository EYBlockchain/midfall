import Midfall.Compiler.Coverage.Flow.PcsSimInterpProduct

/-! A nonempty interpolation guard encodes the complete factor list in order. -/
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


variable {i' : Nat} {ps' : List Int} {row row' : Row}
def make (l : Vm.Plan) (i : Nat) (rs : List Int) (ys : List Vm.Term) : Row :=
  ⟨(rs.map (point l)).toArray,ys.toArray,qAt i,.load (4,i)⟩

theorem size : (make l i rs as₀).points.size = rs.length := by
  rw [make]; simp

theorem toList : (make l i rs as₀).points.toList = rs.map (point l) := by
  rfl

theorem at_row (h : rs[j]? = some r₀') :
    (make l i rs as₀).points.getD j (.lit 0) = point l r₀' := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [Opening.get_at (by rw [size]; exact hi)]
  simp [make]

theorem basis_shape (hl : 1 < rs.length) (hx : a₀ ∈ (make l i rs as₀).basisTerms) :
    Shape a₀ := by
  rw [Row.basisTerms] at hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have hw := List.mem_range.mp hj
  have hr : j < rs.length := by rw [size] at hw; exact hw
  rw [at_row (List.getElem?_eq_getElem hr)]
  refine shape_product ?_ ?_
  · rw [List.length_map,Opening.peers_length _ hw,size]
    omega
  · intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact shape_minus _ _

theorem delta_shape (hx : a₀ ∈ (make l i rs as₀).deltas (x3At l)) : Shape a₀ := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact shape_dx _

theorem spine_of (rs : List Int) (h : 0 < rs.length) :
    spine ((make l i rs as₀).guard (x3At l)) = (make l i rs as₀).factors (x3At l) := by
  have all : ∀ a ∈ (make l i rs as₀).factors (x3At l), Shape a := by
    intro a ha
    rw [Row.factors,size] at ha
    split at ha
    · exact delta_shape ha
    · exact (List.mem_append.mp ha).elim delta_shape (basis_shape (by omega))
  obtain _|⟨r,rs⟩ := rs
  · cases h
  have hfirst : ∃ tail, (make l i (r :: rs) as₀).factors (x3At l) =
      minus (x3At l) (point l r) :: tail := by
    rw [Row.factors,Row.deltas,toList,List.map_cons,List.map_cons]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨tail,ht⟩ := hfirst
  rw [Row.guard,ht]
  rw [ht] at all
  rw [(unfold_product (shape_dx _) (fun _ hx => all _ (List.mem_cons_of_mem _ hx))).2]
  rfl

theorem length_factors :
    ((make l i rs as₀).factors (x3At l)).length =
      if rs.length = 1 then 1 else rs.length + rs.length := by
  simp only [Row.factors,Row.deltas,Row.basisTerms,size,toList]
  split <;> simp_all

#assert_axioms basis_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms spine_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms length_factors [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
