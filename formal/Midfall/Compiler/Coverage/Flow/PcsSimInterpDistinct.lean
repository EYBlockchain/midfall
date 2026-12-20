import Midfall.Compiler.Coverage.Flow.PcsSimInterpShape

/-! Guard equality implies equality of the point list. Distinct indices in the compiler's ordered point sets correspond to distinct lists. -/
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

theorem difference_inj (l : Vm.Plan) : Function.Injective (minus (x3At l) ∘ point l) := by
  intro i j h
  change Vm.Term.add (x3At l) (.neg (point l i)) =
    Vm.Term.add (x3At l) (.neg (point l j)) at h
  exact point_inj l (Vm.Term.neg.inj (Vm.Term.add.inj h).2)

theorem first_factors :
    ((make l i rs as₀).factors (x3At l)).take rs.length =
      rs.map (minus (x3At l) ∘ point l) := by
  rw [Row.factors,Row.deltas,toList,List.map_map]
  split
  · rw [List.take_of_length_le (by rw [List.length_map])]
  · rw [List.take_append_of_le_length (by rw [List.length_map]),
      List.take_of_length_le (by rw [List.length_map])]

theorem guard_distinct (h : 0 < rs.length) (h' : 0 < ps.length)
    (he : (make l i rs as₀).guard (x3At l) = (make l j ps bs₀).guard (x3At l)) :
    rs = ps := by
  have hf := (spine_of rs h).symm.trans ((congrArg spine he).trans (spine_of ps h'))
  have hl := congrArg List.length hf
  rw [length_factors,length_factors] at hl
  have hh : rs.length = ps.length := by split_ifs at hl <;> omega
  have ht := congrArg (List.take rs.length) hf
  rw [first_factors,hh,first_factors] at ht
  exact List.map_injective_iff.mpr (difference_inj l) ht

variable {qs : List Generator.Query} {rows : List (List Int)} {ix iy : List Nat}

theorem retrieve_unique (hn : rs.Nodup) (h : Pcs.Retrieval rs ix ps)
    (h' : Pcs.Retrieval rs iy ps) : ix = iy := by
  induction h generalizing iy with
  | nil => cases h'; rfl
  | cons hi _ ih =>
    cases h' with
    | cons hj hh =>
      obtain ⟨_,hi⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨_,hj⟩ := List.getElem?_eq_some_iff.mp hj
      rw [hn.getElem_inj_iff.mp (hi.trans hj.symm),ih hh]

theorem matches_unique (h : PcsProof.Matches qs rows) : rows.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  have hi := i.isLt.trans_le h.size.le
  have hj := j.isLt.trans_le h.size.le
  obtain ⟨x,hx⟩ := (Pcs.catalog _).all hi
  obtain ⟨y,hy⟩ := (Pcs.catalog _).all hj
  obtain ⟨u,hu,hu'⟩ := h.get _ hx
  obtain ⟨v,hv,hv'⟩ := h.get _ hy
  rw [List.getElem?_eq_getElem i.isLt] at hu'
  rw [List.getElem?_eq_getElem j.isLt] at hv'
  have hu₀ : u = v := (Option.some.inj hu').symm.trans (he.trans (Option.some.inj hv'))
  subst v
  have hp := retrieve_unique (Pcs.first_nd _) hu hv
  have hh := Pcs.injective_on (Pcs.catalog _).primary hx hy hp
  exact Fin.ext (congrArg Prod.snd hh)

#assert_axioms guard_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms matches_unique [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
