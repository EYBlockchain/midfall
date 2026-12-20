import Midfall.Compiler.Coverage.Flow.PcsSimInterpRows

/-! Resolve the interpreter's inverse and calldata maps, including collisions across arbitrary point group sizes. -/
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

open Midfall.Generator.Certified Midfall.Assumptions Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {rows : List Row} {vk : Key} {pro : Opening.Program} {o : CertOut}
    {δ : Fr r} {blind : Nat} {chunks : Array Nat} {cfg : VerifierMemoryLayoutConfig}
theorem Indexed.row_at (h : Indexed l out bs rows) (hi : rows[i]? = some row) :
    ∃ rs es, out.pointSets[i]? = some rs ∧ bs[i]? = some es ∧ row = actual l bs i rs es := by
  have hc := (List.getElem?_eq_some_iff.mp hi).choose
  rw [h.size] at hc
  have he : i < bs.length := by rw [h.plan.groups.size]; exact hc
  have hr := List.getElem?_eq_getElem hc
  have hb := List.getElem?_eq_getElem he
  exact ⟨_,_,hr,hb,Option.some.inj (hi.symm.trans (h.group hr hb))⟩

theorem Indexed.identical (h : Indexed l out bs rows) (hi : rows[i]? = some row)
    (hj : rows[j]? = some row') (he : row.guard (x3At l) = row'.guard (x3At l)) :
    i = j := by
  obtain ⟨rs,_,hri,_,rfl⟩ := h.row_at hi
  obtain ⟨ys,_,hrj,_,rfl⟩ := h.row_at hj
  have hd := h.plan.indexed.rows
  have hq := guard_distinct (hd rs (List.mem_of_getElem? hri)).1
    (hd ys (List.mem_of_getElem? hrj)).1 he
  obtain ⟨_,hri⟩ := List.getElem?_eq_some_iff.mp hri
  obtain ⟨_,hrj⟩ := List.getElem?_eq_some_iff.mp hrj
  exact h.unique.getElem_inj_iff.mp (hri.trans (hq.trans hrj.symm))

theorem Indexed.lookup (h : Indexed l out bs rows)
    (hm : ctx.inverses = rows.map (fun r => (r.guard (x3At l),r.inverse))) (hr : row ∈ rows) :
    ctx.inverses.lookup (row.guard (x3At l)) = some row.inverse := by
  rw [hm]
  apply lookup_eq
  · exact List.mem_map.mpr ⟨row,hr,rfl⟩
  intro x y he hx
  obtain ⟨r,hr',hh⟩ := List.mem_map.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr'
  have eq := h.identical hj hi hx
  subst j
  rw [Option.some.inj (hj.symm.trans hi)]

theorem calldata (h : ctx.calldata = (List.range n).map (fun i => (p+32*i,qAt i)))
    (hi : i < n) :
    ctx.calldata.lookup (p+32*i) = some (qAt i) := by
  rw [h]
  apply lookup_eq
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  intro x y he hx
  obtain ⟨j,hj,hh⟩ := List.mem_map.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  have eq : j = i := by omega
  rw [eq]

#assert_axioms Indexed.identical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Indexed.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms calldata [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
