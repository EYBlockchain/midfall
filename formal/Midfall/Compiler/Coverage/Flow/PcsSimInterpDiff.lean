import Midfall.Compiler.Coverage.Flow.PcsSimInterpRead
import Midfall.Compiler.Coverage.Flow.PcsSimInterpHead

/-! Initialize the differences in the exact source order, preserving the outer register frame. -/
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

open PcsCode (difference)
theorem dx : "dx_" ∈ stems := by decide +kernel
theorem lb : "lbasis_" ∈ stems := by decide +kernel

def deltas (l : Vm.Plan) (ps : List Int) := ps.map fun r => minus (x3At l) (point l r)

theorem deltas_eq : (make l i ps as₀).deltas (x3At l) = deltas l ps := by
  rw [Row.deltas,toList,List.map_map]
  rfl

theorem deltas_at (hp : ps[j]? = some r₀') :
    (deltas l ps)[j]? = some (minus (x3At l) (point l r₀')) := by
  rw [deltas,List.getElem?_map,hp]; rfl

theorem deltas_length : (deltas l ps).length = ps.length := by rw [deltas,List.length_map]

def bank (s : State) (x : String) (ts : List Vm.Term) (n : Nat) := extend s (fields x (ts.take n))

theorem bank_empty : bank s x as₀ 0 = s := rfl
theorem bank_full : bank s x as₀ as₀.length = extend s (fields x as₀) := by
  rw [bank,List.take_length]

theorem bank_succ (hv : as₀[i]? = some a₀) :
    bank s x as₀ (i+1) = (bank s x as₀ i).push (numbered x i) (.field a₀) := by
  have hi := (List.getElem?_eq_some_iff.mp hv).choose
  rw [bank,bank,List.take_add_one,hv,Option.toList_some,fields_push,
    List.length_take,min_eq_left hi.le,extend_cons]

theorem differences (ha : Supply Typing.common cs) (h : Active l rs v s)
    (hp : ps ⊆ rs) :
    Raw cs ctx 61 2000 s ((enumIdx ps).map (difference rs))
      (extend s (fields "dx_" (deltas l ps))) := by
  rw [←bank_full,deltas_length]
  apply Raw.enumerate (bank s "dx_" (deltas l ps)) (by decide)
  intro j r hr
  rw [bank_succ (deltas_at hr)]
  have ht : Active l rs v (bank s "dx_" (deltas l ps) j) :=
    h.more (.fields dx (by decide))
  exact Raw.init (by decide) (ht.diff ha (hp (List.mem_of_getElem? hr)))

#assert_axioms deltas_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms bank_succ [propext, Classical.choice, Quot.sound] native []
#assert_axioms differences [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
