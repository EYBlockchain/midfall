import Midfall.Compiler.Coverage.Flow.PcsSimInterpFinish

/-! Both restored banks contain the verifier's reciprocal terms at their source offsets. -/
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


open PcsCode (invName prefixProducts)
variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}
structure Inverted (l : Vm.Plan) (rs : List Int) (v : Reading) (ds bs : List Vm.Term) (s : State) :
    Prop where
  active : Active l rs v s
  dxInv : ∀ ⦃j x⦄, ds[j]? = some x → get (numbered "dx_inv_" j) s.vars = some (.field x)
  lbInv : ∀ ⦃j x⦄, bs[j]? = some x → get (numbered "lbasis_inv_" j) s.vars = some (.field x)

theorem Inverted.more (h : Inverted l rs v ds bs' s)
    (hc : Fresh ls) (hd : ∀ j, Apart (numbered "dx_inv_" j) ls)
    (hl : ∀ j, Apart (numbered "lbasis_inv_" j) ls) :
    Inverted l rs v ds bs' (extend s ls) :=
  ⟨h.active.more hc,fun j _ hj => (hd j).get.trans (h.dxInv hj),
    fun j _ hj => (hl j).get.trans (h.lbInv hj)⟩

theorem Inverted.push (h : Inverted l rs v ds bs' s) (hx : x ∉ fixed) (hs : stem x ∉ stems) :
    Inverted l rs v ds bs' (s.push x w) :=
  h.more (.single hx hs .nil) (fun _ => .cons (numbered_static dxi hs _) .nil)
    (fun _ => .cons (numbered_static lbi hs _) .nil)

theorem done_get (h : (batch (pack l ps) a₀)[i]? = some b₀) :
    get (invName ps.length i) (done l ps s a₀).vars = some (.field b₀) := by
  have hh := suffix_get (i := 0) (n := ps.length) (ls :=
    ((full l ps s).push "bq" (.field (first (pack l ps) a₀).1)).vars) h
  rw [Nat.zero_add] at hh
  exact hh

def dxTerms (l : Vm.Plan) (ps : List Int) (q : Vm.Term) :=
  (batch (pack l ps) q).take ps.length
def lbTerms (l : Vm.Plan) (ps : List Int) (q : Vm.Term) :=
  (batch (pack l ps) q).drop ps.length

theorem dx_size : (dxTerms l ps a₀).length = ps.length := by
  rw [dxTerms,List.length_take,batch_size,pack_size,PcsText.batch_length,min_eq_left (by omega)]

theorem lb_size : (lbTerms l ps a₀).length = ps.length := by
  rw [lbTerms,List.length_drop,batch_size,pack_size,PcsText.batch_length,Nat.add_sub_cancel]

theorem inverted (h : Packed l rs ps v s) :
    Inverted l rs v (dxTerms l ps a₀) (lbTerms l ps a₀) (done l ps s a₀) := by
  refine ⟨during_active h,?_,?_⟩
  · intro j x hj
    have hh := (List.getElem?_eq_some_iff.mp hj).choose
    rw [dx_size] at hh
    rw [dxTerms,List.getElem?_take,ite_eq_left hh] at hj
    have hv := done_get (s := s) hj
    rwa [invName,ite_eq_left hh] at hv
  · intro j x hj
    rw [lbTerms,List.getElem?_drop] at hj
    have hv := done_get (s := s) hj
    rwa [invName,ite_eq_right (by omega),Nat.add_sub_cancel_left] at hv

#assert_axioms done_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms dx_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms lb_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms inverted [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
