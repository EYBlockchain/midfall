import Midfall.Compiler.Coverage.Flow.PcsSimInterpPack

/-! The reverse loop builds an increasing list of named inverse registers over the saved partial products. -/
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
theorem inv_atom (n i : Nat) : atom (invName n i) = true := by
  unfold invName
  split
  · exact PcsText.suffix_atom dxi _
  · exact PcsText.suffix_atom lbi _

theorem inv_inj : Function.Injective (invName n) := by
  intro i j h
  unfold invName at h
  split at h <;> split at h
  · exact ((PcsText.inj dxi dxi).mp h).2
  · exact (numbered_ne dxi lbi (by decide) _ _ h).elim
  · exact (numbered_ne lbi dxi (by decide) _ _ h).elim
  · have := ((PcsText.inj lbi lbi).mp h).2; omega

def suffix (n i : Nat) : List Vm.Term → Locals
  | [] => []
  | x :: xs => (invName n i,.field x) :: suffix n (i+1) xs

theorem suffix_get (hx : as₀[j]? = some a₀) :
    get (invName n (i+j)) (suffix n i as₀ ++ ls) = some (.field a₀) := by
  induction as₀ generalizing i j with
  | nil => simp at hx
  | cons x xs ih =>
    rw [suffix,List.cons_append]
    cases j with
    | zero => cases hx; exact get_head
    | succ j =>
      rw [get_next (fun h => by have := inv_inj h; omega),show i + j.succ = i+1+j by omega]
      exact ih hx

theorem suffix_fresh : Fresh (suffix n i as₀) := by
  induction as₀ generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    rw [suffix,invName]
    split
    · exact .numbered dxi (by decide) ih
    · exact .numbered lbi (by decide) ih

theorem suffix_static (h : stem x ∉ stems) : Apart x (suffix n i as₀) := by
  induction as₀ generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    rw [suffix,invName]
    split
    · exact .cons (Ne.symm (numbered_static dxi h _)) ih
    · exact .cons (Ne.symm (numbered_static lbi h _)) ih

theorem suffix_number (h : x ∈ stems) (hd : x ≠ "dx_inv_") (hl : x ≠ "lbasis_inv_") :
    Apart (numbered x j) (suffix n i as₀) := by
  induction as₀ generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    rw [suffix,invName]
    split
    · exact .cons (numbered_ne h dxi hd _ _) ih
    · exact .cons (numbered_ne h lbi hl _ _) ih

#assert_axioms inv_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_number [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
