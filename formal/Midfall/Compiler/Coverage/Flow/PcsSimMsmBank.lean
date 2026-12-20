import Midfall.Compiler.Coverage.Flow.PcsSimMsmHead

/-! Full-precision accumulator and numbered masked powers coexist without shadowing. -/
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


namespace Fused

noncomputable section

open Opening (x3At x4At fullPower powTerm qAt weights qTerms dot vTerm Row Point unitPoint scaled)
open Interpolation (unit_left unit_right)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β γ : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}
def full (l : Vm.Plan) : Nat → Reading
  | 0 => .known 1
  | i+1 => .field (fullPower (x4At l) (i+1))

def bank : Nat → Locals
  | 0 => []
  | i+1 => (numbered "x4_pow_" (i+1),.field (powTerm 3 (i+1)))::bank i

theorem pow_stem : "x4_pow_" ∈ stems := by decide +kernel

theorem bank_get (hp : 0 < i) (hi : i ≤ n) :
    get (numbered "x4_pow_" i) (bank n ++ ls) = some (.field (powTerm 3 i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bank,List.cons_append]
    by_cases h : i = n+1
    · subst i; exact get_head
    · rw [get,ite_eq_right (numbered_inj pow_stem (Ne.symm h))]
      exact ih (by omega)

theorem bank_apart (h : stem x ∉ stems) : Apart x (bank n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons (Ne.symm (numbered_static pow_stem h _)) ih

def active (l : Vm.Plan) (n i : Nat) : Locals :=
  bank n ++ ("x4_pow_full",full l i)::inputs l

theorem active_get (h : stem x ∉ stems) :
    get x (active l n i) = get x (("x4_pow_full",full l i)::inputs l) :=
  (bank_apart h).get

theorem active_set :
    set "x4_pow_full" (full l (i+1)) (active l n i) = some (active l n (i+1)) :=
  (bank_apart (by decide +kernel : stem "x4_pow_full" ∉ stems)).set set_head

theorem active_modulus : get "r" (active l n i) = some R := by
  rw [active_get (by decide +kernel)]; rfl

theorem full_canonical :
    (full l i).value.canonical = some (fullPower (x4At l) i) := by
  cases i with
  | zero => exact Interpolation.one_canonical
  | succ => rfl

#assert_axioms bank_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms active_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms active_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms full_canonical [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
