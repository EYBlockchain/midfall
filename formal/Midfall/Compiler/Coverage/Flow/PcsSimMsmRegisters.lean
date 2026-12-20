import Midfall.Compiler.Coverage.Flow.PcsSimMsmDeposit

/-! Track all fixed registers used by the final MSM through each linearization binding. -/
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

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}

open PcsCode (Cursor finalPass)
variable {v₂ : Vm.Execution.Value} {from_ mid to_ : Cursor}
    {A B C : State → Prop} {col : EcPoint} {dst : Nat}
structure Registers (l : Vm.Plan) (n : Nat) (val : Vm.Term) (vars : Locals) : Prop where
  modulus : get "r" vars = some R
  success : get "success" vars = none
  loose : Loose vars
  scale : get "lin_one_minus_x_n" vars = some (.field (residue l))
  split : get "lin_x_split" vars = some (.field (splitTerm l))
  value : get "v" vars = some (.field val)
  power : ∀ i, 0 < i → i ≤ n →
    get (numbered "x4_pow_" i) vars = some (.field (powTerm 3 i))

theorem bank_loose (h : Loose ls) : Loose (bank n ++ ls) := by
  induction n with
  | zero => exact h
  | succ n ih => exact loose ih

theorem equipped_registers (hn : 0 < n) :
    Registers l n a₀ (equipped l n s a₀).vars := by
  refine ⟨equipped_modulus,?_,?_,?_,?_,get_head,fun _ => equipped_power⟩
  · rw [equipped_get (by decide),active_get (by decide +kernel)]; rfl
  · cases n with
    | zero => omega
    | succ i =>
      exact loose (bank_loose (loose (loose (loose (loose (loose (by
        intro _ _ hx; cases hx)))))))
  · rw [equipped_get (by decide),active_get (by decide +kernel)]; rfl
  · rw [equipped_get (by decide),active_get (by decide +kernel)]; rfl

theorem Registers.push (h : Registers l n a₀ ls) (hx : x ∈ stems) (hn : x ≠ "x4_pow_") :
    Registers l n a₀ ((numbered x i,.free v₂)::ls) := by
  refine ⟨?_,?_,PcsSim.loose h.loose,?_,?_,?_,?_⟩
  · rw [get,ite_eq_right (numbered_static hx (by decide +kernel) _),h.modulus]
  · rw [get,ite_eq_right (numbered_static hx (by decide +kernel) _),h.success]
  · rw [get,ite_eq_right (numbered_static hx (by decide +kernel) _),h.scale]
  · rw [get,ite_eq_right (numbered_static hx (by decide +kernel) _),h.split]
  · rw [get,ite_eq_right (numbered_static hx (by decide +kernel) _),h.value]
  · intro j hp hj
    rw [get,ite_eq_right (numbered_ne hx pow_stem hn _ _),h.power j hp hj]

#assert_axioms bank_loose [propext, Classical.choice, Quot.sound] native []
#assert_axioms equipped_registers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Registers.push [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
