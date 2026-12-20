import Midfall.Compiler.Coverage.Flow.PcsSimMsmBind
import Midfall.Compiler.Coverage.Flow.PcsSimMsmLimb

/-! The generated fold advances between limbs only, leaving the query scalar live for selectors. -/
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
    {v w r₀ : Reading} {ls ks : Locals}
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

variable {env : Setup}

open Opening (byPower)
variable {rj ri : Nat}
def stride (l : Vm.Plan) (i : Nat) := if i < l.meta_.numQuotients then i else i-1

def StepAt (env : Setup) (k j i d : Nat) :=
  Current env k (coefficient j i) (running env.l (coefficient j i) (stride env.l d))

def limbStep (l : Vm.Plan) (k : Nat) :=
  PcsCode.limb l.meta_ (finalPass l.memory) (current k)

theorem limb_step (h : Assets env) (hi : i < env.l.meta_.numQuotients) :
    Course env from_ (limbStep env.l k from_ i) (expected rj ri [limb env.l i])
      (StepAt env k rj ri i) (StepAt env k rj ri (i+1)) := by
  have hw := limb_write (rj := rj) (ri := ri) (k := k) (from_ := from_) h hi
  rw [limbStep,PcsCode.limb,StepAt,StepAt,stride,ite_eq_left hi,stride]
  split
  next he =>
    have hh : i+1 < env.l.meta_.numQuotients := by
      have := bne_iff_ne.mp he
      omega
    rw [ite_eq_left hh]
    have hr := hw.append (advance_current h)
    rw [List.append_nil] at hr
    exact hr
  next he =>
    have hh : ¬ i+1 < env.l.meta_.numQuotients := by
      simp only [bne_iff_ne,not_not] at he
      omega
    rw [ite_eq_right hh,Nat.add_sub_cancel]
    exact hw

theorem limbs (h : Assets env) (hi : i ≤ env.l.meta_.numQuotients) :
    Course env from_ ((List.range i).foldl (limbStep env.l k) from_)
      (expected rj ri ((List.range i).map (limb env.l)))
      (Current env k (coefficient rj ri) (running env.l (coefficient rj ri) 0))
      (StepAt env k rj ri i) := by
  induction i with
  | zero =>
    rw [StepAt,show stride env.l 0 = 0 by simp [stride]]
    exact Course.empty
  | succ i ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.map_append,List.map_singleton,expected_append]
    exact (ih (by omega)).append (limb_step h hi)

theorem limbs_complete (h : Assets env) :
    Course env from_ ((List.range env.l.meta_.numQuotients).foldl (limbStep env.l k) from_)
      (expected rj ri ((List.range env.l.meta_.numQuotients).map (limb env.l)))
      (Current env k (coefficient rj ri) (running env.l (coefficient rj ri) 0))
      (Held k (coefficient rj ri)) :=
  (limbs h le_rfl).finish (fun _ hx => Current.held hx)

#assert_axioms limb_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms limbs [propext, Classical.choice, Quot.sound] native []
#assert_axioms limbs_complete [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
