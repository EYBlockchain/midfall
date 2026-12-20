import Midfall.Compiler.Coverage.Flow.PcsSimMsmScalar

/-! At each quotient limb, relate the running scalar to the source product without assuming associativity of symbolic syntax. -/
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
def query (k : Nat) := numbered "lin_query_scalar_" k
def current (k : Nat) := numbered "lin_cur_scalar_" k
def running (l : Vm.Plan) (a : Vm.Term) (i : Nat) :=
  byPower (times a (residue l)) (splitTerm l) i

def factors (p : Nat) : Nat → Factors
  | 0 => []
  | i+1 => factors p i ++ [(0,p)]

theorem full_factors :
    FactorsOf (fullPower (splitTerm l) i) (factors (splitAddr l) i) := by
  induction i with
  | zero => exact .one
  | succ i ih => exact ih.product (.load _)

theorem running_factors (h : FactorsOf a₀ ξ) :
    FactorsOf (running l a₀ i)
      (ξ ++ ([(0,splitAddr l+32)] ++ factors (splitAddr l) i)) := by
  induction i with
  | zero => exact h.product (.load _)
  | succ i ih =>
    simpa only [running,byPower,factors,List.append_assoc,splitTerm,Opening.wordAt] using
      ih.product (FactorsOf.load (0,splitAddr l))

theorem compare_limb :
    samePoint (scaled (running l (coefficient rj ri) i) (unitPoint (limbAddr l i)))
      (expected rj ri [limb l i]) = true := by
  apply compare_single (running_factors (pow_factors.product pow_factors))
    (pow_factors.product (pow_factors.product ((FactorsOf.load _).product full_factors)))
  rw [←List.append_assoc (powerFactors 3 rj) (powerFactors 2 ri)]
  exact List.perm_append_comm.append_right _

theorem query_stem : "lin_query_scalar_" ∈ stems := by decide +kernel
theorem current_stem : "lin_cur_scalar_" ∈ stems := by decide +kernel
theorem ne_names : current i ≠ query j :=
  numbered_ne current_stem query_stem (by decide) _ _

def HasQuery (k : Nat) (a : Vm.Term) (ls : Locals) :=
  ∃ v, get (query k) ls = some v ∧ v.value.canonical = some a

def Held (k : Nat) (a : Vm.Term) (s : State) := HasQuery k a s.vars

def Current (env : Setup) (k : Nat) (a cur : Vm.Term) (s : State) : Prop :=
  ∃ ls, Registers env.l env.n env.val ls ∧ HasQuery k a ls ∧
    s.vars = (current k,.field cur)::ls

theorem Current.held (h : Current env k a₀ b₀ s) : Held k a₀ s := by
  obtain ⟨ls,_,⟨v,hv,hc⟩,hs⟩ := h
  exact ⟨v,by rw [hs,get,ite_eq_right ne_names,hv],hc⟩

theorem Current.get (h : Current env k a₀ b₀ s) :
    PcsSim.get (current k) s.vars = some (.field b₀) := by
  obtain ⟨ls,_,_,hs⟩ := h
  rw [hs,get_head]

#assert_axioms full_factors [propext, Classical.choice, Quot.sound] native []
#assert_axioms running_factors [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_limb [propext, Classical.choice, Quot.sound] native []
#assert_axioms Current.held [propext, Classical.choice, Quot.sound] native []
#assert_axioms Current.get [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
