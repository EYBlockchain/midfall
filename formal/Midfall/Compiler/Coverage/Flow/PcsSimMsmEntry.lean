import Midfall.Compiler.Coverage.Flow.PcsSimMsmSelectors

/-! One commitment skips the identity, expands a linearization into limbs and selectors, or deposits a single ordinary point. -/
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
def expandAt (l : Vm.Plan) (k : Nat) :=
  PcsCode.expansion l.meta_ l.data (finalPass l.memory) k (query k) (current k)

theorem expansion (h : Assets env) :
    Course env (k,[]) (expandAt env.l k)
      (expected j i (linear env.l))
      (Current env k (coefficient j i) (running env.l (coefficient j i) 0)) Any := by
  let first := (List.range env.l.meta_.numQuotients).foldl (limbStep env.l k) (k,[])
  have hs := selectors (k := k) (rj := j) (ri := i) (from_ := (first.1,[])) h
    (xs := enumIdx env.l.meta_.simpleSelectorCols) (List.Subset.refl _)
  rw [Pcs.Render.enum] at hs
  rw [linear,expected_append]
  exact ((limbs_complete h).append (hs.prefixed (a := first.2))).finish (fun _ _ => trivial)

def one (l : Vm.Plan) (j : Nat) := PcsCode.step l.meta_ l.data (finalPass l.memory) j

theorem step (h : Assets env) (hj : j < env.n) (hi : i < env.m)
    (hc : sourceOf env entry.comm) :
    Course env from_ (one env.l j from_ (i,entry))
      (expected j i (source env.l entry.comm)) Any Any := by
  rw [sourceOf] at hc
  rw [one,PcsCode.step]
  by_cases hz : ecPointBeq entry.comm g1Identity = true
  · rw [ite_eq_left hz] at hc
    rw [ite_eq_left hz,hc]
    exact Course.empty
  rw [ite_eq_right hz] at hc
  rw [ite_eq_right hz]
  by_cases hl : ecPointBeq entry.comm (linearizationComm env.l.data) = true
  · rw [ite_eq_left hl] at hc
    rw [ite_eq_left hl,hc]
    exact (bind_query h hj hi).append (expansion (k := from_.1) h).prefixed
  rw [ite_eq_right hl] at hc
  rw [ite_eq_right hl]
  obtain ⟨p,hp,he,hq⟩ := hc
  rw [hp]
  exact ordinary h hj hi he hq

#assert_axioms expansion [propext, Classical.choice, Quot.sound] native []
#assert_axioms step [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
