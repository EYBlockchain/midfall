import Midfall.Compiler.Coverage.Flow.PcsSimMsmProduct

/-! Products accumulated in x1-first order are recognized by the verifier's x4-first comparison. -/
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
theorem compare_refl : samePoint P P = true := by
  induction P with
  | nil => rfl
  | cons p ps ih => simp [samePoint,sameCoefficient,ih]

theorem compare_append (hp : samePoint P X = true) (hq : samePoint Q Y = true) :
    samePoint (P ++ Q) (X ++ Y) = true := by
  induction P generalizing X with
  | nil =>
    cases X with
    | nil => exact hq
    | cons => cases hp
  | cons p ps ih =>
    cases X with
    | nil => cases hp
    | cons x xs =>
      simp only [samePoint,Bool.and_eq_true] at hp
      simp only [List.cons_append,samePoint,Bool.and_eq_true]
      exact ⟨hp.1,ih hp.2⟩

theorem single_scale : scaled a₀ (unitPoint p) = [(p,a₀)] := by
  simp [scaled,unitPoint,unit_right]

theorem scaled_append : scaled a₀ (P ++ Q) = scaled a₀ P ++ scaled a₀ Q :=
  List.map_append

theorem compare_single (ha : FactorsOf a₀ ξ) (hb : FactorsOf b₀ η) (h : ξ.Perm η) :
    samePoint (scaled a₀ (unitPoint p)) [(p,b₀)] = true := by
  simp [single_scale,samePoint,ha.same hb h]

def expected (j i : Nat) (P : Point) :=
  scaled (powTerm 3 j) (scaled (powTerm 2 i) P)

def factor (j i : Nat) (a : Vm.Term) :=
  times (powTerm 3 j) (times (powTerm 2 i) a)

def coefficient (j i : Nat) := times (powTerm 2 i) (powTerm 3 j)

theorem expected_append : expected j i (P ++ Q) = expected j i P ++ expected j i Q := by
  rw [expected,scaled_append,scaled_append]; rfl

theorem compare_product (h : FactorsOf a₀ ξ) :
    samePoint (scaled (times (coefficient j i) a₀) (unitPoint p))
      (expected j i [(p,a₀)]) = true := by
  apply compare_single ((pow_factors.product pow_factors).product h)
    (pow_factors.product (pow_factors.product h))
  rw [←List.append_assoc]
  exact (List.perm_append_comm).append_right _

theorem compare_unit :
    samePoint (scaled (coefficient j i) (unitPoint p)) (expected j i (unitPoint p)) = true := by
  rw [←unit_right (coefficient j i)]
  exact compare_product .one

#assert_axioms compare_refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms single_scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_product [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_unit [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
