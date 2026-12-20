import Midfall.Compiler.Coverage.Flow.PcsSimMsmTotal

/-! Certify the existing polynomial comparison by tracking the factors of every generated coefficient. -/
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
inductive FactorsOf : Vm.Term → Factors → Prop where
  | one : FactorsOf (.lit 1) []
  | load (g : Nat × Nat) : FactorsOf (.load g) [g]
  | mul {a₀ b₀ : Vm.Term} {ξ η : Factors} : FactorsOf a₀ ξ → FactorsOf b₀ η → FactorsOf (.mul a₀ b₀) (ξ ++ η)

theorem FactorsOf.mono (h : FactorsOf a₀ ξ) : monomial a₀ = true := by
  induction h with
  | one => rfl
  | load => rfl
  | mul _ _ ih ih' => rw [monomial,ih,ih']; rfl

theorem FactorsOf.expand_eq (h : FactorsOf a₀ ξ) : expand a₀ = [(ξ,1)] := by
  induction h with
  | one => rfl
  | load => rfl
  | mul _ _ ih ih' => simp [expand,ih,ih',Vm.Poly.multiply,Vm.Poly.scale]

theorem FactorsOf.product (ha : FactorsOf a₀ ξ) (hb : FactorsOf b₀ η) :
    FactorsOf (times a₀ b₀) (ξ ++ η) := by
  cases ha with
  | one => rw [unit_left,List.nil_append]; exact hb
  | load g =>
    cases hb with
    | one => rw [unit_right,List.append_nil]; exact .load _
    | load => exact .mul (.load _) (.load _)
    | mul h k => exact .mul (.load _) (.mul h k)
  | mul h k =>
    cases hb with
    | one => rw [unit_right,List.append_nil]; exact .mul h k
    | load => exact .mul (.mul h k) (.load _)
    | mul h' k' => exact .mul (.mul h k) (.mul h' k')

theorem FactorsOf.same (ha : FactorsOf a₀ ξ) (hb : FactorsOf b₀ η) (h : ξ.Perm η) :
    sameCoefficient a₀ b₀ = true := by
  have he : Vm.equivalent a₀ b₀ = true := by
    simp [Vm.equivalent,expand,ha.expand_eq,hb.expand_eq,Vm.Poly.scale,Vm.Poly.collect,
      Vm.Poly.insert,h]
  simp [sameCoefficient,ha.mono,hb.mono,he]

def powerFactors (p i : Nat) : Factors := if i = 0 then [] else [(p,i)]

theorem pow_factors : FactorsOf (powTerm p i) (powerFactors p i) := by
  cases i with
  | zero => exact .one
  | succ => exact .load _

#assert_axioms FactorsOf.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms FactorsOf.expand_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms FactorsOf.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms FactorsOf.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms pow_factors [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
