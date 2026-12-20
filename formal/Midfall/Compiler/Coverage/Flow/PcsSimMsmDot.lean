import Midfall.Compiler.Coverage.Flow.PcsSimMsmBank

/-! The unrolled initialization, proof queries and final evaluation agree with the source dot product. -/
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
def subtotal (i : Nat) := dot (qTerms i) (weights 3 i)

theorem weighted (x : Vm.Term) (n : Nat) :
    dot (qTerms n ++ [x]) (weights 3 (n+1)) =
      plus (subtotal n) (times x (powTerm 3 n)) := by
  have hw : weights 3 (n+1) = weights 3 n ++ [powTerm 3 n] := by
    rw [weights,List.range_succ,List.map_append,List.map_singleton]; rfl
  have hl : (qTerms n).length = (weights 3 n).length := by simp [qTerms,weights]
  rw [dot,hw,List.zip_append hl,List.foldl_append]
  rfl

theorem subtotal_first : subtotal 1 = qAt 0 := by
  change plus (.lit 0) (times (qAt 0) (.lit 1)) = qAt 0
  rw [unit_right]
  rfl

theorem subtotal_next :
    subtotal (i+1) = plus (subtotal i) (times (qAt i) (powTerm 3 i)) := by
  have h : qTerms (i+1) = qTerms i ++ [qAt i] := by
    rw [qTerms,List.range_succ,List.map_append,List.map_singleton]; rfl
  rw [subtotal,h,weighted]

theorem total : vTerm n a₀ = plus (subtotal n) (times a₀ (powTerm 3 n)) :=
  weighted _ _

structure Queries (ctx : Context) (l : Vm.Plan) (n : Nat) : Prop where
  bound : ∀ i, i < n → l.proofLayout.qEvalCptr+i*wordBytes < 2^256
  cells : ∀ i, i < n → ctx.calldata.lookup (l.proofLayout.qEvalCptr+i*wordBytes) = some (qAt i)

theorem Queries.first (h : Queries ctx l n) (hn : 0 < n) :
    l.proofLayout.qEvalCptr < 2^256 ∧
    ctx.calldata.lookup l.proofLayout.qEvalCptr = some (qAt 0) := by
  simpa only [Nat.zero_mul,Nat.add_zero] using And.intro (h.bound 0 hn) (h.cells 0 hn)

#assert_axioms weighted [propext, Classical.choice, Quot.sound] native []
#assert_axioms subtotal_first [propext, Classical.choice, Quot.sound] native []
#assert_axioms subtotal_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Queries.first [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
