import Midfall.Compiler.Coverage.Flow.PcsSimPairFrame

/-! Add the fused commitment to the point at the start of scratch. -/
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


namespace PairInputs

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
    {us vs : Locals}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}

open Fused (compare_append compare_refl deposit deposit_writes finalAddr vAddr)
def finalCode (p : Nat) :=
  [ yexpr (yop Op.mcopy [ylit (p+128),yvar "FINAL_COM_MPTR",ylit g1Bytes])
  , sumCall p ]
def finalState (l : Vm.Plan) (P Q : Point) (t : State) :=
  (t.copy (scratch l+128) Q).copy (scratch l) (P ++ Q)

theorem final_step (h : Input cs l a₀ Q s) (ht : Stage l s t)
    (hp : Opening.pointAt t.heap (scratch l) = some P) :
    let u := finalState l P Q t
    Raw cs ctx 62 2600 t (finalCode (scratch l)) u ∧ Stage l s u ∧
      Opening.pointAt u.heap (scratch l) = some (P ++ Q) := by
  intro u
  let v := t.copy (scratch l+128) Q
  have hh : Safe (scratch l+128) 128 := h.bounds.temp.inside (by unfold Encloses; omega)
  have hc : Raw cs ctx 62 2600 t
      [yexpr (yop Op.mcopy [ylit (scratch l+128),yvar "FINAL_COM_MPTR",ylit g1Bytes])] v :=
    Raw.copy (by decide)
      (Read.number (by decide) _) (Read.const (by decide) (by decide) h.refs.finalCom)
      hh h.final ((ht.keep h.bounds.final (by decide)).pointAt h.saved)
  have hw : Writes t.heap v.heap (scratch l+128) 128 := .pointAt
  have hv : Raw cs ctx 62 2600 v [sumCall (scratch l)] u :=
    plus h.refs h.gas ht.vars (h.bounds.temp.inside (by unfold Encloses; omega))
      (hw.readPoint (Or.inl le_rfl) hp) point_insert
  have hw' : Writes v.heap u.heap (scratch l) 128 := .pointAt
  exact ⟨hc.cons hv,ht.next h.bounds rfl rfl
    ((hw.widen (by unfold Encloses; omega)).trans
      (hw'.widen (by unfold Encloses; omega))),point_insert⟩

#assert_axioms final_step [propext, Classical.choice, Quot.sound] native []

end
end PairInputs

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
