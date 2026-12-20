import Midfall.Compiler.Coverage.Flow.PcsSimPairFrame

/-! Compute the one-pair pi correction and append it to the partial right-hand side. -/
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
def piCode (p : Nat) :=
  pcsMsmPair (p+128) (yvar "PI_MPTR") (yop Op.mload [yvar "X3_MPTR"]) ++
    [scaleCall (p+128),sumCall p]

def correction (l : Vm.Plan) := scaled (x3At l) (unitPoint (pi l))

def piState (l : Vm.Plan) (P : Point) (t : State) :=
  let v := deposit t (scratch l+128) (unitPoint (pi l)) (.field (x3At l))
  (v.copy (scratch l+128) (correction l)).copy (scratch l) (P ++ correction l)

theorem pi_step (h : Input cs l a₀ Q s) (ht : Stage l s t)
    (hp : Opening.pointAt t.heap (scratch l) = some P) :
    let u := piState l P t
    Raw cs ctx 62 2600 t (piCode (scratch l)) u ∧ Stage l s u ∧
      Opening.pointAt u.heap (scratch l) = some (P ++ correction l) := by
  intro u
  let v := t.copy (scratch l+128) (unitPoint (pi l))
  have hs : Safe (scratch l+128) 160 :=
    h.bounds.temp.inside (by unfold Encloses; omega)
  have hg : InputPoint t.heap (pi l) :=
    ⟨h.pi.1,(ht.keep h.bounds.pi (by decide)).pointAt h.pi.2⟩
  have hw : Writes t.heap v.heap (scratch l) 288 :=
    Writes.pointAt.widen (by unfold Encloses; omega)
  have hx : InputWord v.heap (pn l.memory.x3Mptr) :=
    ⟨h.x3.1,hw.load h.bounds.x3.2 ((ht.keep h.bounds.x3 (by decide)).load h.x3.2)⟩
  have hf := Read.input (s := v) (ctx := ctx) (d := 0) (D := 62)
    (by decide) (by decide) h.refs.x3 hx
  have he := Read.const (s := t) (ctx := ctx) (d := 0) (D := 63)
    (by decide) (by decide) h.refs.pi
  obtain ⟨hr,hu⟩ := scale h.refs h.gas ht.vars hs hg he hf
  let w := (deposit t (scratch l+128) (unitPoint (pi l)) (.field (x3At l))).copy
    (scratch l+128) (correction l)
  have hv : Raw cs ctx 62 2600 w [sumCall (scratch l)] u :=
    plus h.refs h.gas (s := w) ht.vars (h.bounds.temp.inside (by unfold Encloses; omega))
      (hu.readPoint (Or.inl le_rfl) hp) point_insert
  have hw' : Writes w.heap u.heap (scratch l) 128 := .pointAt
  exact ⟨hr.append hv,ht.next h.bounds rfl rfl
    ((hu.widen (by unfold Encloses; omega)).trans
      (hw'.widen (by unfold Encloses; omega))),point_insert⟩

#assert_axioms pi_step [propext, Classical.choice, Quot.sound] native []

end
end PairInputs

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
