import Midfall.Compiler.Coverage.Flow.PcsSimPairFrame

/-! Read and negate the computed value, then scale the generator by it. -/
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
def negate := subFrom (ylit 0) (yop Op.mload [yvar "V_MPTR"])
def negative (l : Vm.Plan) (a : Vm.Term) := scaled (.neg a) (unitPoint (generator l))
def generatorCode (p : Nat) :=
  pcsMsmPair p (yvar "G1_BASE_MPTR") negate ++ [scaleCall p]
def generatorState (l : Vm.Plan) (a : Vm.Term) (t : State) :=
  (deposit t (scratch l) (unitPoint (generator l)) (.field (.neg a))).copy
    (scratch l) (negative l a)

theorem generator_step (h : Input cs l a₀ P s) (ht : Stage l s t) :
    let u := generatorState l a₀ t
    Raw cs ctx 62 2600 t (generatorCode (scratch l)) u ∧ Stage l s u ∧
      Opening.pointAt u.heap (scratch l) = some (negative l a₀) := by
  intro u
  let v := t.copy (scratch l) (unitPoint (generator l))
  have hs : Safe (scratch l) 160 :=
    h.bounds.temp.inside (by unfold Encloses; omega)
  have hg : InputPoint t.heap (generator l) :=
    ⟨h.g1.1,(ht.keep h.bounds.g1 (by decide)).pointAt h.g1.2⟩
  have hw : Writes t.heap v.heap (scratch l) 288 :=
    Writes.pointAt.widen (by unfold Encloses; omega)
  have hv := hw.load h.bounds.v.2 ((ht.keep h.bounds.v (by decide)).load h.stored)
  have hm : get "r" v.vars = some R := by
    rw [show v.vars = [] from ht.vars]; rfl
  have hf : Read ctx 0 v (slot cs 63 negate) (.field (.neg a₀)) :=
    Read.diff (ctx := ctx) (e := ylit 0) (f := yop Op.mload [yvar "V_MPTR"])
      (a₀ := .lit 0) (b₀ := a₀) (d := 0) (D := 61) (by decide) (by decide) h.refs.supply hm
      (Read.zero (by decide)) (Read.load (by decide)
        (Read.const (D := 60) (by decide) (by decide) h.refs.v) h.value hv)
  have he := Read.const (s := t) (ctx := ctx) (d := 0) (D := 63)
    (by decide) (by decide) h.refs.g1Base
  obtain ⟨hr,hu⟩ := scale h.refs h.gas ht.vars hs hg he hf
  exact ⟨hr,ht.next h.bounds rfl rfl (hu.widen (by unfold Encloses; omega)),point_insert⟩

#assert_axioms generator_step [propext, Classical.choice, Quot.sound] native []

end
end PairInputs

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
