import Midfall.Compiler.Coverage.Flow.PcsSimPairGenerator
import Midfall.Compiler.Coverage.Flow.PcsSimPairSum
import Midfall.Compiler.Coverage.Flow.PcsSimPairPi

/-! Block 6 copies the exact left and right pairing inputs and preserves the inverse guards, with a precise write footprint. -/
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
def rightCode (p : Nat) :=
  yexpr (yop Op.mcopy [yvar "PAIRING_RHS_MPTR",ylit p,ylit g1Bytes])

def right (l : Vm.Plan) (a : Vm.Term) (P : Point) :=
  negative l a ++ P ++ correction l

structure Output (l : Vm.Plan) (a : Vm.Term) (P : Point) (s t : State) : Prop where
  guards : t.guards = s.guards
  left : Opening.pointAt t.heap (lhs l) = some (unitPoint (pi l))
  right : Opening.pointAt t.heap (rhs l) = some (PairInputs.right l a P)
  writes : ∃ α β, Writes s.heap α (lhs l) 128 ∧ Writes α β (scratch l) 288 ∧
    Writes β t.heap (rhs l) 128

theorem done (h : Input cs l a₀ P s) (ht : Stage l s t)
    (hp : Opening.pointAt t.heap (scratch l) = some (right l a₀ P)) :
    let u := t.copy (rhs l) (right l a₀ P)
    Raw cs ctx 62 2600 t [rightCode (scratch l)] u ∧ Output l a₀ P s u.clear := by
  intro u
  have hw : Writes t.heap u.heap (rhs l) 128 := .pointAt
  have hl := hw.readPoint h.bounds.distinct ht.left
  obtain ⟨_,ha,hb⟩ := ht.writes
  exact ⟨Raw.copy (by decide)
    (Read.const (by decide) (by decide) h.refs.rhs) (Read.number (by decide) _)
    h.bounds.rhsSafe (h.bounds.temp.inside (by unfold Encloses; omega)) hp,
    ht.guards,hl,point_insert,_,_,ha,hb,hw⟩

theorem run (h : Input cs l a₀ P s) :
    ∃ t, Series cs ctx s [pcsBlock6Ast (scratch l)] t ∧ Output l a₀ P s t := by
  obtain ⟨ha,h₁⟩ := left (ctx := ctx) h
  obtain ⟨hb,h₂,hg⟩ := generator_step (ctx := ctx) h h₁
  obtain ⟨hc,h₃,hf⟩ := final_step (ctx := ctx) h h₂ hg
  obtain ⟨hd,h₄,hp⟩ := pi_step (ctx := ctx) h h₃ hf
  obtain ⟨he,ho⟩ := done (ctx := ctx) h h₄ hp
  exact ⟨_,Series.single ((((ha.append hb).append hc).append hd).append he)
    h.vars h.table,ho⟩

theorem compare_right (h : samePoint P Q = true) :
    samePoint (right l a₀ P) (right l a₀ Q) = true :=
  compare_append (compare_append compare_refl h) compare_refl

theorem Output.keep (h : Output l a₀ P s t) (ho : Protected l p n)
    (hr : Outside p n (rhs l) 128) (hn : 0 < n) :
    Still s.heap t.heap p n := by
  obtain ⟨_,_,ha,hb,hc⟩ := h.writes
  exact ((ha hn ho.1).trans (hb hn ho.2)).trans (hc hn hr)

#assert_axioms done [propext, Classical.choice, Quot.sound] native []
#assert_axioms run [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Output.keep [propext, Classical.choice, Quot.sound] native []

end
end PairInputs

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
