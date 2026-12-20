import Midfall.Compiler.Coverage.Flow.PcsSimInterpRun

/-! The fused MSM consumes the exact split scalars left by the quotient computation. -/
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
def splitAddr (l : Vm.Plan) := pn l.memory.quotientMptr
def splitTerm (l : Vm.Plan) := Opening.wordAt (splitAddr l)
def residue (l : Vm.Plan) := Opening.wordAt (splitAddr l + 32)
def inputs (l : Vm.Plan) : Locals :=
  [("Q_EVAL_CPTR",.literal l.proofLayout.qEvalCptr),
   ("lin_one_minus_x_n",.field (residue l)),
   ("lin_x_split",.field (splitTerm l)),
   ("x4",.field (x4At l))]

structure Head (cs : Source.Table) (l : Vm.Plan) (s : State) : Prop where
  vars : s.vars = []
  refs : Literals cs l
  x4 : InputWord s.heap (pn l.memory.x4Mptr)
  split : InputWord s.heap (splitAddr l)
  scale : InputWord s.heap (splitAddr l + 32)
  ptr : Safe (Interpolation.ptr l) 32
  stored : Opening.load s.heap (Interpolation.ptr l) = some (.lit (tag l.proofLayout.qEvalCptr))

def opened (l : Vm.Plan) (s : State) := {s with vars := inputs l}

theorem head (h : Head cs l s) :
    Raw cs ctx 62 2600 s PcsCode.head (opened l s) := by
  refine Raw.cons (Raw.init (by decide)
    (Read.input (by decide) (by decide) h.refs.x4 h.x4))
    (Raw.cons (Raw.init (by decide)
      (Read.input (by decide) (by decide) h.refs.quotient h.split)) ?_)
  let t := (s.push "x4" (.field (x4At l))).push "lin_x_split" (.field (splitTerm l))
  let u := t.push "lin_one_minus_x_n" (.field (residue l))
  have hr := Read.wordAt (s := t) (ctx := ctx) (D := 62) (d := 0)
    (by decide) (by decide) h.refs.quotient (i := 1) h.scale.1 h.scale.2
  have he : u.push "Q_EVAL_CPTR" (.literal l.proofLayout.qEvalCptr) = opened l s := by
    simp only [u,t,State.push,opened,inputs,h.vars]
  rw [← he]
  refine Raw.cons (Raw.init (by decide) hr) ?_
  exact
    (Raw.init (by decide) (Read.load (by decide)
      (Read.const (D := 63) (by decide) (by decide) h.refs.qPtr) h.ptr h.stored))

#assert_axioms head [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
