import Midfall.Compiler.Coverage.Flow.PcsSimInterpVars
import Midfall.Compiler.Coverage.Flow.PcsSimSlotArithmetic

/-! The interpolation prologue loads both challenges, the proof cursor and the exact rotation vector saved by the walks. -/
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


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}

open PcsCode (rotLocal)
open Walkers (Placed baseAddr)

def enter : Body :=
  [ ylet "x2" (yop Op.mload [yvar "X2_MPTR"])
  , ylet "x3" (yop Op.mload [yvar "X3_MPTR"])
  , ylet "f_eval" (ylit 0)
  , ylet "Q_EVAL_CPTR" (yop Op.mload [yvar "Q_EVAL_CPTR_MPTR"]) ]

def ptr (l : Vm.Plan) := pn l.memory.qEvalCptrMptr
def start (l : Vm.Plan) (s : State) := {s with vars := inputs l (.known 0)}
def running (l : Vm.Plan) (rs : List Int) (s : State) (v : Reading) :=
  {s with vars := frame l rs v}

structure Input (cs : Source.Table) (l : Vm.Plan) (rs : List Int) (s : State) : Prop where
  vars : s.vars = []
  refs : Literals cs l
  x2 : InputWord s.heap (pn l.memory.x2Mptr)
  x3 : InputWord s.heap (pn l.memory.x3Mptr)
  qPtr : Safe (ptr l) 32
  stored : Opening.load s.heap (ptr l) = some (.lit (tag l.proofLayout.qEvalCptr))
  bound : Safe (baseAddr l) (rs.length*32)
  cells : ∀ r ∈ rs, Placed l rs s r
  distinct : rs.Nodup

theorem entry_words (h : Input cs l rs s) :
    Raw cs ctx 62 2600 s enter (start l s) := by
  refine Raw.cons (Raw.init (by decide) (Read.input (by decide) (by decide) h.refs.x2 h.x2))
    (Raw.cons (Raw.init (by decide) (Read.input (by decide) (by decide) h.refs.x3 h.x3))
    (Raw.cons (Raw.init (v := .known 0) (by decide) (Read.number (by decide) _)) ?_))
  let t := ((s.push "x2" (.field (x2At l))).push "x3" (.field (x3At l))).push "f_eval" (.known 0)
  have he : t.push "Q_EVAL_CPTR" (.literal l.proofLayout.qEvalCptr) = start l s := by
    simp only [t,State.push,start,inputs,h.vars]
  rw [← he]
  exact Raw.init (by decide) (Read.load (by decide)
    (Read.const (D := 63) (by decide) (by decide) h.refs.qPtr) h.qPtr h.stored)

theorem load_points (h : Input cs l rs s) :
    Raw cs ctx 62 2600 (start l s) ((enumIdx rs).map rotLocal) (running l rs s (.known 0)) := by
  let state := fun i => extend (start l s) (fields "rot_pt_" ((rs.map (point l)).take i))
  have hend : running l rs s (.known 0) = state rs.length := by
    rw [show state rs.length =
      extend (start l s) (fields "rot_pt_" (rs.map (point l))) from by
        simp [state,List.take_of_length_le]]
    rfl
  rw [hend]
  apply Raw.enumerate state (by decide)
  intro j r hr
  have hj := (List.getElem?_eq_some_iff.mp hr).choose
  have hidx : rs.idxOf r = j := by
    rw [←(List.getElem?_eq_some_iff.mp hr).choose_spec,h.distinct.idxOf_getElem]
  have hs := h.cells r (List.mem_of_getElem? hr)
  rw [Placed,hidx] at hs
  have he : state (j+1) = (state j).push (numbered "rot_pt_" j) (.field (point l r)) := by
    simp only [state,List.take_add_one,List.getElem?_map,hr,Option.map_some,Option.toList_some,
      fields_push,List.length_take,List.length_map,min_eq_left hj.le]
    rfl
  rw [he]
  exact Raw.init (by decide) (Read.wordAt (D := 62) (by decide) (by decide) h.refs.rot
    (cell_safe h.bound hj) hs)

theorem begin_block (h : Input cs l rs s) :
    Raw cs ctx 62 2600 s (enter ++ (enumIdx rs).map rotLocal) (running l rs s (.known 0)) :=
  (entry_words h).append (load_points h)

#assert_axioms entry_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms begin_block [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
