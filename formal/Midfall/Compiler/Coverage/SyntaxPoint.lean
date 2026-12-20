import Midfall.Compiler.Coverage.SyntaxRawBlock
import Midfall.Compiler.Coverage.SyntaxLoadScope
import Midfall.Compiler.PointCheck.Program

/-! Validation preflight. Every literal offset follows from PointCheck.Shape,
including scratch plus 128, and the public emitted lines preserve this scope. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

open PointCheck (inner longEnough loop point scratch limit fPos piPos)
open Direct (num)
open Scope.Grammar (body)
variable {pv : PlanView} {cs : Table} {extra : Prototypes}

def points : Body :=
  [.block ([longEnough 0,loop 0 0 0] ++ point 0 (num 0) ++ point 0 (num 0))]

theorem point_shape (h : PointCheck.Shape pv) : shape 64 (PointCheck.body pv) = shape 64 points := by
  have he := h.2.2.2.2.2.2.1
  have hv := h.2.2.2.2.2.2.2.2.1
  have hp : scratch pv < 2^256 := by omega
  have hw : scratch pv + 128 < 2^256 := by omega
  have hf : fPos pv < 2^256 := by unfold limit piPos at he; omega
  have hi : piPos pv < 2^256 := by unfold limit at he; omega
  have ht : PointCheck.stop pv < 2^256 := by unfold fPos at hf; omega
  have hs : PointCheck.start pv < 2^256 := by unfold PointCheck.stop at ht; omega
  simp only [PointCheck.body,PointCheck.inner,points,longEnough,loop,point,PointCheck.copy,PointCheck.zero,
    PointCheck.test,PointCheck.call,PointCheck.init,PointCheck.cond,num,shape_append,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,
    lit_num he,lit_num hp,lit_num hw,lit_num hf,lit_num hi,lit_num ht,lit_num hs]
  all_goals rfl

theorem point_ok (h : PointCheck.Shape pv) (s : Supply common cs) (he : Optional extra)
    (p : Decider.Shell.Pin) (c : Bool) : Chunk (frame cs p c extra active) (PointCheck.body pv) :=
  Chunk.of_seq (bridge_loading s he p c)
    (seq_of_shape (d := 63) (point_shape h) (by cases c <;> decide +kernel))

theorem point_roundtrip (h : PointCheck.Shape pv) : Roundtrip (PointCheck.body pv) :=
  roundtrip (γ := .root [] []) (a := []) (cs := []) (by decide +kernel) (by decide +kernel)
    ⟨by simp,by simp⟩ (region_of_shape (point_shape h) (by decide +kernel))

theorem point_lines (h : PointCheck.Shape pv) :
    Piece (Direct.indent (PointCheck.lines pv) ++ "\n").toList (body (PointCheck.body pv)) := by
  have hf := (point_roundtrip h).printed (.block (PointCheck.inner pv)) List.mem_cons_self
  have row := hf 0 12 (Print.newline 0)
  rw [Print.display_zero] at row
  rw [PointCheck.lines,String.toList_append,Print.indent,List.append_assoc]
  exact (Print.leading 12).append row

#assert_axioms point_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_roundtrip [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_lines [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
