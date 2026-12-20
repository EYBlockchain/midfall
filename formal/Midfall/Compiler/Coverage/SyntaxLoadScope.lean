import Midfall.Compiler.Coverage.SyntaxOuter
import Midfall.Compiler.Coverage.SyntaxLoad

/-! Both key-loading arms preserve the expected scope, including the optional carried-point result slot. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000


open GenAst Midfall.LoweringV2
variable {ctx : PartialCtx} {p : Decider.Shell.Pin} {cs : Table} {a : Names}
  {c : Bool} {extra : Prototypes} {b : Body}

def loading (c : Bool) := (start c).afterAll mainLocals

theorem bridge_loading (h : Supply a cs) (he : Optional extra)
    (p : Decider.Shell.Pin) (c : Bool) :
    Bridge a (loading c) (frame cs p c extra active) := by
  have h' := (bridge_start h he p c).afterAll
    (b := mainLocals) (by decide +kernel)
  rw [after_frame] at h'
  exact h'

theorem load_template (c : Bool) :
    seq 63 common (loading c) (emitVkLoadingArms c 0 0 0 0 0 0 0) = true :=
  by cases c <;> decide +kernel

theorem load_shape (h : Load.Fits ctx) (c : Bool) :
    shape 64 (Load.code ctx c) = shape 64 (emitVkLoadingArms c 0 0 0 0 0 0 0) := by
  simp only [Load.code,emitVkLoadingArms,yblock,yset,yif,yop,ylit,shape_append,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,lit_num h.n,
    lit_num h.k,lit_num h.has,lit_num h.off,lit_num h.limbs,lit_num h.bits,
    lit_num h.len,lit_num h.bytes]
  all_goals rfl

theorem load_ok (h : Supply common cs) (he : Optional extra) (p : Decider.Shell.Pin)
    (c : Bool) (f : Load.Fits ctx) :
    Chunk (frame cs p c extra active) (Load.code ctx c) :=
  Chunk.of_seq (bridge_loading h he p c)
    (seq_of_shape (d := 63) (load_shape f c) (load_template c))

def prior (c : Bool) : Names := if c then ["acc_precompile_failed"] else []

theorem load_decls (ctx : PartialCtx) (c : Bool) :
    declared (Load.code ctx c) = prior c := by cases c <;> rfl

theorem load_sig (ctx : PartialCtx) (c : Bool) :
    prototypes (Load.code ctx c) = [] := by cases c <;> rfl

#assert_axioms bridge_loading [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_shape [propext] native []
#assert_axioms load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_decls [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
