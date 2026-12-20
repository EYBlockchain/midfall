import Midfall.Compiler.Coverage.Flow.Fragments
import Midfall.Compiler.Parity.Syntax

/-! Resolve the helper functions in the hoisted verifier block. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Source (Table)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)

variable {z : Site} {cs : Table} {x : String} {a b c d : Block}

theorem pick_helpers (cs : Table) (pv : PlanView) :
    ((inlineContractConstants cs (emitHelpers pv ++ emitAccumulatorHelpers)).drop 2).take 4 =
      inlineContractConstants cs emitTranscriptHelpers := by
  kernel_rfl

theorem Hits.helper_eq (h : Hits z cs) :
    inlineContractConstants cs emitTranscriptHelpers = Parser.helpers buf := by
  simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
    emitTranscriptHelpers,emitTranscriptInit,emitSqueezeTo,emitCommonWord,
    emitCommonUncompressedG1,g1CoordRangeCheck,List.cons_append,List.nil_append,yfun,yset,yvar,
    ylet,yexpr,ycall,yop,yif,h.transcript,h.fr,h.hi,h.lo,h.badPoint,scan_cons,scan_nil,
    inlineStmtStep,expr_var,expr_op,expr_call,Option.map_some,List.map_cons,List.map_nil,
    h.keys.none]
  kernel_rfl

theorem Hits.helper {m : Model} (h : Hits z (constTableOf m)) (pv : PlanView) :
    Parser.helperCheck buf (helpersOf pv m) = true := by
  rw [Parser.helperCheck,helpersOf,pick_helpers,h.helper_eq,Parity.body_self]

#assert_axioms Hits.helper [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
