import Midfall.Compiler.Coverage.Ending.Pins

/-! Inlining the five carried-point helpers, scalar checks, and failure paths. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Ending

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned site)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)
open Flow (scan_cons scan_nil expr_var expr_op expr_call)
open Midfall.Lowering.GenAst
variable {tab : Source.Table}

open Accumulator (names sites validator validation rawHelpers helpers bls rawGuard guardCode)

theorem helpers_inline (h : Hits z tab) :
    inlineContractConstants tab emitAccumulatorHelpers =
      inlineContractConstants bls emitAccumulatorHelpers := by
  conv_lhs =>
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      emitAccumulatorHelpers,emitAccumulatorHelpersAt,emitLoadAccCoordShifted,emitIsBlsPMinusOne,
      emitCheckAccCoordPacking,emitLoadAccCoord,emitLoadAccPoint,
      List.cons_append,List.nil_append,yfun,yset,ysetN,yvar,
      ylet,yexpr,ycall,yop,yif,yfor,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,
      expr_call,Option.map_some,List.map_cons,List.map_nil,h.hi,h.lo,h.keys.none,boundOf,Flow.seek]
  kernel_rfl

theorem validate_inline (h : BatchPins l tab)
    (ha : tab.lookup "INSTANCE_CPTR" = some (Accumulator.first l))
    (hg : tab.lookup "ACC_RHS_MSM_GAS" = some 12000) (i : Nat) :
    inlineContractConstants tab [validator (Accumulator.scratch l) i names] =
      [validator (Accumulator.scratch l) i (sites l)] := by
  conv_lhs =>
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      validator,validation,Accumulator.left,Accumulator.right,Accumulator.lead,
      Accumulator.leftBlock,Accumulator.rightBlock,Accumulator.msm,names,
      List.cons_append,List.nil_append,yfun,yset,yvar,yblock,
      ylet,yexpr,ycall,yop,yif,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,
      expr_call,Option.map_some,List.map_cons,List.map_nil,
      ha,hg,h.lhs,h.rhs,h.msm,h.upper.none,boundOf,Flow.seek]
  kernel_rfl

theorem guard_inline (h : Hits z tab) :
    inlineContractConstants tab rawGuard = guardCode := by
  simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      rawGuard,emitVkLoadingArms,↓reduceIte,List.drop_succ_cons,List.drop_zero,
      List.cons_append,List.nil_append,ysetN,yvar,ylet,yexpr,ycall,yop,yif,scan_cons,scan_nil,
      inlineStmtStep,expr_var,expr_op,expr_call,Option.map_some,List.map_cons,List.map_nil,
      h.precompile,h.badPoint,h.keys.none]
  kernel_rfl

end Ending


#assert_axioms Ending.helpers_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.validate_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.guard_inline [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
