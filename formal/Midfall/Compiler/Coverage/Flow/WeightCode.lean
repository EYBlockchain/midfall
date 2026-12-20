import Midfall.Compiler.Coverage.Flow.Transcript

/-! Resolve all constants in the Lagrange code and its patched zero-input loop window. -/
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
open PlanNew (pn)

variable {z : Site} {cs : Table} {cfg : VerifierMemoryLayoutConfig}
  {pv : PlanView} {l : Vm.Plan}

def Site.weights (z : Site) (k : Nat) : Weights.Config :=
  ⟨k,z.n,z.s.rotation.natAbs,z.v,z.t+160,selBase z.s z.a,lagBase z.s z.n z.a,z.t+832,z.stop+32⟩

theorem Origin.weights (o : Origin z l cfg) (ht : Taken z pv) :
    Weights.config l pv = z.weights pv.k := by
  simp only [Weights.config,ht.instances,ht.lagrange,ht.offsets,z.stop_eq,o.addresses.vk,
    o.addresses.x,o.addresses.xN,o.scratch.batch,o.scratch.denoms,pn_offset]
  rfl

set_option maxHeartbeats 1800000 in
theorem Hits.weights (h : Hits z cs) (ht : Taken z pv) :
    Weights.closed cs pv = (z.weights pv.k).code cs := by
  rw [Weights.closed,Weights.emit,emitLagrange,ht.instances,ht.lagrange,
    Weights.Config.code,Weights.Config.failure,h.precompile,h.proofRejected]
  simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
    Weights.window,Weights.patch,emitLagrangeAt,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append,ylet,yvar,yop,yfor,yif,
    yset,ysetN,yexpr,ycall,yblock,h.x,h.omega,h.omegaInvToL,h.denoms,h.batch,h.nInv,h.ins,h.xN,
    h.xNMinus1Inv,h.lLast,h.lBlind,h.l0,h.instanceEval,h.precompile,h.proofRejected,scan_cons,
    scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,Option.map_some,List.map_cons,
    List.map_nil,h.keys.none]
  kernel_rfl

#assert_axioms Hits.weights [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
