import Midfall.Compiler.PointCheck.BatchLayout
import Midfall.Compiler.PointCheck.BatchProgram

/-! Operational semantics of the 34-point candidate. The call consumes the
actual memory written by the emitted copy/store statements. The short
calldata branch precedes all copies and all calls. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck.IVCBatch

open Midfall Midfall.Lowering
open YulSemantics (Step EvalExpr ExecStmt ExecStmts FunEnv VEnv)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic failResp)
open Midfall.Yul (PairingProduct g1MsmValidInput g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open BatchLayout

variable {product : PairingProduct} {gas : ExternalGas}
  (funs : FunEnv (Dialect (callsOf product) gas))
  (V : VEnv (Dialect (callsOf product) gas))
  {s t : EvmState} {cd : Bytes}


theorem run_pack (s : EvmState) (dst : Nat) (ps : List Nat)
    (hd : dst + ps.length * 160 ≤ 2^256) (hp : ∀ p ∈ ps, p < 2^256) :
    ExecStmts (Dialect (callsOf product) gas) funs V s (pack dst ps) V (fill s dst ps) .normal := by
  induction ps generalizing s dst with
  | nil => exact Step.seqNil
  | cons p ps ih =>
    rw [List.length_cons] at hd
    rw [pack, fill]
    refine Step.seqCons (run_copy (number_eval funs V s p) (by omega) (hp p List.mem_cons_self)) ?_
    exact Step.seqCons (run_zero (by omega) p)
      (ih _ _ (by omega) (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem eval_invoke {flag : U256}
    (h : (Dialect (callsOf product) gas).Builtin .staticcall
      [word (Yul.g1MsmGasPairs 34), g1MsmRelation.address,13952,5440,0,0] s (.ok [flag] t)) :
    EvalExpr (Dialect (callsOf product) gas) funs V s invoke (.vals [flag] t) := by
  exact Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 0))
    (number_eval _ _ _ 0)) (number_eval _ _ _ 5440)) (number_eval _ _ _ 13952))
    (number_eval _ _ _ 0x0c)) (number_eval _ _ _ (Yul.g1MsmGasPairs 34))) h

theorem guard_pass {b : Bytes} (hv : g1MsmValidInput (bytesAt s 13952 5440) = true)
    (ho : g1MsmOutput (bytesAt s 13952 5440) = some b) :
    ExecStmt (Dialect (callsOf product) gas) funs V s guardCall V
      (Opening.returned s 13952 5440 0 0 b) .normal := by
  have hp : g1MsmRelation.validInput (bytesAt s (13952 : U256).toNat (5440 : U256).toNat) = true := by
    rw [show (13952 : U256).toNat = 13952 by rfl,show (5440 : U256).toNat = 5440 by rfl]
    rw [show g1MsmRelation.validInput = g1MsmValidInput by rfl]; exact hv
  have hb : g1MsmRelation.output (bytesAt s (13952 : U256).toNat (5440 : U256).toNat) = some b := by
    rw [show (13952 : U256).toNat = 13952 by rfl,show (5440 : U256).toNat = 5440 by rfl]
    rw [show g1MsmRelation.output = g1MsmOutput by rfl]; exact ho
  have hc := eval_invoke funs V (s := s) (Opening.staticcall (s := s)
    (Opening.picks_msm product) (word (Yul.g1MsmGasPairs 34)) 13952 5440 0 0 hp hb)
  have hz : EvalExpr (Dialect (callsOf product) gas) funs V s (.builtin .iszero [invoke])
      (.vals [0] (Opening.returned s 13952 5440 0 0 b)) :=
    Step.builtinOk (Step.argsCons Step.argsNil hc) rfl
  exact Step.ifFalse hz rfl

theorem guard_fail (hv : g1MsmValidInput (bytesAt s 13952 5440) = false) :
    ExecStmt (Dialect (callsOf product) gas) funs V s guardCall V
      (reverted (finishCall .staticcall s (failResp s) 13952 5440 0 0)) .halt := by
  have hp : g1MsmRelation.validInput (bytesAt s (13952 : U256).toNat (5440 : U256).toNat) = false := by
    rw [show (13952 : U256).toNat = 13952 by rfl,show (5440 : U256).toNat = 5440 by rfl]
    rw [show g1MsmRelation.validInput = g1MsmValidInput by rfl]; exact hv
  have hc := eval_invoke funs V (s := s) (failure_staticcall (s := s)
    (word (Yul.g1MsmGasPairs 34)) 13952 5440 0 0 hp)
  have hz : EvalExpr (Dialect (callsOf product) gas) funs V s (.builtin .iszero [invoke])
      (.vals [1] (finishCall .staticcall s (failResp s) 13952 5440 0 0)) :=
    Step.builtinOk (Step.argsCons Step.argsNil hc) rfl
  exact Step.ifTrue hz (by change (1 : U256) ≠ 0; decide) (reject_run funs V _)

def populated (s : EvmState) := fill s 13952 ivcOffsets

theorem packed_valid (hc : s.env.calldata = cd.data.toList) (hl : 7876 ≤ cd.size) :
    g1MsmValidInput (bytesAt (populated s) 13952 5440) = true ↔ All cd positions := by
  rw [populated, ivc_input hc hl, BatchMSM.frame_valid (ivc_nonempty cd) (ivc_sizes hl)]
  exact ivc_valid_iff hl

theorem enough (h : All cd positions) : 7876 ≤ cd.size := by
  obtain ⟨_,hb,_⟩ := h 7748 (by rw [positions,List.mem_append]; exact .inr (by simp))
  exact bytesTake_bound hb

theorem run_packed (s : EvmState) :
    ExecStmts (Dialect (callsOf product) gas) funs V s (pack 13952 positions) V
      (populated s) .normal := by
  refine run_pack funs V s 13952 ivcOffsets (by rw [ivc_length]; decide) ?_
  intro p hp
  have := ivc_bound hp
  omega

#assert_axioms run_pack [propext, Quot.sound] native []
#assert_axioms guard_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms packed_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_packed [propext, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.IVCBatch
