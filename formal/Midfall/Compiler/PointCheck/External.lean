import Midfall.Compiler.PointCheck.Memory
import Midfall.Compiler.Sequences

/-!
Honest G1MSM on the scratch frame. The success flag is derived from
the precompile byte parser on both branches, including failure. The
generated Yul reverts with the empty byte string on an invalid point.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

open Midfall.Yul.Bridge (honestOf failResp toYulReq honestCalls_functional)
open YulSemantics (Outcome)

variable {product : PairingProduct} {gas : ExternalGas}
  (funs : FunEnv (Dialect (callsOf product) gas))
  (V : VEnv (Dialect (callsOf product) gas))
  {s t : EvmState} {dst p : Nat} {cd : Bytes}

theorem calls_functional (product : PairingProduct) : (callsOf product).Functional :=
  honestCalls_functional product 0 (fun _ _ _ => False)
    (fun _ _ _ _ impossible _ => impossible.elim) (by decide)

theorem honest_failure {req : CallRequest} (ht : req.target = g1MsmRelation.address)
    (hv : g1MsmRelation.validInput (ByteArray.mk req.input.toArray) = false) :
    (callsOf product).Call req s (failResp s) := by
  apply Or.inl
  unfold honestOf
  rw [Opening.picks_msm product _ ht]
  simp only [Yul.ExternalCallRelation.respond, toYulReq, ht, bne_self_eq_false, hv,
    Bool.not_false, Bool.false_or, Option.map_some]
  rfl

theorem failure_staticcall (amount i n o k : U256)
    (hv : g1MsmRelation.validInput (bytesAt s i.toNat n.toNat) = false) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [amount,g1MsmRelation.address,i,n,o,k] s
      (.ok [0] (finishCall .staticcall s (failResp s) i.toNat n.toNat o.toNat k.toNat)) := by
  exact ⟨failResp s, honest_failure rfl hv, rfl⟩

def reverted (s : EvmState) := {s with halted := some (.revert,[])}

theorem reject_run (s : EvmState) :
    ExecStmt (Dialect (callsOf product) gas) funs V s (.block reject) V (reverted s) .halt := by
  have hr : {touchMemory s 0 0 with halted := some (.revert,[])} = reverted s := by
    simp [reverted, touchMemory, activeWordsAfter]
  rw [←hr]
  refine Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore])
  exact Step.seqStop (Step.exprStmtHalt (Step.builtinHalt
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 0))
      (number_eval _ _ _ 0)) rfl)) (by decide)

/-- A local total correctness judgment, used for individual precompile
guards, the prefix loop and the entire point-validation block. -/
inductive Checked (dst : Nat) (s : EvmState) (P : Prop)
    (C : EvmState → Outcome → Prop) : Prop where
  | pass {t : EvmState} (good : P) (run : C t .normal) (frame : Frame dst s t)
  | fail {t : EvmState} (bad : ¬P) (run : C (reverted t) .halt) (frame : Frame dst s t)

abbrev Checks (s : EvmState) (dst : Nat) (b : Block) (P : Prop) :=
  Checked dst s P (fun t o => ExecStmts (Dialect (callsOf product) gas) funs V s b V t o)

theorem word_nat {n : Nat} (h : n < 2^256) : (word n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem eval_call {flag : U256}
    (callOk : (Dialect (callsOf product) gas).Builtin .staticcall
      [word Yul.g1MsmOnePairGasScheduled,g1MsmRelation.address,word dst,160,0,0] s
      (.ok [flag] t)) :
    EvalExpr (Dialect (callsOf product) gas) funs V s (call dst) (.vals [flag] t) := by
  refine Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 0))
    (number_eval _ _ _ 0)) (number_eval _ _ _ 160)) (number_eval _ _ _ dst))
    (number_eval _ _ _ 0x0c)) (number_eval _ _ _ Yul.g1MsmOnePairGasScheduled)) callOk

theorem test_run (s : EvmState) (hd : dst+160 ≤ 2^256) :
    Checked dst s (g1MsmValidInput (bytesAt s dst 160) = true)
      (fun t o => ExecStmt (Dialect (callsOf product) gas) funs V s (test dst) V t o) := by
  have addr : (word dst).toNat = dst := word_nat (by omega)
  by_cases hv : g1MsmValidInput (bytesAt s dst 160) = true
  · obtain ⟨b,hb⟩ := valid_output hv
    have hv' : g1MsmRelation.validInput (bytesAt s (word dst).toNat (160 : U256).toNat) =
        true := by rw [addr]; exact hv
    have hb' : g1MsmRelation.output (bytesAt s (word dst).toNat (160 : U256).toNat) =
        some b := by rw [addr]; exact hb
    have run := eval_call funs V (Opening.staticcall (Opening.picks_msm product)
      (word Yul.g1MsmOnePairGasScheduled) (word dst) 160 0 0 hv' hb')
    rw [addr] at run
    have iz : EvalExpr (Dialect (callsOf product) gas) funs V s (.builtin .iszero [call dst])
        (.vals [0] (Opening.returned s dst 160 0 0 b)) :=
      Step.builtinOk (Step.argsCons Step.argsNil run) rfl
    exact .pass hv (Step.ifFalse iz rfl) (static_frame s (Opening.response s b) hd)
  · have hv' : g1MsmRelation.validInput (bytesAt s (word dst).toNat (160 : U256).toNat) =
        false := by rw [addr]; exact Bool.eq_false_iff.mpr hv
    have run := eval_call funs V (failure_staticcall
      (word Yul.g1MsmOnePairGasScheduled) (word dst) 160 0 0 hv')
    rw [addr] at run
    have iz : EvalExpr (Dialect (callsOf product) gas) funs V s (.builtin .iszero [call dst])
        (.vals [1] (finishCall .staticcall s (failResp s) dst 160 0 0)) :=
      Step.builtinOk (Step.argsCons Step.argsNil run) rfl
    exact .fail hv (Step.ifTrue iz (by change (1 : U256) ≠ 0; decide)
      (reject_run funs V _)) (static_frame s (failResp s) hd)

#assert_axioms calls_functional [propext, Quot.sound] native []
#assert_axioms failure_staticcall [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
