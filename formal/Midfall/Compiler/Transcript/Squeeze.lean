import Midfall.Compiler.Transcript.Store

/-! The helper keeps the full digest in the transcript and stores its
field reduction at the challenge address. Both stores are executed here. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

open YulSemantics (hoist)
open Opening (store)
variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}

theorem squeeze_body (funs : FunEnv (Dialect c gas)) (s : EvmState) (tm : Nat) (buf ptr : U256) :
    ExecStmt (Dialect c gas) funs [("buf_len",buf),("mptr",ptr),("ret",0)] s
      (.block (squeezeToBody tm r)) [("buf_len",buf),("mptr",ptr),("ret",word tm+32)]
      (rotated s tm buf ptr) .normal := by
  let fs := hoist (Dialect c gas) (squeezeToBody tm r) :: funs
  let h := hash s tm buf
  let W : VEnv (Dialect c gas) := [("buf_len",buf),("mptr",ptr),("ret",0)]
  let X := ("h0",h) :: W
  let Y := ("r",word r) :: X
  let d := buf - word tm
  let a := touchMemory s (word tm).toNat d.toNat
  let b := store a (word tm).toNat h
  let z := rotated s tm buf ptr
  have hb : EvalExpr (Dialect c gas) fs W s (.var "buf_len") (.vals [buf] s) := Step.var rfl
  have hd : EvalExpr (Dialect c gas) fs W s (.builtin .sub [.var "buf_len",num tm])
      (.vals [d] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ tm)) hb) rfl
  have hh : EvalExpr (Dialect c gas) fs W s
      (.builtin .keccak256 [num tm,.builtin .sub [.var "buf_len",num tm]]) (.vals [h] a) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hd) (number_eval _ _ _ tm)) rfl
  have hx : EvalExpr (Dialect c gas) fs X a (.var "h0") (.vals [h] a) := Step.var rfl
  have hs : ExecStmt (Dialect c gas) fs X a
      (.exprStmt (.builtin .mstore [num tm,.var "h0"])) X b .normal :=
    Step.exprStmt (Step.builtinOk (Step.argsCons
      (Step.argsCons Step.argsNil hx) (number_eval _ _ _ tm)) rfl)
  have hr : EvalExpr (Dialect c gas) fs Y b (.var "r") (.vals [word r] b) := Step.var rfl
  have hy : EvalExpr (Dialect c gas) fs Y b (.var "h0") (.vals [h] b) := Step.var rfl
  have hp : EvalExpr (Dialect c gas) fs Y b (.var "mptr") (.vals [ptr] b) := Step.var rfl
  have hm : EvalExpr (Dialect c gas) fs Y b (.builtin .mod [.var "h0",.var "r"])
      (.vals [h % word r] b) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hr) hy) rfl
  have hz : ExecStmt (Dialect c gas) fs Y b (.exprStmt (.builtin .mstore
      [.var "mptr",.builtin .mod [.var "h0",.var "r"]])) Y z .normal :=
    Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hm) hp) rfl)
  have hn : EvalExpr (Dialect c gas) fs Y z (.builtin .add [num tm,num 32])
      (.vals [word tm+32] z) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
      (number_eval _ _ _ 32)) (number_eval _ _ _ tm)) rfl
  exact Step.block (Step.seqCons (Step.letVal (vars := ["h0"]) hh rfl)
    (Step.seqCons hs (Step.seqCons (Step.letVal (vars := ["r"]) (number_eval fs X b r) rfl)
      (Step.seqCons hz (Step.seqCons (Step.assignVal (vars := ["ret"]) hn rfl) Step.seqNil)))))

theorem squeeze_call (hf : Routines tm funs)
    (ha : EvalArgs (Dialect c gas) funs V s es (.vals [buf,ptr] t)) :
    EvalExpr (Dialect c gas) funs V s (.call "squeeze_to" es)
      (.vals [word tm+32] (rotated t tm buf ptr)) := by
  obtain ⟨inner,hi⟩ := hf.squeeze
  exact Step.callOk ha hi rfl (squeeze_body inner t tm buf ptr) (.inl rfl)

#assert_axioms squeeze_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms squeeze_call [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
