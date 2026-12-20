import Midfall.Compiler.Transcript.Scope

/-! Initialization and word absorption, including progress of the user calls. -/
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

theorem init_body (funs : FunEnv (Dialect c gas)) (s : EvmState) (tm : Nat) :
    ExecStmt (Dialect c gas) funs [("buf_len",0)] s (.block (transcriptInitBody tm))
      [("buf_len",word tm)] s .normal :=
  Step.block (Step.seqCons (Step.assignVal (vars := ["buf_len"]) (number_eval _ _ _ tm) rfl)
    Step.seqNil)

theorem init_call (hf : Routines tm funs)
    (ha : EvalArgs (Dialect c gas) funs V s es (.vals [] t)) :
    EvalExpr (Dialect c gas) funs V s (.call "transcript_init" es) (.vals [word tm] t) := by
  obtain ⟨inner,hi⟩ := hf.init
  exact Step.callOk ha hi rfl (init_body inner t tm) (.inl rfl)

theorem store_body (funs : FunEnv (Dialect c gas)) (s : EvmState) (buf v : U256) :
    ExecStmt (Dialect c gas) funs [("buf_len",buf),("word",v),("ret",0)] s
      (.block commonWordBody) [("buf_len",buf),("word",v),("ret",buf+32)]
      (store s buf.toNat v) .normal := by
  let fs := hoist (Dialect c gas) commonWordBody :: funs
  let W : VEnv (Dialect c gas) := [("buf_len",buf),("word",v),("ret",0)]
  have hb (t) : EvalExpr (Dialect c gas) fs W t (.var "buf_len") (.vals [buf] t) := Step.var rfl
  have hv : EvalExpr (Dialect c gas) fs W s (.var "word") (.vals [v] s) := Step.var rfl
  have h : ExecStmt (Dialect c gas) fs W s
      (.exprStmt (.builtin .mstore [.var "buf_len",.var "word"])) W (store s buf.toNat v) .normal :=
    Step.exprStmt (Step.builtinOk (Step.argsCons
      (Step.argsCons Step.argsNil hv) (hb s)) rfl)
  have a : EvalExpr (Dialect c gas) fs W (store s buf.toNat v)
      (.builtin .add [.var "buf_len",num 32]) (.vals [buf+32] (store s buf.toNat v)) :=
    Step.builtinOk (Step.argsCons
      (Step.argsCons Step.argsNil (number_eval _ _ _ 32)) (hb _)) rfl
  exact Step.block (Step.seqCons h (Step.seqCons
    (Step.assignVal (vars := ["ret"]) a rfl) Step.seqNil))

theorem store_call (hf : Routines tm funs)
    (ha : EvalArgs (Dialect c gas) funs V s es (.vals [buf,v] t)) :
    EvalExpr (Dialect c gas) funs V s (.call "common_word" es)
      (.vals [buf+32] (store t buf.toNat v)) := by
  obtain ⟨inner,hi⟩ := hf.common
  exact Step.callOk ha hi rfl (store_body inner t buf v) (.inl rfl)

def hash (s : EvmState) (tm : Nat) (buf : U256) : U256 :=
  s.env.keccakOf (readBytes s.memory (word tm).toNat (buf-word tm).toNat)

def rotated (s : EvmState) (tm : Nat) (buf ptr : U256) : EvmState :=
  let a := touchMemory s (word tm).toNat (buf - word tm).toNat
  let h := hash s tm buf
  store (store a (word tm).toNat h) ptr.toNat (h % word r)

theorem rotated_ok (h : Env cd s) (tm : Nat) (buf ptr : U256) :
    Same s (rotated s tm buf ptr)
      (roll s.memory (word tm).toNat (buf-word tm).toNat ptr.toNat) := by
  unfold Same rotated hash
  rw [h.hash]
  rfl

#assert_axioms init_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms store_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms rotated_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
