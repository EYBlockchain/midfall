import Midfall.Compiler.Batch.Group

/-! Prove the two static calls, exact return sizes and success guard. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}

variable {V : VEnv (Dialect (callsOf product) gas)}
  {f : FunEnv (Dialect (callsOf product) gas)}

theorem run_request {price addr len : Nat} {dst : Expr} (hb : V.get "batch_ptr" = some (word p))
    (hv : V.get "success" = some 1)
    (hd : EvalExpr (Dialect (callsOf product) gas) ([]::f) V s dst (.vals [word q] s))
    (he : (Dialect (callsOf product) gas).Builtin .staticcall
      [word price,word addr,word p,word len,word q,word 128] s (.ok [1] t))
    (hk : t.returndata.length = 128) :
    ExecStmt (Dialect (callsOf product) gas) f V s (request price addr len dst) V t .normal := by
  refine Step.ifTrue (Step.var hv) (by change (1 : U256) ≠ 0; decide)
    (Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore]))
  exact Step.seqCons (Opening.success_assign hv (Step.builtinOk
    (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
      (Step.argsCons Step.argsNil (number_eval _ _ _ 128)) hd)
      (number_eval _ _ _ len)) (Step.var hb)) (number_eval _ _ _ addr))
      (number_eval _ _ _ price)) he))
    (Step.seqCons (Opening.success_assign hv (Opening.success_and hv hk)) Step.seqNil)

variable [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {src dst : Nat} {x y : G}

theorem width (hc : Curve codec) (s : EvmState) (i n o : Nat) (x : G) :
    (returned s i n o 128 (codec.toEip x)).returndata.length = 128 := by
  rw [returned_buffer,Array.length_toList,ByteArray.size_data,hc.width]

theorem run_mix (hc : Curve codec) (hb : V.get "batch_ptr" = some (word p))
    (hv : V.get "success" = some 1) (ha : V.get alphaName = some (frWord a))
    (hp : p+256 ≤ 2^256) (hs : src < 2^256) (hd : dst < 2^256) (sep : Apart dst 128 p 160)
    (hx : bytesAt s src 128 = codec.toEip x) (hy : bytesAt s dst 128 = codec.toEip y) :
    ExecStmts (Dialect (callsOf product) gas) f V s (mix src dst)
      V (mixed codec s p src dst a x y) .normal := by
  have hp' : p < 2^256 := by omega
  refine Step.seqCons (st1 := copy s p src)
    (Final.run_copy (n := 128) (Step.var hb) (number_eval _ _ _ src) hp' hs (by decide)) ?_
  refine Step.seqCons (st1 := record s p src a)
    (Opening.frame_store 128 hb (by omega) (Step.var ha)) ?_
  refine Step.seqCons (st1 := scaled codec s p src a x)
    (run_request hb hv (Step.var hb) (scale_call hc hp' hx) (width hc ..)) ?_
  refine Step.seqCons (st1 := addition codec s p src dst a x)
    (Final.run_copy (n := 128) (plus hb 128) (number_eval _ _ _ dst) (by omega) hd (by decide)) ?_
  exact Step.seqCons (run_request hb hv (number_eval _ _ _ dst)
    (add_call hc hp' hd hy sep) (width hc ..)) Step.seqNil


#assert_axioms run_request [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_mix [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
