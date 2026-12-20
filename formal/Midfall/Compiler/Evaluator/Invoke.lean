import Midfall.Compiler.Evaluator.Freshness
import Midfall.Compiler.Opening.Memory

/-!
Caller-side gas forwarding and STATICCALL. The memory-copy equation
depends on the response bytes. The world-preservation equation holds
for every response, including failure and malformed returndata.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}

open Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR bytesAt)
open Midfall.Generator (PlannedQuotient)
open Vm.Execution (vkBase ySlot Live Covered checkResults inputFields windows resultSlot selectorSlot)
open Direct.Structured (Bindings Output folded)
variable {l : Vm.Plan} {B : Bindings} {O : Output} {m : Vm.Memory}
  {G : Type} {vk : VerifyingKey FrR G} {out : CertOut}
  {plan : PlannedQuotient} {ext : QuotientExternal} {es : Direct.Terms r}

open Midfall.LoweringV2 (callsOf)
open Bridge.Evaluator (calleeState responseOf)
open YulSemantics.EVM (CallResponse CallKind)

variable {product : PairingProduct} {world : ExecEnv} {lyt : Layout}
  {addr : U256} {req : Call} {resp : CallResponse}
  {ys : List (Ident × U256)} {whole : Body} {c' : ExternalCalls}

variable {pin : Pin} {amount : U256} {err : Nat} {e : Expr Op}
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)


theorem gas_eval (enabled : Enabled floor c g impl) (hg : g.Gas s amount)
    (f : FunEnv (machine impl)) (V : VEnv (machine impl)) :
    EvalExpr (machine impl) f V s (.builtin .gas []) (.vals [amount] s) :=
  .builtinOk .argsNil (enabled True.intro ⟨amount,hg,rfl⟩)

theorem call_permit (fit : d.Fits) (amount addr : U256) :
    Permit d.output .staticcall
      [amount,addr,word d.frameBase,word d.frameLen,word d.output,word d.outputLen] := by
  change Permissions.Range d.output (word d.frameBase).toNat (word d.frameLen).toNat ∧
    Permissions.Range d.output (word d.output).toNat (word d.outputLen).toNat
  rw [word_nat fit.frameBase,word_nat fit.frameLen,word_nat fit.output,word_nat fit.outputLen]
  exact ⟨.inr (.inr fit.frameRange),fit.output_range⟩

theorem invoke_op (enabled : Enabled d.output c g impl) (fit : d.Fits)
    (hr : c.Call (request d s addr amount) s resp) :
    impl .staticcall [amount,addr,word d.frameBase,word d.frameLen,word d.output,word d.outputLen]
      s (.ok [resp.flag] (received d s resp)) := by
  apply enabled (call_permit fit amount addr)
  change externalCall c .staticcall amount addr 0 _ _ _ _ s _
  unfold externalCall
  rw [word_nat fit.frameBase,word_nat fit.frameLen,word_nat fit.output,word_nat fit.outputLen]
  exact ⟨_,hr,rfl⟩

theorem invoke_eval (enabled : Enabled d.output c g impl) (fit : d.Fits)
    (hv : VEnv.get V "quotientEvaluator" = some addr)
    (hg : g.Gas s amount) (hr : c.Call (request d s addr amount) s resp)
    (f : FunEnv (machine impl)) :
    EvalExpr (machine impl) f (localVars d V) s (invoke d)
      (.vals [resp.flag] (received d s resp)) := by
  have hd : VEnv.get (D := machine impl) (localVars d V) "q_out" = some (word d.output) := rfl
  exact .builtinOk (.argsCons (.argsCons (.argsCons (.argsCons (.argsCons (.argsCons
    .argsNil .lit) (.var hd)) .lit) .lit) (.var (local_addr d hv))) (gas_eval enabled hg _ _))
    (invoke_op enabled fit hr)

theorem received_eq (d : Ports) (s : EvmState) (resp : CallResponse) :
    received d s resp = {s with
      memory := copyReturn s.memory d.output d.outputLen resp.returndata
      activeWords := (touchMemory2 s d.frameBase d.frameLen d.output d.outputLen).activeWords
      returndata := resp.returndata} := by
  simp only [received,finishCall,ne_eq,not_true_eq_false,and_false,ite_false]
  rfl

theorem received_frame (d : Ports) (s : EvmState) (resp : CallResponse) :
    Opening.Frame s (received d s resp) := by
  rw [received_eq]
  exact ⟨Bridge.WorldEq.refl s,rfl,rfl⟩

theorem received_outside (d : Ports) (s : EvmState) (resp : CallResponse) :
    Opening.Outside s (received d s resp) d.output d.outputLen := by
  intro i hi
  rw [received_eq]
  change copyReturn _ _ _ _ _ = _
  rw [copyReturn,ite_eq_right (by omega)]

theorem received_word (s : EvmState) (size : d.outputLen ≤ resp.returndata.length)
    (hi : i+32 ≤ d.outputLen) :
    loadWord (received d s resp).memory (d.output+i) = wordFrom resp.returndata i := by
  rw [received_eq]
  unfold loadWord wordFrom
  apply Midfall.Yul.Word.foldl_congr
  intro j hj acc
  have h := List.mem_range.mp hj
  simp only [copyReturn,Nat.min_eq_left size,show d.output ≤ d.output+i+j by omega,
    show d.output+i+j < d.output+d.outputLen by omega, and_self,ite_true,
    show d.output+i+j-d.output = i+j by omega]

theorem received_magic (fit : d.Fits) (s : EvmState)
    (size : d.outputLen ≤ resp.returndata.length) :
    loadWord (received d s resp).memory d.output = wordFrom resp.returndata 0 :=
  received_word (i := 0) s size (by unfold Ports.Fits at fit;omega)

#assert_axioms gas_eval [propext, Quot.sound] native []
#assert_axioms call_permit [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms received_eq [propext] native []
#assert_axioms received_frame [propext] native []
#assert_axioms received_outside [propext, Quot.sound] native []
#assert_axioms received_word [propext, Quot.sound] native []
#assert_axioms received_magic [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

