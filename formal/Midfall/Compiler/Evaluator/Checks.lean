import Midfall.Compiler.Evaluator.Invoke

/-!
Each response check has its own evaluation and failure branch. The
general rule inspects the 256-bit size, just as RETURNDATASIZE does.
For every representable response it tests the literal byte count.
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


def SizeOK (d : Ports) (resp : CallResponse) : Prop :=
  word resp.returndata.length = word d.outputLen

def Accepted (d : Ports) (resp : CallResponse) : Prop :=
  resp.success = true ∧ SizeOK d resp ∧ wordFrom resp.returndata 0 = word d.magic

instance (d : Ports) (resp : CallResponse) : Decidable (SizeOK d resp) := by
  unfold SizeOK; infer_instance

instance (d : Ports) (resp : CallResponse) : Decidable (Accepted d resp) := by
  unfold Accepted; infer_instance

theorem SizeOK.enough (h : SizeOK d resp) (fit : d.Fits) :
    d.outputLen ≤ resp.returndata.length := by
  have he := congrArg BitVec.toNat h
  rw [word_nat fit.outputLen,word,BitVec.toNat_ofNat] at he
  exact he ▸ Nat.mod_le _ _

theorem Valid.accepted (h : Valid d resp) : Accepted d resp :=
  ⟨h.1,congrArg word h.2.1,h.2.2⟩

theorem Accepted.valid (h : Accepted d resp) (fit : d.Fits)
    (bound : resp.returndata.length < 2^256) : Valid d resp := by
  have he := congrArg BitVec.toNat h.2.1
  rw [word_nat fit.outputLen,word_nat bound] at he
  exact ⟨h.1,he,h.2.2⟩

def checked (d : Ports) (s : EvmState) (resp : CallResponse) : EvmState :=
  touchMemory (received d s resp) d.output 32

def beforeError (d : Ports) (s : EvmState) (resp : CallResponse) : EvmState :=
  if resp.success = true ∧ SizeOK d resp then checked d s resp else received d s resp

def responseChecks (d : Ports) : Body :=
  [requireValue (invoke d) (num invalid),requireValue (sizeOK d) (num invalid),
   requireValue (magicOK d) (num invalid)]

theorem size_eval (support : Supports floor impl) (f : FunEnv (machine impl))
    (V : VEnv (machine impl)) (s : EvmState) (d : Ports) (resp : CallResponse) :
    EvalExpr (machine impl) f V (received d s resp) (sizeOK d)
      (.vals [b2w (SizeOK d resp)] (received d s resp)) := by
  have hx : EvalExpr (machine impl) f V (received d s resp)
      (.builtin .returndatasize [])
      (.vals [word resp.returndata.length] (received d s resp)) := by
    rw [received_eq]
    exact .builtinOk .argsNil (support ⟨True.intro,rfl⟩)
  exact equality support hx d.outputLen

theorem magic_eval (support : Supports d.output impl) (fit : d.Fits)
    (size : SizeOK d resp) (f : FunEnv (machine impl)) (V : VEnv (machine impl))
    (s : EvmState) :
    EvalExpr (machine impl) f (localVars d V) (received d s resp) (magicOK d)
      (.vals [b2w (wordFrom resp.returndata 0 = word d.magic)] (checked d s resp)) := by
  have addr : Plain (impl := impl) (localVars d V) pointer d.output := .var rfl
  have ok : Permissions.Load d.output d.output :=
    .inr (.inr (.inr ⟨le_rfl,by unfold Ports.Fits at fit;omega⟩))
  have hx := load support addr ok fit.output f (received d s resp)
  rw [received_magic fit _ (size.enough fit)] at hx
  exact equality support hx d.magic

theorem check_pass (enabled : Enabled d.output c g impl) (fit : d.Fits)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hg : g.Gas s amount)
    (hr : c.Call (request d s addr amount) s resp) (valid : Accepted d resp)
    (f : FunEnv (machine impl)) :
    ExecStmts (machine impl) f (localVars d V) s (responseChecks d) (localVars d V)
      (checked d s resp) .normal := by
  have support : Supports d.output impl := enabled.supports
  have flag : resp.flag ≠ 0 := by simp [CallResponse.flag,valid.1]
  exact .seqCons (pass_exec support (invoke_eval enabled fit hv hg hr f) flag)
    (.seqCons (pass_exec support (size_eval support f _ s d resp) (bool_true valid.2.1))
      (.seqCons (pass_exec support (magic_eval support fit valid.2.1 f V s)
        (bool_true valid.2.2)) .seqNil))

theorem check_fail (enabled : Enabled d.output c g impl) (fit : d.Fits) (hf : Handler f)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hg : g.Gas s amount)
    (hr : c.Call (request d s addr amount) s resp) (bad : ¬Accepted d resp) :
    ExecStmts (machine impl) f (localVars d V) s (responseChecks d) (localVars d V)
      (Solidity.reject (beforeError d s resp) invalid) .halt := by
  have support : Supports d.output impl := enabled.supports
  have hi := invoke_eval enabled fit hv hg hr f
  by_cases success : resp.success = true
  · have flag : resp.flag ≠ 0 := by simp [CallResponse.flag,success]
    refine .seqCons (pass_exec support hi flag) ?_
    have hs := size_eval support f (localVars d V) s d resp
    by_cases size : SizeOK d resp
    · have hm : wordFrom resp.returndata 0 ≠ word d.magic :=
        fun hm => bad ⟨success,size,hm⟩
      rw [beforeError,ite_eq_left ⟨success,size⟩]
      exact .seqCons (pass_exec support hs (bool_true size))
        (.seqStop (fail_guard support hf (magic_eval support fit size f V s)
          (bool_false hm)) (by decide))
    · rw [beforeError,ite_eq_right (fun h => size h.2)]
      exact .seqStop (fail_guard support hf hs (bool_false size)) (by decide)
  · rw [beforeError,ite_eq_right (fun h => success h.1)]
    exact .seqStop (fail_guard support hf hi
      (show resp.flag = 0 by rw [CallResponse.flag,ite_eq_right success])) (by decide)

#assert_axioms SizeOK.enough [propext, Quot.sound] native []
#assert_axioms Valid.accepted [propext, Quot.sound] native []
#assert_axioms Accepted.valid [propext, Quot.sound] native []
#assert_axioms size_eval [propext, Quot.sound] native []
#assert_axioms magic_eval [propext, Quot.sound] native []
#assert_axioms check_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_fail [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

