import Midfall.Compiler.Evaluator.Unpack

/-!
The complete caller either rejects a stale deployment immediately,
rejects a failed or malformed response, or installs every returned
word. No hypothesis about the responder's arithmetic enters this
trichotomy. The matching evaluator is applied separately.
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


theorem receive_ok (enabled : Enabled d.output c g impl) (fit : d.Fits)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hg : g.Gas s amount)
    (hr : c.Call (request d s addr amount) s resp) (valid : Accepted d resp)
    (f : FunEnv (machine impl)) :
    ∃ t, ExecStmts (machine impl) f (localVars d V) s (receiveBody literals d)
      (localVars d V) t .normal ∧ Unpacked d s t resp := by
  obtain ⟨t,unpack,done⟩ := unpack_exec enabled.supports fit f V s resp
  exact ⟨_,Sequence.append (check_pass enabled fit hv hg hr valid f) unpack,done⟩

theorem receive_bad (enabled : Enabled d.output c g impl) (fit : d.Fits) (hf : Handler f)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hg : g.Gas s amount)
    (hr : c.Call (request d s addr amount) s resp) (bad : ¬Accepted d resp) :
    ExecStmts (machine impl) f (localVars d V) s (receiveBody literals d) (localVars d V)
      (Solidity.reject (beforeError d s resp) invalid) .halt :=
  Sequence.stop (check_fail enabled fit hf hv hg hr bad) (by decide) (unpack literals d)

theorem caller_ok (enabled : Enabled (ports l ext).output c g impl) (fit : (ports l ext).Fits)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hp : Pinned pin s.env addr)
    (hg : g.Gas s amount) (hr : c.Call (request (ports l ext) s addr amount) s resp)
    (valid : Accepted (ports l ext) resp) (f : FunEnv (machine impl)) :
    ∃ t, ExecStmts (machine impl) f V s (caller l ext (some pin)) V t .normal ∧
      Unpacked (ports l ext) s t resp := by
  let d := ports l ext
  let inner := hoist (machine impl) (callBody literals d (some pin)) :: f
  have first := pinned_eval enabled.supports hv hp inner d
  obtain ⟨_,exec,done⟩ := receive_ok enabled fit hv hg hr valid inner
  exact ⟨_,Sequence.cons (Sequence.scope (Sequence.append first exec)
    (by simp [localVars,restore])),done⟩

theorem caller_bad (enabled : Enabled (ports l ext).output c g impl) (fit : (ports l ext).Fits)
    (hf : Handler f) (hv : VEnv.get V "quotientEvaluator" = some addr)
    (hp : Pinned pin s.env addr) (hg : g.Gas s amount)
    (hr : c.Call (request (ports l ext) s addr amount) s resp)
    (bad : ¬Accepted (ports l ext) resp) :
    ExecStmts (machine impl) f V s (caller l ext (some pin)) V
      (Solidity.reject (beforeError (ports l ext) s resp) invalid) .halt := by
  let d := ports l ext
  let inner := hoist (machine impl) (callBody literals d (some pin)) :: f
  have first := pinned_eval enabled.supports hv hp inner d
  have exec := receive_bad enabled fit (hf.push (callBody_hoist _ d pin)) hv hg hr bad
  exact Sequence.cons (Sequence.scope (Sequence.append first exec) (by simp [localVars,restore]))

theorem reject_world (s : EvmState) (err : Nat) :
    Bridge.WorldEq s (Solidity.reject s err) := Bridge.WorldEq.refl s

theorem failure_world (d : Ports) (s : EvmState) (resp : CallResponse) :
    Bridge.WorldEq s (Solidity.reject (beforeError d s resp) invalid) := by
  have frame := received_frame d s resp
  unfold beforeError
  split <;> exact frame.world

inductive Attempt (d : Ports) (pin : Pin) (addr : U256) (s t : EvmState)
    (o : Outcome) (resp : CallResponse) : Prop
  | stale : ¬Pinned pin s.env addr → o = .halt → t = Solidity.reject s mismatch →
    Attempt d pin addr s t o resp
  | failed : Pinned pin s.env addr → ¬Accepted d resp → o = .halt →
    t = Solidity.reject (beforeError d s resp) invalid → Attempt d pin addr s t o resp
  | done : Pinned pin s.env addr → Accepted d resp → o = .normal → Unpacked d s t resp →
    Attempt d pin addr s t o resp

theorem Attempt.worldEq (h : Attempt d pin addr s t o resp) : Bridge.WorldEq s t := by
  cases h with
  | stale _ _ ht => rw [ht];exact reject_world _ _
  | failed _ _ _ ht => rw [ht];exact failure_world _ _ _
  | done _ _ _ hu => exact hu.frame.world

theorem Attempt.normal (h : Attempt d pin addr s t o resp)
    (fit : d.Fits) (bound : resp.returndata.length < 2^256) :
    o = .normal ↔ Pinned pin s.env addr ∧ Valid d resp := by
  cases h with
  | stale bad ho _ => simp [bad,ho]
  | failed _ bad ho _ => exact ⟨fun e => False.elim ((show Outcome.halt ≠ .normal by decide) (ho.symm.trans e)),
      fun good => (bad good.2.accepted).elim⟩
  | done hp hv ho _ => exact iff_of_true ho ⟨hp,hv.valid fit bound⟩

theorem Attempt.reverted (h : Attempt d pin addr s t o resp) (ho : o ≠ .normal) :
    o = .halt ∧ ∃ bytes, t.halted = some (.revert,bytes) := by
  cases h with
  | stale _ halt ht => exact ⟨halt,by rw [ht]; exact ⟨_,rfl⟩⟩
  | failed _ _ halt ht => exact ⟨halt,by rw [ht];exact ⟨_,rfl⟩⟩
  | done _ _ normal _ => contradiction

theorem attempt (enabled : Enabled (ports l ext).output c g impl) (fit : (ports l ext).Fits)
    (hf : Handler f) (hv : VEnv.get V "quotientEvaluator" = some addr)
    (pin : Pin) (resp : CallResponse)
    (response : Pinned pin s.env addr →
      ∃ amount, g.Gas s amount ∧ c.Call (request (ports l ext) s addr amount) s resp) :
    ∃ t o, ExecStmts (machine impl) f V s (caller l ext (some pin)) V t o ∧
      Attempt (ports l ext) pin addr s t o resp := by
  by_cases hp : Pinned pin s.env addr
  · obtain ⟨_,hg,hr⟩ := response hp
    by_cases ok : Accepted (ports l ext) resp
    · obtain ⟨_,exec,done⟩ := caller_ok enabled fit hv hp hg hr ok f
      exact ⟨_,_,exec,.done hp ok rfl done⟩
    · exact ⟨_,_,caller_bad enabled fit hf hv hp hg hr ok,.failed hp ok rfl rfl⟩
  · exact ⟨_,_,stale enabled.supports hf hv hp l ext,.stale hp rfl rfl⟩

#assert_axioms receive_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms receive_bad [propext, Classical.choice, Quot.sound] native []
#assert_axioms caller_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms caller_bad [propext, Classical.choice, Quot.sound] native []
#assert_axioms reject_world [propext] native []
#assert_axioms failure_world [propext] native []
#assert_axioms Attempt.worldEq [propext, Quot.sound] native []
#assert_axioms Attempt.normal [propext, Quot.sound] native []
#assert_axioms Attempt.reverted [propext, Quot.sound] native []
#assert_axioms attempt [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

