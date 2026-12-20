import Midfall.Compiler.Evaluator.Calls
import Midfall.Compiler.Evaluator.Certificate

/-!
Every request to the evaluator has a unique response. Calldata and
the checked instruction bytes characterize success. On verifier
requests the response is the native signed numerator and all selector
coefficients. Entry is a fresh callee frame with zero call value.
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


def Match (out : CertOut) (ext : QuotientExternal) (plan : PlannedQuotient)
    (s : EvmState) (req : Call) (world : ExecEnv) (lyt : Layout) (addr : U256) : Prop :=
  Admitted (ports out.out.plan ext) (stream out.out.plan plan) (fresh world lyt addr s req)

theorem response_ret (h : u.halted = some (.ret,bs)) :
    responseOf s (committedState t u) = ⟨true,bs,CallWorld.ofState s⟩ := by
  rw [committedState,h]
  change responseOf s u = _
  rw [responseOf,h]

theorem response_revert (h : u.halted = some (.revert,[])) :
    responseOf s (committedState t u) = ⟨false,[],CallWorld.ofState s⟩ := by
  rw [committedState,h]
  rfl

theorem Shell.responds_total (h : Shell out ext plan src)
    (world : ExecEnv) (lyt : Layout) (addr : U256) (s : EvmState)
    (req : Call) (kind : req.kind = .staticcall) :
    ∃ resp, responds world lyt addr src req s resp := by
  obtain ⟨p,_,hp,_,_,_,eq⟩ := h.source
  obtain ⟨_,t,ht⟩ := h.safe.total (fresh world lyt addr s req)
  refine ⟨_,kind,p,[],t,.halt,hp,?_,rfl⟩
  rw [eq]
  exact ht.closed

theorem Shell.response_trace (h : Shell out ext plan src)
    (hr : responds world lyt addr src req s resp) :
    ∃ xs t, Trace (ports out.out.plan ext) (stream out.out.plan plan) (core out plan)
      (fresh world lyt addr s req) xs t ∧
      resp = responseOf s (committedState (fresh world lyt addr s req) t) := by
  obtain ⟨_,p,_,_,_,hp,run,eq⟩ := hr
  rw [(h.source.parsed hp).2] at run
  obtain ⟨_,_,_,trace⟩ := h.safe.closed run
  exact ⟨_,_,trace,eq⟩

theorem Shell.response_iff (h : Shell out ext plan src)
    (hr : responds world lyt addr src req s resp) :
    resp.success = true ↔ Match out ext plan s req world lyt addr := by
  obtain ⟨_,_,trace,rfl⟩ := h.response_trace hr
  unfold Match
  cases trace.evaluation with
  | rejected bad stop => simp [response_revert stop,bad]
  | returned good _ _ stop _ => simp [response_ret stop,good]

theorem Shell.error (h : Shell out ext plan src)
    (hr : responds world lyt addr src req s resp) (bad : resp.success = false) :
    resp.returndata = [] := by
  obtain ⟨_,_,trace,rfl⟩ := h.response_trace hr
  cases trace.evaluation with
  | rejected _ stop => rw [response_revert stop]
  | returned _ _ _ stop _ => rw [response_ret stop] at bad; contradiction

theorem Shell.wrong_size (h : Shell out ext plan src)
    (hr : responds world lyt addr src req s resp) (bound : req.input.length < 2^256)
    (hlen : req.input.length ≠ ext.frameLen) : resp.success = false ∧ resp.returndata = [] := by
  have bad : resp.success = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have hl := ((h.response_iff hr).mp yes).2.1
    exact hlen ((Length.exact h.safe.fit bound).mp hl)
  exact ⟨bad,h.error hr bad⟩

theorem Certificate.responds (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (input : req.input = Request (ports out.out.plan ext) s)
    (hr : Evaluator.responds world lyt addr src req s resp) :
    resp.success = true ∧ Answer out.out.plan m es ext resp.returndata ∧
      resp.world = CallWorld.ofState s := by
  obtain ⟨_,_,trace,rfl⟩ := h.toShell.response_trace hr
  have hp : free (fresh world lyt addr s req) ≤ (ports out.out.plan ext).output := by
    rw [fresh_free]
    exact h.safe.fit.1
  obtain ⟨_,stop,answer⟩ := h.answer hc tri hn hs input hp trace.evaluation
  rw [response_ret stop]
  exact ⟨rfl,answer,rfl⟩

theorem Certificate.request (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (input : req.input = Request (ports out.out.plan ext) s)
    (kind : req.kind = .staticcall) (target : req.target = addr)
    (product : PairingProduct) (world : ExecEnv) (lyt : Layout) :
    ∃ resp, (calls product world lyt addr src).Call req s resp ∧
      resp.success = true ∧ Answer out.out.plan m es ext resp.returndata ∧
      resp.world = CallWorld.ofState s := by
  obtain ⟨_,hr⟩ := h.toShell.responds_total world lyt addr s req kind
  exact ⟨_,.inr ⟨by rw [target]; simp,hr⟩,h.responds hc tri hn hs input hr⟩

#assert_axioms response_ret [propext] native []
#assert_axioms response_revert [propext] native []
#assert_axioms Shell.responds_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.response_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.response_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.wrong_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.responds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.request [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

