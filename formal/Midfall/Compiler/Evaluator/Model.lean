import Midfall.Compiler.Evaluator.Congruence
import Midfall.Compiler.Evaluator.Responses
import Midfall.LoweringV3.WideningStages

/-! Relate the execution of this parsed source to the wider evaluator
entry-frame relation. The arbitrary prologue scratch bytes and allocation
watermark in that relation do not change the observable answer. The
legacy definitions supply the types of the interface only. -/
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



open Midfall.LoweringW (EvalObject EvalEntry EvalBodyTotal evalModel EvaluatorTrust)

def modelObject (out : CertOut) (ext : QuotientExternal) (plan : PlannedQuotient) : EvalObject :=
  ⟨generated out ext plan,(ports out.out.plan ext).output⟩

theorem Shell.total (h : Shell out ext plan src) : EvalBodyTotal (modelObject out ext plan) := by
  intro _ _ _ _ _ s _
  obtain ⟨_,t,trace⟩ := h.safe.total s
  exact ⟨[],t,.halt,trace.closed⟩

theorem Shell.entry (h : Shell out ext plan src) :
    EvalEntry (modelObject out ext plan) world lyt addr s req (fresh world lyt addr s req) := by
  refine ⟨⟨_,_,rfl⟩,fresh_clear,?_⟩
  change free (fresh world lyt addr s req) ≤ (ports out.out.plan ext).output
  rw [fresh_free]
  exact h.safe.fit.1

theorem Shell.entryEq (h : Shell out ext plan src)
    (e : EvalEntry (modelObject out ext plan) world lyt addr s req u) :
    EntryEq (ports out.out.plan ext) u (fresh world lyt addr s req) := by
  refine ⟨?_,e.fmp,h.entry.fmp,?_⟩
  · obtain ⟨_,_,rfl⟩ := e.shape
    rfl
  · intro i hi
    have lo := h.safe.fit.1.trans hi
    exact (e.zeroAbove i lo).trans (fresh_clear i lo).symm

theorem Shell.model_trace (h : Shell out ext plan src)
    (hr : evalModel (modelObject out ext plan) world lyt addr req s resp) :
    ∃ xs t, Trace (ports out.out.plan ext) (stream out.out.plan plan) (core out plan)
      (fresh world lyt addr s req) xs t ∧
      resp = responseOf s (committedState (fresh world lyt addr s req) t) := by
  obtain ⟨u,_,_,_,e,run,rfl⟩ := hr
  obtain ⟨_,_,_,trace⟩ := h.safe.closed run
  obtain ⟨_,_,reference⟩ := h.safe.total (fresh world lyt addr s req)
  refine ⟨_,_,reference,?_⟩
  have same := h.safe.same (h.entryEq e) trace.evaluation reference.evaluation
  cases reference.evaluation with
  | rejected _ stop => rw [response_revert stop,response_revert (same.trans stop)]
  | returned _ _ _ stop _ => rw [response_ret stop,response_ret (same.trans stop)]

/-- The concrete source relation and arbitrary-entry closed model agree
on every STATICCALL, including on malformed data and failing requests. -/
theorem Shell.model_iff (h : Shell out ext plan src) (kind : req.kind = .staticcall) :
    responds world lyt addr src req s resp ↔
      evalModel (modelObject out ext plan) world lyt addr req s resp := by
  constructor
  · intro hr
    obtain ⟨_,t,trace,eq⟩ := h.response_trace hr
    exact ⟨_,[],t,.halt,h.entry,trace.closed,eq⟩
  · intro hr
    obtain ⟨_,t,trace,eq⟩ := h.model_trace hr
    obtain ⟨p,_,hp,_,_,_,bound⟩ := h.source
    refine ⟨kind,p,[],t,.halt,hp,?_,eq⟩
    rw [bound]
    exact trace.closed

/-- A request supplied as a list can only be checked at its EVM size
word. Every STATICCALL frame built by the caller meets the explicit
representability bound by `Request.bound`. -/
theorem Shell.model_wrong_size (h : Shell out ext plan src)
    (hr : evalModel (modelObject out ext plan) world lyt addr req s resp)
    (bound : req.input.length < 2^256) (hlen : req.input.length ≠ ext.frameLen) :
    resp.success = false ∧ resp.returndata = [] := by
  obtain ⟨_,_,trace,rfl⟩ := h.model_trace hr
  cases trace.evaluation with
  | rejected _ stop => rw [response_revert stop];exact ⟨rfl,rfl⟩
  | returned ok _ _ _ _ =>
    exact False.elim (hlen ((Length.exact h.safe.fit bound).mp ok.2.1))

theorem Certificate.model (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (input : req.input = Request (ports out.out.plan ext) s)
    (hr : evalModel (modelObject out ext plan) world lyt addr req s resp) :
    resp.success = true ∧ Answer out.out.plan m es ext resp.returndata ∧
      resp.world = CallWorld.ofState s := by
  obtain ⟨_,_,trace,rfl⟩ := h.toShell.model_trace hr
  obtain ⟨_,stop,answer⟩ := h.answer hc tri hn hs input h.toShell.entry.fmp trace.evaluation
  rw [response_ret stop]
  exact ⟨rfl,answer,rfl⟩

section
variable {G₁ G₂ Gₜ : Type} [Fact (Nat.Prime p)]
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]

/-- Witness the external-backend assumption with an actual run of the
parsed source from the explicit fresh frame. No binary or hash property
is inferred from the on-chain pin. -/
theorem Shell.trust (h : Shell out ext plan src) (R : LoweringV2.Render p G₁ G₂ Gₜ)
    (world : ExecEnv) (lyt : Layout) (addr : U256) :
    EvaluatorTrust R (modelObject out ext plan) world lyt addr (responds world lyt addr src) :=
  ⟨fun _ _ _ kind _ => h.model_iff kind,fun _ _ _ => responds_quiet⟩

end

#assert_axioms Shell.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.entryEq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.model_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.model_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.model_wrong_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.model [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.trust [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

