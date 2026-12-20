import Midfall.Compiler.Evaluator.Dispatch
import Midfall.Compiler.Evaluator.Responses

/-! Source-level API for the standalone evaluator. The caller's internal
relation coincides with explicit dispatch of the parsed fallback including
lexical name lookup. The witness is independent of gas and call oracles. -/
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



open Bridge (Obs)
variable {cd : Bytes} {x : Obs}

theorem Shell.static_iff (h : Shell out ext plan src) (c : ExternalCalls) (g : ExternalGas)
    (kind : req.kind = .staticcall) :
    responds world lyt addr src req s resp ↔
    ∃ x, PublicRun c g src (fresh world lyt addr s req) x ∧ resp = responseOf s x.state := by
  have hz : (fresh world lyt addr s req).env.callvalue = 0 := rfl
  constructor
  · intro hr
    obtain ⟨_,t,trace,e⟩ := h.response_trace hr
    have bound := h.source
    obtain ⟨_,_,hp,_⟩ := h.source
    refine ⟨⟨committedState (fresh world lyt addr s req) t,.halt⟩,⟨⟨_,hp⟩,?_⟩,e⟩
    rw [ite_eq_left hz]
    exact ⟨_,_,_,trace.named bound c g,rfl⟩
  · rintro ⟨_,⟨⟨p,hp⟩,run⟩,e⟩
    rw [ite_eq_left hz] at run
    obtain ⟨_,t,o,run,rfl⟩ := run
    obtain ⟨rfl,trace⟩ := h.safe.every h.source run
    refine ⟨kind,p,[],t,.halt,hp,?_,e⟩
    rw [(h.source.parsed hp).2]
    exact trace.closed

theorem Shell.dispatched (h : Shell out ext plan src) (run : Dispatch c g src world cd x) :
    Verdict (ports out.out.plan ext) (stream out.out.plan plan) (core out plan)
      (Solidity.fresh world cd) x := by
  obtain ⟨_,hu,hv⟩ := h.safe.dispatch h.source world cd
  exact (hu _ _ _).mp run ▸ hv

theorem Certificate.dispatched (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (input : cd.data.toList = Request (ports out.out.plan ext) s)
    (zero : world.callvalue = 0) (run : Dispatch c g src world cd x) :
    ∃ bs, x.state.halted = some (.ret,bs) ∧ Answer out.out.plan m es ext bs := by
  have ev := (h.toShell.dispatched run).evaluated zero
  exact h.answer hc tri hn hs input (by rw [dispatch_free]; exact h.safe.fit.1) ev

structure PublicAPI (out : CertOut) (ext : QuotientExternal) (plan : PlannedQuotient)
    (src : Bytes) : Prop where
  binding : Bound src (generated out ext plan)
  guarded : ∀ c g s, Permissions.Safe c g (free s) [] s (generated out ext plan)
  dispatch : ∀ world cd, ∃ x, (∀ c g y, Dispatch c g src world cd y ↔ y = x) ∧
    Verdict (ports out.out.plan ext) (stream out.out.plan plan) (core out plan)
      (Solidity.fresh world cd) x
  slot : ∀ c g world lyt addr (req : Call) s resp, req.kind = .staticcall →
    (responds world lyt addr src req s resp ↔
      ∃ x, PublicRun c g src (fresh world lyt addr s req) x ∧ resp = responseOf s x.state)

theorem Shell.publicAPI (h : Shell out ext plan src) : PublicAPI out ext plan src :=
  ⟨h.source,h.safe.permissions,h.safe.dispatch h.source,
    fun c g _ _ _ _ _ _ => h.static_iff c g⟩

theorem check_public (ok : check n vk out B O ext src = true) :
    ∃ plan, Certificate n vk out B O ext src plan ∧ PublicAPI out ext plan src := by
  obtain ⟨plan,cert⟩ := check_sound ok
  exact ⟨plan,cert,cert.toShell.publicAPI⟩

#assert_axioms Shell.static_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.dispatched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.dispatched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_public [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

