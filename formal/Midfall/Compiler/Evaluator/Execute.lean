import Midfall.Compiler.Evaluator.Result

/-!
The deployment binding identifies the actual source implementing a
pinned address. It is an explicit environmental condition, independent
of the comparisons performed by the caller. The source-level calls
machine satisfies it at every evaluator address separate from the
precompiles. GAS requires an available answer, never a particular value.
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

open Midfall.LoweringV2 (constTableOf)
open Direct (heap)
open Vm.Execution (Free mainSlot)


def GasReady (g : ExternalGas) : Prop := ∀ s, ∃ amount, g.Gas s amount

theorem GasReady.ofFun (gas : EvmState → U256) : GasReady (.ofFun gas) :=
  fun s => ⟨gas s,rfl⟩

def BoundAt (c : ExternalCalls) (world : ExecEnv) (lyt : Layout)
    (addr : U256) (pin : Pin) (src : Bytes) : Prop :=
  ∀ (req : Call) (s : EvmState) (resp : CallResponse),
    req.kind = .staticcall → req.target = addr → Pinned pin s.env addr →
    (c.Call req s resp ↔ responds world lyt addr src req s resp)

theorem calls_bound (product : PairingProduct) (world : ExecEnv) (lyt : Layout)
    (src : Bytes) (pin : Pin) (ha : Separate addr) :
    BoundAt (calls product world lyt addr src) world lyt addr pin src := by
  intro req s resp _ target _
  have key : (accountKey req.target == accountKey addr) = true := by simp [target]
  constructor
  · rintro (honest|⟨_,h⟩)
    · exact (Bridge.honestOf_target_not_evalAddr honest key ha).elim
    · exact h
  · exact fun h => Or.inr ⟨key,h⟩

theorem Certificate.installed (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (bound : BoundAt c world lyt addr pin src) (hp : Pinned pin s.env addr)
    (amount : U256) : ∃ resp, c.Call (Evaluator.request (ports out.out.plan ext) s addr amount) s resp ∧
      Accepted (ports out.out.plan ext) resp ∧ Answer out.out.plan m es ext resp.returndata := by
  let rq := Evaluator.request (ports out.out.plan ext) s addr amount
  obtain ⟨resp,hr⟩ := h.toShell.responds_total world lyt addr s rq rfl
  obtain ⟨success,hans,_⟩ := h.responds hc tri hn hs rfl hr
  have hv : Valid (ports out.out.plan ext) resp := ⟨success,hans.size,hans.magic⟩
  exact ⟨_,(bound _ _ _ rfl rfl hp).mpr hr,hv.accepted,hans⟩

theorem Certificate.invoke (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (bound : BoundAt c world lyt addr pin src) (hp : Pinned pin s.env addr)
    (enabled : Enabled (ports out.out.plan ext).output c g impl)
    (hg : g.Gas s amount) (f : FunEnv (machine impl))
    (hv : VEnv.get V "quotientEvaluator" = some addr) :
    ∃ t, ExecStmts (machine impl) f V s (caller out.out.plan ext (some pin)) V t .normal ∧
      Result out.out.plan ext B m s t es := by
  obtain ⟨_,hr,ok,answer⟩ := h.installed hc tri hn hs bound hp amount
  obtain ⟨_,run,done⟩ := caller_ok enabled h.safe.fit hv hp hg hr ok f
  exact ⟨_,run,h.result hs done answer⟩

theorem Certificate.execute (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (bound : BoundAt c world lyt addr pin src) (hp : Pinned pin s.env addr)
    (gas : GasReady g) (f : FunEnv (Dialect c g))
    {V : VEnv (Dialect c g)} (hv : VEnv.get V "quotientEvaluator" = some addr) :
    ∃ t, ExecStmts (Dialect c g) f V s (caller out.out.plan ext (some pin)) V t .normal ∧
      Result out.out.plan ext B m s t es := by
  obtain ⟨_,hg⟩ := gas s
  exact h.invoke hc tri hn hs bound hp (Enabled.standard _ c g) hg f hv

theorem Certificate.permitted (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (bound : BoundAt c world lyt addr pin src) (hp : Pinned pin s.env addr)
    (gas : GasReady g) (lim : floor ≤ (ports out.out.plan ext).output)
    (f : FunEnv (Permissions.guarded c g floor))
    {V : VEnv (Permissions.guarded c g floor)}
    (hv : VEnv.get V "quotientEvaluator" = some addr) :
    ∃ t, ExecStmts (Permissions.guarded c g floor) f V s
      (caller out.out.plan ext (some pin)) V t .normal ∧
      Result out.out.plan ext B m s t es := by
  obtain ⟨_,hg⟩ := gas s
  exact h.invoke hc tri hn hs bound hp (Enabled.guarded c g lim) hg f hv

theorem Certificate.every (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es) (hs : Live out.out.plan B m s)
    (bound : BoundAt c world lyt addr pin src) (hp : Pinned pin s.env addr)
    (gas : GasReady g) (fc : c.Functional) (fg : g.Functional)
    {f : FunEnv (Dialect c g)} {V W : VEnv (Dialect c g)}
    (hv : VEnv.get V "quotientEvaluator" = some addr)
    (run : ExecStmts (Dialect c g) f V s (caller out.out.plan ext (some pin)) W t o) :
    W = V ∧ o = .normal ∧ Result out.out.plan ext B m s t es := by
  obtain ⟨_,exec,post⟩ := h.execute hc tri hn hs bound hp gas f hv
  obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic fc fg) run exec
  exact ⟨rfl,rfl,post⟩

#assert_axioms GasReady.ofFun [] native []
#assert_axioms calls_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.permitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.every [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

