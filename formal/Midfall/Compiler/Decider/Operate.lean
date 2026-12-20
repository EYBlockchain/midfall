import Midfall.Compiler.Decider.Arithmetic

/-! Arithmetic totality and deterministic agreement for the emitted implementations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable [DecidableEq G₂]
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}

def Available (b : Bundle) (z : Variant) (f : FunEnv (Dialect c gas))
    (V : VEnv (Dialect c gas)) (s : EvmState) : Prop :=
  match z with
  | .literal => Power b.base f
  | .optimized _ _ => True
  | .pinned _ pin src =>
    ∃ world lyt addr, Evaluator.BoundAt c world lyt addr pin src ∧
      Evaluator.Pinned pin s.env addr ∧ Evaluator.GasReady gas ∧
      V.get "quotientEvaluator" = some addr

omit [DecidableEq G₂] [Group G₁] [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
theorem external_effect (hx : out.out.model.quotientExternal = some ext)
    {y : FrR} (h : Evaluator.Post out ext alg y es s t) : Effect out s t alg y es := by
  refine ⟨h.toFrame,h.values,?_⟩
  rw [Middle.returnEnd,hx]
  exact h.frame

theorem Engine.run (h : Engine fuel gi target b z) (ha : Operands gi b M s alg)
    (hr : V.get "r" = some (word r)) (hw : Available b z f V s) :
    Executes b M s f V alg (z.code gi b) (b.native gi M) := by
  cases h.verified with
  | literal ok =>
    exact h.inlined ha hr (literal h.toPlan ok ha.live ha.weights hw hr)
  | optimized hd hp ok =>
    exact h.inlined ha hr (optimized h.toPlan hd hp ok ha.live ha.weights f V)
  | pinned cert _ place =>
    obtain ⟨world,lyt,addr,bound,pinned,gas,hv⟩ := hw
    have ready := cert.quotient place (h.scalars ha.read) h.structured h.covered
      ha.live ha.weights ha.x bound pinned gas f hv hr
    change Evaluator.Computes _ _ _ _ _ _ _ _ _ (b.native gi M) at ready
    cases he : b.native gi M with
    | ok es =>
      rw [he] at ready
      obtain ⟨t,ht,post⟩ := ready
      exact ⟨t,ht,external_effect cert.profile post⟩
    | error e =>
      rw [he] at ready
      obtain ⟨hf,t,ht,hx⟩ := ready
      exact ⟨hf,t,ht,by rw [hx]⟩

/-- Every execution has the same status and result. This includes arithmetic
errors even when they occur before a possible external call. -/
theorem Engine.every (h : Engine fuel gi target b z) (ha : Operands gi b M s alg)
    (hr : V.get "r" = some (word r)) (hw : Available b z f V s)
    (fc : c.Functional) (fg : gas.Functional)
    {W : VEnv (Dialect c gas)} {e : YulSemantics.Outcome}
    (he : ExecStmts (Dialect c gas) f V s (z.code gi b) W t e) :
    W = V ∧ match b.native gi M with
      | .ok es => e = .normal ∧
        Effect b.base.output s t alg (M 0 (ySlot b.base.output.out.plan)) es
      | .error err => err = Direct.Structured.inverseFault ∧ e = .halt ∧
        t.halted = some (.revert,[]) := by
  have run := h.run ha hr hw
  cases eq : b.native gi M with
  | ok es =>
    rw [eq] at run
    obtain ⟨u,exec,post⟩ := run
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic fc fg) he exec
    exact ⟨rfl,rfl,post⟩
  | error err =>
    rw [eq] at run
    obtain ⟨fault,u,exec,post⟩ := run
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic fc fg) he exec
    exact ⟨rfl,fault,rfl,post⟩

#assert_axioms external_effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Engine.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Engine.every [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
