import Midfall.Compiler.Decider.Engine

/-! Common execution result for both inline numerator forms and the pinned evaluator. -/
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
open Solidity (Result WeightsOK QuotientValues Preserved)
open Direct.Structured (inverseFault)

/-- The inputs needed by the scalar evaluator after the weights. -/
structure Operands (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (M : Vm.Memory)
    (s : EvmState) (alg : Solidity.LinearRead G₁) : Prop where
  live : Live b.base.output.out.plan b.reads M s
  weights : WeightsOK gi b M
  read : Solidity.FromRead gi alg
  x : heap s (Source.xSlot b.base.output) = frWord alg.x

structure Effect (o : CertOut) (s t : EvmState) (alg : Solidity.LinearRead G₁)
    (y : FrR) (es : Direct.Terms r) : Prop extends Opening.Frame s t where
  values : QuotientValues o t alg y es
  keep : ∀ p, Middle.returnEnd o ≤ p → Preserved o p → heap t p = heap s p

def Executes (b : Bundle) (M : Vm.Memory) (s : EvmState)
    (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (alg : Solidity.LinearRead G₁)
    (code : Body) : Except Fault (Direct.Terms r) → Prop
  | .ok es =>
    ∃ t, ExecStmts (Dialect c gas) f V s code V t .normal ∧
      Effect b.base.output s t alg (M 0 (ySlot b.base.output.out.plan)) es
  | .error e => e = inverseFault ∧
    ∃ t, ExecStmts (Dialect c gas) f V s code V t .halt ∧ t.halted = some (.revert,[])

def Numerator (b : Bundle) (M : Vm.Memory) (s : EvmState)
    (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (code : Body) : Except Fault (Direct.Terms r) → Prop
  | .ok es => ∃ t, ExecStmts (Dialect c gas) f V s code V t .normal ∧
      Result b.base.output.out.plan M s t es
  | .error e => e = inverseFault ∧
    ∃ t, ExecStmts (Dialect c gas) f V s code V t .halt ∧ t.halted = some (.revert,[])

theorem literal (h : Plan gi m b)
    (ok : Solidity.verifiedArithmetic gi b.reads b.pieces b.base = true)
    (live : Live b.base.output.out.plan b.reads M s) (hw : WeightsOK gi b M)
    (pow : Power b.base f) (hr : V.get "r" = some (word r)) :
    Numerator b M s f V b.numeratorBlock (b.native gi M) := by
  have hn := compute h ok live hw pow hr
  cases he : b.native gi M with
  | ok es => rw [he] at hn; exact hn
  | error e =>
    rw [he] at hn
    obtain ⟨hf,t,ht,hx⟩ := hn
    exact ⟨hf,t,ht,by rw [hx]⟩

theorem optimized {o : Direct.Product} {fs body : Body}
    (h : Plan gi m b) (hd : b.base = .direct o fs)
    (hp : ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr)
    (ok : Optimized.verify fuel o.build b.reads b.pieces body = true)
    (live : Live b.base.output.out.plan b.reads M s) (hw : WeightsOK gi b M)
    (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) :
    Numerator b M s f V (Optimized.guardedCode o.build b.pieces body) (b.native gi M) := by
  obtain ⟨hg,hv⟩ : Direct.Generated gi o ∧ Direct.Specific o := by
    have he := h.lowered
    rw [hd] at he
    cases he with
    | direct h _ hv => exact ⟨h,hv⟩
  rw [hd] at live
  have setup : Setup o.build b.reads M (M 0 (ySlot o.result.out.plan)) s :=
    ⟨live.reads,by rw [hg.plan.challenge]; exact live.y,
      Solidity.table_constants s hv hp live⟩
  obtain ⟨t,u,ht,hm⟩ := Optimized.guarded f V ok h.covered h.structured hg.gates setup hw
  have hn := native_result hg.gates h.structured M hw
  unfold Bundle.native
  rw [hn] at hm ⊢
  by_cases good : b.pieces.good M
  · rw [ite_eq_left good] at hm ⊢
    cases hm with
    | success effect =>
      refine ⟨t,ht,?_⟩
      rw [hd]
      exact Solidity.direct_result (B := b.reads) (O := b.pieces) s hg.plan hv.1 effect (by simp)
  · rw [ite_eq_right good] at hm ⊢
    cases hm with
    | inverse hx => exact ⟨rfl,t,ht,by rw [hx]⟩

theorem Engine.linearize (h : Engine fuel gi target b z) (ha : Solidity.FromRead gi alg)
    (f : FunEnv (Dialect c gas)) (hr : V.get "r" = some (word r))
    (hx : heap s (Source.xSlot b.base.output) = frWord alg.x) :
    ∃ t, ExecStmts (Dialect c gas) f V s (Solidity.linearPart gi b.base) V t .normal ∧
      Solidity.Delivered b.base s t alg := by
  obtain ⟨_,_,_,⟨hs,hd,hn,_,hsb,hdb⟩,hk⟩ := h.linked
  have run := Linear.emitted f s V _ b.base.output.out.model.k _ _ hs hd hn
    (by decide : r < 2^256) hr hk (by omega) (by omega) alg.x hx
  refine ⟨_,run,?_⟩
  have he := Linear.effects s b.base.output.out.model.k
    (Source.xSlot b.base.output) (Source.quotientSlot b.base.output) alg.x
  have scalars := h.scalars ha
  unfold Solidity.Delivered
  rw [scalars.1,scalars.2]
  exact ⟨he.1,he.2.1,he.2.2.1,rfl⟩

theorem Engine.inlined {code : Body} (h : Engine fuel gi target b z)
    (ha : Operands gi b M s alg) (hr : V.get "r" = some (word r))
    (hn : Numerator b M s f V code (b.native gi M)) :
    Executes b M s f V alg (code ++ Solidity.linearPart gi b.base) (b.native gi M) := by
  cases he : b.native gi M with
  | error e =>
    rw [he] at hn
    obtain ⟨hf,t,ht,hx⟩ := hn
    exact ⟨hf,t,Sequence.stop ht (by decide) _,hx⟩
  | ok es =>
    rw [he] at hn
    obtain ⟨u,hu,hd⟩ := hn
    obtain ⟨t,ht,hq⟩ := h.linearize ha.read f hr ((hd.frame _ h.slots.1.1).trans ha.x)
    have combined := Solidity.combine s hd hq h.slots
    refine ⟨t,Sequence.append hu ht,?_,combined.values,fun p _ hp => combined.frame p hp⟩
    rw [combined.state]
    exact ⟨Bridge.WorldEq.refl _,rfl,rfl⟩

#assert_axioms literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Engine.linearize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Engine.inlined [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
