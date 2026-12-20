import Midfall.Compiler.Decider.Variant

/-! Static arithmetic checks and the native linearization commitment. -/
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

def connection (out : CertOut) (z : Variant) : Prop :=
  let md := out.out.model
  md.expectedQuotientLen = z.pin.map Prod.fst ∧
  md.expectedQuotientCodehash = z.pin.map Prod.snd ∧
  md.quotientExternal.isSome = z.pin.isSome ∧
  Source.Addresses out (constTableOf md) ∧ md.k < 2^256

instance (out : CertOut) (z : Variant) : Decidable (connection out z) := by
  unfold connection; dsimp only; infer_instance

/-- Arithmetic verification is performed over the exact selected code.
A successful external check includes the independently rendered callee
and the inlined call block with the two caller-side freshness checks. -/
def evaluate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) : Bool :=
  let o := b.base.output
  let l := o.out.plan
  decide (connection o z) && match z with
  | .literal => Solidity.verifiedArithmetic gi b.reads b.pieces b.base
  | .optimized d body =>
      decide (ptrAddr l.vkMptr = ptrAddr l.memory.vkMptr) &&
      Optimized.verify fuel d b.reads b.pieces body
  | .pinned ext p src =>
      Evaluator.check 1024 gi.vk o b.reads b.pieces ext src &&
      Evaluator.checkCaller (constTableOf o.out.model) l ext (some p) &&
      decide (Evaluator.Placed o ext)

inductive Evaluated (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Variant → Prop
  | literal : Solidity.verifiedArithmetic gi b.reads b.pieces b.base = true →
      Evaluated fuel gi b .literal
  | optimized {o fs body} : b.base = .direct o fs →
      ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr →
      Optimized.verify fuel o.build b.reads b.pieces body = true →
      Evaluated fuel gi b (.optimized o.build body)
  | pinned {ext p src q} : Evaluator.Certificate 1024 gi.vk b.base.output b.reads b.pieces ext src q →
      Evaluator.checkCaller (constTableOf b.base.output.out.model) b.base.output.out.plan ext (some p) = true →
      Evaluator.Placed b.base.output ext →
      Evaluated fuel gi b (.pinned ext p src)

omit [DecidableEq G₂] in
theorem evaluated (sel : Selected b target z) (ok : evaluate fuel gi b z = true) :
    connection b.base.output z ∧ Evaluated fuel gi b z := by
  unfold evaluate at ok
  obtain ⟨hc,h⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true hc,?_⟩
  cases sel with
  | vm | direct => exact .literal h
  | optimized hd _ =>
    dsimp only at h
    obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp h
    rw [hd] at hp
    exact .optimized hd (of_decide_eq_true hp) hv
  | external _ _ _ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨q,hq⟩ := Evaluator.check_sound h.1.1
    exact .pinned hq h.1.2 h.2

structure Engine (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target)
    (b : Bundle) (z : Variant) : Prop extends Plan gi target.mode b where
  input : InputOK gi target
  selected : Selected b target z
  linked : connection b.base.output z
  verified : Evaluated fuel gi b z

theorem Engine.query (h : Engine fuel gi target b z)
    (hw : Solidity.WeightsOK gi b M) (he : b.native gi M = .ok es)
    (alg : Solidity.LinearRead G₁) (y : FrR) :
    computeLinearizationCommitment es gi.vk alg.x y alg.xn alg.splittingFactor
      alg.quotientLimbComs = .ok (b.query gi alg y es) := by
  unfold Bundle.native at he
  rw [native_result h.gates h.structured M hw] at he
  apply Fold.query_correct
  split at he
  · cases he
    rw [List.toList_toArray]
    simpa only [specialize,List.map_map,Function.comp_def] using h.suitable.1
  · cases he

theorem Engine.scalars (h : Engine fuel gi target b z) (ha : Solidity.FromRead gi alg) :
    Evaluator.Scalars b.base.output alg :=
  Evaluator.Scalars.from_read h.env.domainN.1 h.env.domainN.2 ha

#assert_axioms evaluated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Engine.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Engine.scalars [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
