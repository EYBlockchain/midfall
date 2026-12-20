import Midfall.Compiler.VmExecution.Program
import Midfall.Compiler.At

/-!
Resolve the helper at the top level of the parsed verifier. The closed
prefix cannot shadow it. The source decomposition check fixes the suffix,
whose own declarations cannot replace an earlier function in Yul lookup.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV2 Midfall.Generator.Certified

namespace Pow

theorem nonshadow_append (a b : Block) :
    nonshadow (a ++ b) = (nonshadow a && nonshadow b) := by
  simp only [nonshadow, List.all_append]

theorem present_after {a : Block} (h : nonshadow a = true) (b : Block) :
    present (a ++ b) = present b := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    simp only [nonshadow, List.all_cons, Bool.and_eq_true] at h
    rw [List.cons_append]
    cases s <;> try exact ih h.2
    rename_i n ps rs code
    rw [present, ite_eq_right (show n ≠ "q_pow5" by simpa using h.1)]
    exact ih h.2

theorem present_append {a : Block} (h : present a = true) (b : Block) :
    present (a ++ b) = true := by
  induction a with
  | nil => contradiction
  | cons s a ih =>
    rw [List.cons_append]
    cases s <;> try exact ih h
    rw [present] at h ⊢
    split at h <;> rename_i hn
    · rw [ite_eq_left hn]
      exact h
    · rw [ite_eq_right hn]
      exact ih h

end Pow

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {mode : Solidity.Mode} {out : CertOut}

private theorem no_shadow_aux (cs : Source.Table) (a b : Block) (addr : U256)
    (ha : Solidity.DisjointNames cs a)
    (h1 : Solidity.DisjointNames cs (a ++ Source.bindVk addr))
    (hp : (Pow.nonshadow (Inline.inlineContractConstants cs a) &&
      Pow.nonshadow (Inline.inlineContractConstants cs b)) = true) :
    Pow.nonshadow (Inline.inlineContractConstants cs (a ++ Source.bindVk addr ++ b)) = true := by
  rw [Solidity.cut h1, Solidity.cut ha, Pow.nonshadow_append, Pow.nonshadow_append]
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hp
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨left,rfl⟩,right⟩

theorem no_shadow (cert : Solidity.Certified gi mode (.qvm out))
    (hp : prefixSafe out = true) (addr : U256) :
    Pow.nonshadow (Solidity.closed (.qvm out) (Solidity.pre gi (.qvm out) addr)) = true := by
  obtain ⟨v,hv⟩ := cert.source
  have safe := Solidity.pre_safe hv addr
  unfold Solidity.pre at safe
  have h1 := (Solidity.disjoint_append.mp safe).1
  have h2 := (Solidity.disjoint_append.mp h1).1
  have hvw : Solidity.viewOf gi (.qvm out) = planViewOf out.out.plan out.out.model none := by
    change planViewOf out.out.plan out.out.model gi.cfg.accumulator = _
    rw [cert.common.shape.noAcc]
  unfold Solidity.pre Solidity.closed
  rw [hvw]
  exact no_shadow_aux _ _ _ _ h2 h1 hp

theorem scope_available (cert : Solidity.Certified gi mode (.qvm out))
    (hp : prefixSafe out = true) (addr : U256) (c : ExternalCalls) (gas : ExternalGas) :
    Pow.Available (usePow out) (Solidity.scope c gas gi (.qvm out) addr) := by
  obtain ⟨v,hv⟩ := cert.source
  unfold Solidity.scope
  rw [← Solidity.body_eq hv addr]
  intro enabled
  have present : Pow.present (v.body addr) = true := by
    rw [Solidity.slices hv addr]
    apply Pow.present_append
    apply Pow.present_append
    rw [Pow.present_after (no_shadow cert hp addr)]
    exact enabled
  exact Pow.available_of_present (c := c) (gas := gas) [] present rfl

theorem validated (cert : Solidity.Certified gi mode (.qvm out)) :
    Vm.validate gi.vk (Arithmetic.packetPlan gi.vk out.out.plan) = true := by
  cases cert.evidence with
  | qvm _ h => exact (Vm.validate_iff _ _).mpr h

#assert_axioms no_shadow [propext, Classical.choice, Quot.sound] native []
#assert_axioms scope_available [propext, Classical.choice, Quot.sound] native []
#assert_axioms validated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
