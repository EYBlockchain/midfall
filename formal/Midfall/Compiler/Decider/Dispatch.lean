import Midfall.Compiler.Decider.Method
import Midfall.Compiler.Interface.Selectors

/-! Five disjoint dispatch outcomes for the two verifier shells. -/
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

open Solidity (Bundle viewOf At Exact top front mainBlock fresh Yes No invalid returns)
open YulSemantics (FunEnv VEnv ExecStmts Outcome)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Source (Body Verifier)
variable [DecidableEq G₂] {b : Bundle} {fuel : Nat} {target : Target} {z : Variant}
  {files : Files} {job : Build} {v : Verifier} {addr : U256} {qe : Option U256}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t : EvmState} {W : ExecEnv} {o : Obs} {p : Shell.Pin}
open Solidity (Bounds buildSelector authorizedSelector)
open Solidity.Interface (selector)
open Direct (word)
variable {value : U256}

def quotientSelector : Bytes := bytesFromNats [0x14,0x8f,0xe9,0x21]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
theorem quotient_selector : quotientSelector = selector "AUTHORIZED_QUOTIENT()" := by
  have h : abiSelector "AUTHORIZED_QUOTIENT()" = 0x148fe921 := by decide +kernel
  rw [selector,h]
  decide +kernel

theorem selectors : quotientSelector ≠ fnSigVerifyProof ∧
    quotientSelector ≠ buildSelector ∧ quotientSelector ≠ authorizedSelector := by decide +kernel

theorem quotient_suffix (suffix : Bytes) :
    bytesTake (quotientSelector ++ suffix) 0 4 = some quotientSelector := by
  have hs : quotientSelector.size = 4 := by decide +kernel
  rw [Midfall.Lowering.bytesTake_append_left (by omega)]
  exact bytesTake_whole_of_size hs

/-- The wrapper depends only on parsed declarations, immutable values and
call data. Getters are disjoint from verification, even when returning 1. -/
inductive Branch where
  | verify
  | buildId
  | authorized
  | evaluator
  | reject
  deriving DecidableEq

def dispatch (p : Shell.Pin) (value : U256) (cd : Bytes) : Branch :=
  match Solidity.dispatch value cd with
  | .verify => .verify
  | .buildId => .buildId
  | .authorized => .authorized
  | .reject =>
    if value = 0 ∧ p.isSome ∧ bytesTake cd 0 4 = some quotientSelector
      then .evaluator else .reject

theorem dispatch_iff : dispatch p value cd = .verify ↔
    value = 0 ∧ bytesTake cd 0 4 = some fnSigVerifyProof ∧ Bounds cd := by
  rw [← Solidity.dispatch_iff]
  unfold dispatch
  cases Solidity.dispatch value cd <;> simp
  split <;> decide

theorem dispatch_method (h : Runtime.Method cd) :
    dispatch p 0 cd = if Bounds cd then .verify else .reject := by
  rw [dispatch,Solidity.dispatch_method h]
  by_cases hb : Bounds cd <;> simp [hb,h.1,Ne.symm selectors.1]

theorem dispatch_value (hv : value ≠ 0) : dispatch p value cd = .reject := by
  have h : Solidity.dispatch value cd = .reject := by
    unfold Solidity.dispatch
    exact ite_eq_left hv
  rw [dispatch,h]
  exact ite_eq_right (fun x => hv x.1)

theorem dispatch_build (hb : bytesTake cd 0 4 = some buildSelector) :
    dispatch p 0 cd = .buildId := by
  simp [dispatch,Solidity.dispatch,hb,Solidity.Interface.distinct.2.1]

theorem dispatch_key (hk : bytesTake cd 0 4 = some authorizedSelector) :
    dispatch p 0 cd = .authorized := by
  simp [dispatch,Solidity.dispatch,hk,Solidity.Interface.distinct.2.2,
    Ne.symm Solidity.Interface.distinct.1]

theorem dispatch_evaluator (he : bytesTake cd 0 4 = some quotientSelector) :
    dispatch p 0 cd = if p.isSome then .evaluator else .reject := by
  simp [dispatch,Solidity.dispatch,he,selectors.1,selectors.2.1,selectors.2.2]

structure Context where
  world : ExecEnv
  authorized : U256
  evaluator : Option U256

def invoke (c : ExternalCalls) (gas : ExternalGas) (p : Shell.Pin) (v : Verifier)
    (C : Context) (cd : Bytes) (o : Obs) : Prop :=
  let st := fresh C.world cd
  match dispatch p C.world.callvalue cd with
  | .reject => o = invalid st
  | .buildId => o = returns st (word v.head.buildId)
  | .authorized => o = returns st C.authorized
  | .evaluator => ∃ e, C.evaluator = some e ∧ o = returns st e
  | .verify => ∃ x, assembly c gas v C.authorized C.evaluator st x ∧ o = Solidity.finish x

#assert_axioms quotient_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms quotient_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_build [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_evaluator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
