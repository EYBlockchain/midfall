import Midfall.Compiler.VmGates

/-!
Executable profile for the terminal pairing. The two G1 pointers are
named after the dual MSM. The helper consumes them in reverse order.
Every source interval must survive construction of the 768-byte input,
and all interpolated addresses and lengths must fit the EVM word.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Final

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM

structure Layout where
  scratch : Nat
  rhs : Nat
  lhs : Nat
  base : Nat
  neg : Nat
  result : Nat

def layout (l : Vm.Plan) : Layout where
  scratch := l.memory.finalPairingScratchMptr
  rhs := pn l.memory.pairingRhsMptr
  lhs := pn l.memory.pairingLhsMptr
  base := pn l.memory.vkMptr + 32 * VkHeaderSlot.g2Base.word
  neg := pn l.memory.vkMptr + 32 * VkHeaderSlot.negSG2Base.word
  result := l.memory.verifierReturnMptr

def precompileError : Nat := 0x84e81692
def proofError : Nat := 0xc3b0d8cd

def Layout.Fits (l : Layout) : Prop :=
  l.scratch + 768 ≤ 2^256 ∧ l.result + 32 ≤ 2^256 ∧
  l.rhs + 128 ≤ 2^256 ∧ l.base + 256 ≤ 2^256 ∧
  l.lhs + 128 ≤ 2^256 ∧ l.neg + 256 ≤ 2^256 ∧
  (l.scratch + 768 ≤ l.rhs ∨ l.rhs + 128 ≤ l.scratch) ∧
  (l.scratch + 768 ≤ l.base ∨ l.base + 256 ≤ l.scratch) ∧
  (l.scratch + 768 ≤ l.lhs ∨ l.lhs + 128 ≤ l.scratch) ∧
  (l.scratch + 768 ≤ l.neg ∨ l.neg + 256 ≤ l.scratch)

instance (l : Layout) : Decidable (l.Fits) := by unfold Layout.Fits; infer_instance

def Pinned (l : Layout) (cs : Inline.Consts) : Prop :=
  cs.lookup "PAIRING_RHS_MPTR" = some l.rhs ∧
  cs.lookup "PAIRING_LHS_MPTR" = some l.lhs ∧
  cs.lookup "G2_BASE_MPTR" = some l.base ∧
  cs.lookup "NEG_S_G2_BASE_MPTR" = some l.neg ∧
  cs.lookup "PAIRING_GAS_2PAIR" = some Yul.pairingTwoPairGasScheduled ∧
  cs.lookup "ERR_PRECOMPILE_FAILED" = some precompileError ∧
  cs.lookup "ERR_PROOF_REJECTED" = some proofError ∧
  cs.lookup "RETURN_MPTR" = some l.result

instance (l : Layout) (cs : Inline.Consts) : Decidable (Pinned l cs) := by
  unfold Pinned
  infer_instance

def check (o : CertOut) : Bool :=
  let l := layout o.out.plan
  decide (l.Fits ∧ Pinned l (constTableOf o.out.model))

theorem check_iff (o : CertOut) :
    check o = true ↔ (layout o.out.plan).Fits ∧
      Pinned (layout o.out.plan) (constTableOf o.out.model) := by
  simp only [check, decide_eq_true_eq]

theorem gas_exact : Yul.pairingTwoPairGasScheduled = Yul.pairingGasPairs 2 := by decide

#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms gas_exact [] native []

end Midfall.CheckedGenerator.Final
