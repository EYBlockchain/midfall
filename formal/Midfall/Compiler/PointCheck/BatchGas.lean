import Midfall.Compiler.PointCheck.Layout
import Midfall.Compiler.Opening.Records

/-! EIP-2537 scheduled precompile gas only. The cost model uses the input
length, regardless of scalar values. These results do not meter Yul, prove
gas forwarding, or relate a compiled bytecode trace to the given frame. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.BatchGas

open Midfall Midfall.Lowering Midfall.Generator
open Midfall.Yul (g1MsmGasPairs g1MsmOnePairGasScheduled g1MsmRelation)
open Midfall.CheckedGenerator.PointCheck (offsets consecutive plan start stop)
open YulSemantics.EVM (EvmState)

theorem frame_cost (s : EvmState) (p k : Nat) :
    g1MsmRelation.gas (bytesAt s p (k * 160)) = g1MsmGasPairs k := by
  change g1MsmGasPairs ((bytesAt s p (k * 160)).size / 160) = _
  rw [Opening.bytesAt_size, Nat.mul_div_cancel _ (by decide : 0 < 160)]

theorem count (pv : PlanView) :
    (offsets pv).length = (plan pv).prefixG1Count + 2 := by
  have aux (n p : Nat) : (consecutive n p).length = n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => rw [consecutive, List.length_cons, ih]
  rw [PointCheck.offsets_eq, List.length_append, aux]
  rfl

theorem schedule :
    Yul.g1MsmPairBytes * 34 = 5440 ∧ g1MsmGasPairs 1 = g1MsmOnePairGasScheduled ∧
    34 * g1MsmOnePairGasScheduled = 408000 ∧ g1MsmGasPairs 34 = 254184 ∧
    34 * g1MsmOnePairGasScheduled - g1MsmGasPairs 34 = 153816 := by
  decide +kernel

/-- Instantiates the plan at the two observed cursor bounds. On the full
preflight path all offsets are checked. The comparison excludes call
overhead, memory, control flow and all other verifier stages. -/
theorem ivc (pv : PlanView) (first : start pv = 100) (last : stop pv = 4196)
    (s : EvmState) (p : Nat) :
    (offsets pv).length = 34 ∧
    g1MsmRelation.gas (bytesAt s p ((offsets pv).length * 160)) = 254184 ∧
    (offsets pv).length * g1MsmOnePairGasScheduled =
      g1MsmRelation.gas (bytesAt s p 5440) + 153816 := by
  unfold stop at last
  have slots : (offsets pv).length = 34 := by rw [count]; omega
  rw [slots, frame_cost]
  decide +kernel

#assert_axioms frame_cost [propext] native []
#assert_axioms count [propext, Quot.sound] native []
#assert_axioms schedule [propext] native []
#assert_axioms ivc [propext, Quot.sound] native []

end Midfall.CheckedGenerator.BatchGas
