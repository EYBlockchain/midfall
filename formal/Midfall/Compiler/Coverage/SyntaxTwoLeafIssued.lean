import Midfall.Compiler.Coverage.SyntaxTwoLeafCircuit
import Midfall.Compiler.Coverage.Vm.TwoLeafModel
import Midfall.Compiler.Coverage.SyntaxStageDelivery
import Midfall.Compiler.WidenedWitness.Replay

/-! Closed generation and receipt checks for F2 in all four Solidity modes. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open WidenedWitness (pinned)
open Midfall.LoweringV3

theorem advertised {t : Decider.Target} (hl : Legal t) : Advertised t input :=
  ⟨circuit,represents,suffix,hl⟩

theorem pinnedLegal : Legal pinned := by decide +kernel

theorem counts (t : Decider.Target) : WidenedWitness.Counts (model t) 32 102 5 := by
  constructor
  · change parseTraceReadCount key + readAlgebraQuotientCount Features.solidity key = 32
    decide +kernel
  · change NativeSchedule.evalCount key = 102
    decide +kernel
  · change NativeSchedule.pointSetCount? key = some 5
    decide +kernel

/-- All four targets share the same setup, key, instance count and accumulator offset. -/
def Issued (t : Decider.Target) : Prop :=
  ∃ a r, Delivered (deliveryBudget input t) input t (model t) a r

theorem issued {t : Decider.Target} (hl : Legal t) : Issued t :=
  delivered (advertised hl) (denotes t) rotation

theorem fourIssued :
    Issued .qvm ∧ Issued pinned ∧ Issued .direct ∧ Issued (.optimized {}) :=
  ⟨issued trivial,issued pinnedLegal,issued trivial,issued (by decide)⟩

theorem optimizedIssued {opts : Optimized.Options} (ho : options opts) :
    Issued (.optimized opts) := issued ho

#assert_axioms advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinnedLegal [propext, Classical.choice, Quot.sound] native []
#assert_axioms counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms issued [propext, Classical.choice, Quot.sound] native []
#assert_axioms fourIssued [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimizedIssued [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
