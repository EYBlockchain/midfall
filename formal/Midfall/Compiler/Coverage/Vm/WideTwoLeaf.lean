import Midfall.Compiler.Coverage.Vm.WideRegular
import Midfall.Compiler.Coverage.SyntaxTwoLeafWitness

/-! The accepted two-leaf transcript meets the frozen opening-challenge side conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

open TwoLeaf (proof key instances model sample)

def twoRead (b : Bool) : {v // readPoint Backend.F1.input.E TwoLeaf.key (instances b)
    (Transcript.initFromBytes (proof b)) = v} :=
  ⟨_,by
    delta readPoint
    rw [Backend.F1.Fast.parseDef.property,Backend.F1.Fast.algebraDef.property,TwoLeaf.quick_eq b,TwoLeaf.start_eq b]⟩

set_option maxRecDepth 49152 in
theorem twoPass : tests 20 (twoRead true).val = true := by decide +kernel

theorem twoRegular (t : Target) :
    Regular (model t).E (model t).vk (sample true).inputs (sample true).proof := by
  apply regular (k := 20) (by rfl)
  change tests 20 (readPoint Backend.F1.input.E TwoLeaf.key (instances true)
    (Transcript.initFromBytes (proof true))) = true
  rw [(twoRead true).property]
  exact twoPass

#assert_axioms twoPass [propext, Classical.choice, Quot.sound] native []
#assert_axioms twoRegular [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
