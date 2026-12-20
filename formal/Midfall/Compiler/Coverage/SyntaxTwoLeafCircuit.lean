import Midfall.Compiler.Coverage.Vm.TwoLeafKey
import Midfall.Compiler.Coverage.Rotation.Envelope

/-! Independent input checks on the full two-leaf public-test key. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

theorem wellformed : Domain key := (domain_iff key).mp (by decide +kernel)

theorem queries : Queries key.cs := (queriesOK_iff key.cs).mp (by decide +kernel)

theorem nodes : Nodes key.cs := by decide +kernel

theorem limits : Dimensions key.cs key.csDegree 16 9 :=
  (dimensionsOK_iff ..).mp (by decide +kernel)

theorem circuit : Circuit key 16 := ⟨wellformed,queries,nodes,9,limits⟩

theorem rotation : Rotation.Fits key 16 := by decide +kernel

#assert_axioms wellformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms nodes [propext, Classical.choice, Quot.sound] native []
#assert_axioms limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms circuit [propext, Classical.choice, Quot.sound] native []
#assert_axioms rotation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
