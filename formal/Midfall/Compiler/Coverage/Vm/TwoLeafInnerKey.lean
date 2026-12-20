import Midfall.Compiler.Coverage.Seeded.Setup
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerSystem
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerFixedA
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerFixedB
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerFixedC
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerSigmaA
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerSigmaB

/-! The F2 leaf verifier key uses the actual public-test commitments and transcript representative. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

def fixed : List G₁z := pointsFixedA ++ pointsFixedB ++ pointsFixedC
def sigma : List G₁z := pointsSigmaA ++ pointsSigmaB

def key : Key :=
  { domain, fixedCommitments := fixed.toArray
    permutation := ⟨sigma.toArray⟩
    cs := system
    csDegree := 5
    transcriptRepr := transcript }

theorem key_points :
    (key.fixedCommitments.toList ++ key.permutation.commitments.toList).map compressed =
      keyBytes := by
  simp only [key, List.toList_toArray, fixed, sigma, List.map_append, pointsFixedA_bytes,
    pointsFixedB_bytes, pointsFixedC_bytes, pointsSigmaA_bytes, pointsSigmaB_bytes]
  rfl

theorem shape :
    key.fixedCommitments.size = 27 ∧ key.permutation.commitments.size = 18 ∧
    key.cs.numAdviceColumns = 15 ∧ key.cs.numInstanceColumns = 2 ∧
    key.domain.n = 524288 ∧ key.domain.k = 19 := by decide +kernel

#assert_axioms key_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
