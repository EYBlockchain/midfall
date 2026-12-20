import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodTrace
import Midfall.Compiler.Coverage.SyntaxTwoLeafBadTrace
import Midfall.Compiler.Coverage.SyntaxTwoLeafVerdict
import Midfall.Compiler.Coverage.Vm.TwoLeafMix

/-! Exact disclosed intermediate values for both public-test calls, including the derived nonzero scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)
variable {b : Bool} {t : Decider.Target} {d : Guard}

def reference (b : Bool) : Reference := if b then Good.reference else Bad.reference

theorem reference_eq (b : Bool) : reference b = capture b := by
  cases b
  · exact Bad.recorded.exact
  · exact Good.recorded.exact

theorem digest (b : Bool) :
    keccak256 (reference b).preimage = (reference b).hash := by
  cases b
  · exact Bad.digest
  · exact Good.digest

theorem sampled (b : Bool) :
    (let a := frOfDigest (p := r) (reference b).hash
     if a = 0 then 1 else a) = (alphaWord b : Fr r) ∧
    (alphaWord b : Fr r).val = (reference b).alpha ∧ (alphaWord b : Fr r) ≠ 0 := by
  cases b <;> decide +kernel

theorem Outer.preimage (h : Outer t b d) :
    wordToBytesBE accPairingBatchDomainTag ++ wordToBytesBE (frWord key.transcriptRepr) ++
      g1CodecC.toEip d.right.eval ++ g1CodecC.toEip d.left.eval ++
      g1CodecC.toEip (rightPoint b) ++ g1CodecC.toEip (leftPoint b) = (reference b).preimage := by
  change message (g1zPair d.left.eval) (g1zPair d.right.eval) (g1zPair (leftPoint b))
    (g1zPair (rightPoint b)) = _
  rw [h.left,h.right,(carried_coords b).1,(carried_coords b).2,reference_eq]
  rfl

theorem Outer.alpha (h : Outer t b d) :
    alphaOf (p := r) keccak256 (frWord key.transcriptRepr) g1CodecC
      d.left.eval d.right.eval (leftPoint b) (rightPoint b) = (alphaWord b : Fr r) := by
  unfold alphaOf
  rw [h.preimage]
  dsimp only
  rw [digest]
  exact (sampled b).1

theorem Outer.query (h : Outer t b d) :
    query d.left.eval d.right.eval = (reference b).outer := by
  rw [query_eq,h.left,h.right,reference_eq]
  rfl

theorem carried_query (b : Bool) :
    query (leftPoint b) (rightPoint b) = (reference b).carried := by
  rw [query_eq,(carried_coords b).1,(carried_coords b).2,reference_eq]
  rfl

theorem Outer.batched (h : Outer t b d) :
    TwoLeaf.query (d.left.eval * gsmul (alphaWord b : Fr r) (leftPoint b))
      (d.right.eval * gsmul (alphaWord b : Fr r) (rightPoint b)) = (reference b).batched := by
  rw [query_eq,batchedLeft_pair b h.left,batchedRight_pair b h.right,reference_eq]
  rfl

#assert_axioms reference_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms sampled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.alpha [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms carried_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.batched [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
