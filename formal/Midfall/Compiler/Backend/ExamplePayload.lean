import Midfall.Compiler.Backend.ExampleKey

/-!
Concrete checks of both verifier keys. A list view makes equality of
long byte arrays tractable in kernel evaluation. No digest comparison
or unchecked serialization of point coordinates is used.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance keyCheckModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance keyCheckModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


private def listOf (b : Bytes) := b.data.toList

def compact (gi : Input) (o : CertOut) : Bool :=
  let R := renderOf gi o
  headerCheck R &&
  decide (11 ≤ R.pv.vk.constants.length) &&
  decide (listOf (Lowering.vkG1Words R.pv Lowering.vkG1BaseSlot) = listOf (R.E.g1.toEip g1zGen)) &&
  decide (listOf (Lowering.vkG2Words R.pv Lowering.vkG2BaseSlot) = listOf (R.encG2 (g2foldExp 1))) &&
  decide (listOf (Lowering.vkG2Words R.pv Lowering.vkNegSG2BaseSlot) =
    listOf (R.encG2 R.sG2gen⁻¹)) &&
  decide ((R.pv.vk.fixedComms.map LoweringV3.g1WordsBytes).map listOf =
    (R.vk.fixedCommitments.toList.map R.E.g1.toEip).map listOf) &&
  decide ((R.pv.vk.permutationComms.map LoweringV3.g1WordsBytes).map listOf =
    (R.vk.permutation.commitments.toList.map R.E.g1.toEip).map listOf)

def bothKeys (gi : Input) : Bool :=
  match Midfall.Generator.Certified.generate gi, Direct.generate gi with
  | .ok q,.ok d => compact gi q && compact gi d.result
  | _,_ => false

set_option maxRecDepth 8192 in
theorem keyChecks : bothKeys input = true := by
  rw [← input_eq]
  decide +kernel

#assert_axioms keyChecks [propext, Classical.choice, Quot.sound] native []


private theorem listOf_inj : Function.Injective listOf := by
  intro a b h
  exact ByteArray.ext (Array.toList_inj.mp h)

theorem compact_iff (gi : Input) (o : CertOut) :
    compact gi o = true ↔ payloadCheck (renderOf gi o) = true := by
  have hi := List.map_injective_iff.mpr listOf_inj
  simp only [compact, payloadCheck, Bool.and_eq_true, decide_eq_true_eq,
    hi.eq_iff, listOf_inj.eq_iff]
  rfl

theorem checked_keys {q : CertOut} {d : Direct.Product}
    (hq : Generates input q) (hd : Direct.generate input = .ok d) :
    payloadCheck (renderOf input q) = true ∧ payloadCheck (renderOf input d.result) = true := by
  have h := keyChecks
  unfold Generates at hq
  simp only [bothKeys, hq, hd, Bool.and_eq_true, compact_iff] at h
  exact h

#assert_axioms compact_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_keys [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
