import Midfall.Compiler.Coverage.Assembly

/-! The concrete deployment codecs emit exactly the constructor's six known-answer test inputs. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

namespace SmokeInputs

theorem g1Zero : g1zToEip 1 = Constructor.zeros 4 := by
  rw [g1zToEip_zero]
  decide +kernel

theorem g1Generator : g1zToEip g1zGen = bytesOfWords katG1GenWords := by
  rw [g1zToEip_gen]
  decide +kernel

theorem g1Inverse : g1zToEip g1zGen⁻¹ = bytesOfWords katG1NegWords := by
  have hn : -emb genFrame = emb negGenFrame := neg_eq_of_add_eq_zero_right emb_add_witness.1
  have hc : CanonicalFrame negGenFrame := ⟨by decide +kernel,by decide +kernel⟩
  change g1PointBytes (ptPair (-emb genFrame)) = _
  rw [hn,ptPair_emb _ hc]
  decide +kernel

theorem g1Double : g1zToEip (g1zGen * g1zGen) = bytesOfWords katG1DoubleWords := by
  rw [g1zToEip,g1zPair,g1zPoint_mul,g1zPoint_gen,emb_add,
    ptPair_emb _ (addFrame_canonic _ _ genFrame_canonical genFrame_canonical)]
  decide +kernel

theorem g2Zero : g2foldToEip 1 = Constructor.zeros 8 := by
  decide +kernel

theorem g2Generator : g2foldToEip (g2foldExp 1) = bytesOfWords katG2GenWords := by
  decide +kernel

end SmokeInputs

theorem Assembly.constructorAligned (h : Assembly q t gi b cs cfg B) :
    Constructor.Aligned (P := pairingC) gi := by
  have hd := h.denotes
  have hp : gi.E = Release.Pinned.env ∧ gi.encG2 = g2foldToEip := by
    unfold DeciderRequest.Input.Denotes at hd
    split at hd
    · subst gi; exact ⟨rfl,rfl⟩
    · obtain ⟨_,_,rfl⟩ := hd; exact ⟨rfl,rfl⟩
  delta Constructor.Aligned
  rw [hp.1,hp.2]
  exact ⟨SmokeInputs.g1Zero,SmokeInputs.g1Generator,SmokeInputs.g1Inverse,
    SmokeInputs.g1Double,SmokeInputs.g2Zero,SmokeInputs.g2Generator⟩

#assert_axioms SmokeInputs.g1Zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms SmokeInputs.g1Generator [propext, Classical.choice, Quot.sound] native []
#assert_axioms SmokeInputs.g1Inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms SmokeInputs.g1Double [propext, Classical.choice, Quot.sound] native []
#assert_axioms SmokeInputs.g2Zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms SmokeInputs.g2Generator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.constructorAligned [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
