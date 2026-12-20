import Midfall.Compiler.Coverage.SyntaxTwoLeafChallenge

/-! The two separate Rust queries use the same paired group operation as the generated Solidity call. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend (product)
open Backend.F1 (Guard)
open Additive
variable {b : Bool} {t : Decider.Target} {d : Guard}

theorem query_valid (x y : G₁z) : pairingValidInput (query x y) = true :=
  LoweringV3.pairingValidInput_pairingFrame_two
    (Backend.codec.eipWidth y) (g2foldToEip_size (g2foldExp 1))
    (Backend.codec.eipWidth x) (g2foldToEip_size scaled⁻¹)
    (Backend.holds.g1Valid y) (Backend.holds.g2Valid (g2foldExp 1))
    (Backend.holds.g1Valid x) (Backend.holds.g2Valid scaled⁻¹)

theorem query_iff (x y : G₁z) : product (query x y) = true ↔ gsmul testScalar x = y := by
  refine (Backend.holds.pairing2 y x (g2foldExp 1) scaled⁻¹).trans ?_
  change pairingC.e (ofMul y) (ofMul (g2foldExp 1)) +
    pairingC.e (ofMul x) (ofMul (Multiplicative.ofAdd testScalar)⁻¹) = 0 ↔ _
  rw [ofMul_inv,LinearMap.map_neg,base_pair,scaled_pair,← sub_eq_add_neg,sub_eq_zero,
    ofMul.injective.eq_iff]
  exact eq_comm

structure Answer (q : Bytes) (b : Bool) : Prop where
  valid : pairingValidInput q = true
  check : product q = b
  output : pairingOutput product q = some (pairingOutputWord b)

theorem answer {q : Bytes} {b : Bool} (hv : pairingValidInput q = true) (hc : product q = b) :
    Answer q b := ⟨hv,hc,by rw [pairingOutput,ite_eq_left hv,hc]⟩

theorem Outer.answer (h : Outer t b d) : Answer (reference b).outer true := by
  rw [← h.query]
  exact TwoLeaf.answer (query_valid _ _) ((query_iff _ _).mpr ((check_iff t d).mp h.check))

theorem carried_answer (b : Bool) : Answer (reference b).carried b := by
  rw [← carried_query]
  exact answer (query_valid _ _) (Bool.eq_iff_iff.mpr ((query_iff ..).trans (carried_equality b)))

#assert_axioms query_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms query_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms answer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.answer [propext, Classical.choice, Quot.sound] native []
#assert_axioms carried_answer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
