import Midfall.Compiler.Final.Profile
import Midfall.Compiler.Opening.Live
import Midfall.LoweringV3.FpWire
import Midfall.LoweringV3.FpG2Width
import Midfall.LoweringV3.Rows

/-!
The pairing input is read at the PCS exit and uses the two VK G2
windows preserved by that run. The native sign convention uses inverse
G2 points. The emitted helper reverses the G1 order, so reversing and
negating the two terms gives exactly the native dual-MSM decision.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Final

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM

open Midfall.Yul (pairingFrame pairingValidInput)
open Midfall.LoweringV3 (bytesAt_vkHeader bytesAt_size pairingValidInput_pairingFrame_two
  g2Of?_size vkHeaderBytes_size)
open Midfall.LoweringV2.Blocks.FinalPairing (fp_decideBool_true)
open Additive

def input (l : Layout) (s : EvmState) : Bytes :=
  pairingFrame [(bytesAt s l.rhs 128, bytesAt s l.base 256),
    (bytesAt s l.lhs 128, bytesAt s l.neg 256)]

def Key (pv : PlanView) (s : EvmState) : Prop :=
  bytesAt s (ptrAddr pv.memory.vkMptr) pv.vk.len = pv.vk.bytes

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {product : Yul.PairingProduct}
variable {R : Render r G₁ G₂ Gₜ} {s t : EvmState} {d : DualMSM FrR G₁ G₂ Gₜ}

theorem key_window (key : Key R.pv s)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product)
    {i : Nat} {Q : G₂} (pin : vkG2Words R.pv i = R.encG2 Q) :
    bytesAt s (pn R.plan.memory.vkMptr + 32*i) 256 = R.encG2 Q := by
  obtain ⟨_,pt,_⟩ := holds.g2Valid Q
  have len : 256 ≤ (R.encG2 Q).size := g2Of?_size pt
  rw [← pin, vkG2Words, vkHeaderBytes_size] at len
  have hi : i + 8 ≤ R.pv.vk.constants.length := by omega
  have hf : 32 * (i + 8) ≤ R.pv.vk.len := by
    unfold Halo2VerifyingKey.len
    omega
  exact (bytesAt_vkHeader s R.pv i 8 key hf hi).trans pin

theorem input_correct (payload : LoweringV3.PayloadAgrees R)
    (env : EnvAgrees R.E R.vk R.pv R.params R.sG2gen)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product)
    (paired : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s t) (key : Key R.pv s) :
    pairingValidInput (input (layout R.plan) t) = true ∧
    product (input (layout R.plan) t) = d.check R.params := by
  have hb : bytesAt t (layout R.plan).base 256 = R.encG2 R.params.nG2Prepared⁻¹ := by
    rw [env.nG2, inv_inv]
    exact paired.g2.trans (key_window key holds payload.g2Base)
  have hn : bytesAt t (layout R.plan).neg 256 = R.encG2 R.params.sG2Prepared⁻¹ := by
    rw [env.sG2]
    exact paired.negSG2.trans (key_window key holds payload.negSG2)
  have hr : bytesAt t (layout R.plan).rhs 128 = R.E.g1.toEip d.right.eval := paired.rhs
  have hl : bytesAt t (layout R.plan).lhs 128 = R.E.g1.toEip d.left.eval := paired.lhs
  unfold input
  constructor
  · apply pairingValidInput_pairingFrame_two
      (bytesAt_size ..) (bytesAt_size ..) (bytesAt_size ..) (bytesAt_size ..)
    · rw [hr]; exact holds.g1Valid _
    · rw [hb]; exact holds.g2Valid _
    · rw [hl]; exact holds.g1Valid _
    · rw [hn]; exact holds.g2Valid _
  · rw [hr,hb,hl,hn]
    apply Bool.eq_iff_iff.mpr
    rw [holds.pairing2 d.right.eval d.left.eval R.params.nG2Prepared⁻¹ R.params.sG2Prepared⁻¹]
    unfold DualMSM.check
    rw [ofMul_inv, ofMul_inv, LinearMap.map_neg, LinearMap.map_neg, fp_decideBool_true,
      toMul_eq_one, ← neg_add_rev, neg_eq_zero]

#assert_axioms key_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms input_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Final
