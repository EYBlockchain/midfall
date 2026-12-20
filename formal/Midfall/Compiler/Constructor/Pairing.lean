import Midfall.Compiler.Constructor.Groups
import Midfall.LoweringV3.Rows

/-!
PAIRING_CHECK must report one on cancellation and on identities,
and zero on the doubled generator. The latter follows from
nondegeneracy over the scalar field of odd characteristic.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {product : PairingProduct}


open Additive
open Midfall.LoweringV2.Blocks.EcPairing (pairingFrame_two find_pairing)

def two (gi : GenInput r G₁ G₂ Gₜ) (x y : G₁) (z : G₂) : Bytes :=
  pairingFrame [(gi.E.g1.toEip x,gi.encG2 z),(gi.E.g1.toEip y,gi.encG2 z)]

variable {x y : G₁} {z : G₂}

theorem two_iff (hc : Honest gi product) (x y : G₁) (z : G₂) :
    product (two gi x y z) = true ↔
      P.e (ofMul x) (ofMul z) + P.e (ofMul y) (ofMul z) = 0 :=
  hc.pairing2 x y z z

theorem two_valid (hc : Honest gi product)
    (hx : (gi.E.g1.toEip x).size = 128) (hy : (gi.E.g1.toEip y).size = 128)
    (hz : (gi.encG2 z).size = 256) :
    pairingValidInput (two gi x y z) = true :=
  LoweringV3.pairingValidInput_pairingFrame_two hx hz hy hz
    (hc.g1Valid x) (hc.g2Valid z) (hc.g1Valid y) (hc.g2Valid z)

theorem two_words {a b c : List Nat}
    (hx : gi.E.g1.toEip x = bytesOfWords a) (hy : gi.E.g1.toEip y = bytesOfWords b)
    (hz : gi.encG2 z = bytesOfWords c) :
    bytesOfWords ((a ++ c) ++ (b ++ c)) = two gi x y z := by
  rw [two,pairingFrame_two,hx,hy,hz]
  simp only [words_append,bytesAppend_eq_append,ByteArray.append_assoc]

theorem doubled_ne_zero :
    P.e (ofMul P.g₁) (ofMul P.g₂) + P.e (ofMul P.g₁) (ofMul P.g₂) ≠ 0 := by
  rw [← two_smul (ZMod r)]
  exact smul_ne_zero two_ne_zero P.hNonDeg

namespace Probe

variable {a : Probe} {l : Layout} {bit : Bool} {k : Test}

theorem pairing_answered (ht : a.test = some k) (had : a.target = 15)
    (hin : bytesOfWords (a.inputs l) = two gi x y z)
    (hv : pairingValidInput (two gi x y z) = true)
    (hb : product (two gi x y z) = bit)
    (hout : a.outputs = [if bit then 1 else 0]) : a.Answered l product := by
  refine Accepted.answered (rel := Yul.pairingRelation product) ?_ ht
    (find_pairing product) (by rw [had]; rfl)
  change pairingValidInput _ = true ∧ Yul.pairingOutput product _ = some _
  rw [hin,Yul.pairingOutput,ite_eq_left hv,hb,hout,words_single]
  exact ⟨hv,rfl⟩

variable (l : Layout) (ha : Aligned gi) (hc : Honest gi product)
include ha hc

theorem cancel_answered : cancel.Answered l product := by
  obtain ⟨_,hx,hy,_,_,hz⟩ := ha
  have hv := two_valid hc (x := P.g₁) (y := P.g₁⁻¹) (z := P.g₂)
    (by rw [hx,words_size];rfl) (by rw [hy,words_size];rfl) (by rw [hz,words_size];rfl)
  have hb := (two_iff hc P.g₁ P.g₁⁻¹ P.g₂).mpr (by
    rw [ofMul_inv,LinearMap.map_neg,LinearMap.neg_apply,add_neg_cancel])
  exact pairing_answered rfl rfl (two_words hx hy hz) hv hb rfl

theorem twice_answered : twice.Answered l product := by
  obtain ⟨_,hx,_,_,_,hz⟩ := ha
  have hv := two_valid hc (x := P.g₁) (y := P.g₁) (z := P.g₂)
    (by rw [hx,words_size];rfl) (by rw [hx,words_size];rfl) (by rw [hz,words_size];rfl)
  have hb := Bool.eq_false_iff.mpr
    (mt (two_iff hc P.g₁ P.g₁ P.g₂).mp (doubled_ne_zero (P := P)))
  exact pairing_answered rfl rfl (two_words hx hx hz) hv hb rfl

theorem identity_answered : identity.Answered l product := by
  obtain ⟨hx,_,_,_,hz,_⟩ := ha
  have hv := two_valid hc (x := 1) (y := 1) (z := 1)
    (by rw [hx,zeros_size]) (by rw [hx,zeros_size]) (by rw [hz,zeros_size])
  have hb := (two_iff hc 1 1 1).mpr (by
    rw [ofMul_one,LinearMap.map_zero,LinearMap.zero_apply,add_zero])
  have hi : bytesOfWords (identity.inputs l) = two gi 1 1 1 :=
    two_words (a := List.replicate 4 0) (b := List.replicate 4 0)
      (c := List.replicate 8 0) hx hx hz
  exact pairing_answered rfl rfl hi hv hb rfl

#assert_axioms cancel_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms twice_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms identity_answered [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
