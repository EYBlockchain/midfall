import Midfall.Compiler.Backend.Example
import Midfall.Compiler.Backend.Vectors

/-!
Replay the exact native verifier on the positive and modified sample.
The cache is justified for every possible input to Keccak, and changes
only reduction cost in the kernel.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance replayModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance replayModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example

def decode (bs : Bytes) : Option G₁z :=
  if bs.data.toList = (g1CodecC.toCompressed 1).data.toList then some 1
  else if bs.data.toList = (g1CodecC.toCompressed g1zGen).data.toList then some g1zGen
  else g1CodecC.ofCompressed? bs

theorem decoder_eq : decode = g1CodecC.ofCompressed? := by
  funext bs
  unfold decode
  split
  · rename_i h
    have hb : bs = g1CodecC.toCompressed 1 := ByteArray.ext (Array.toList_inj.mp h)
    exact hb.symm ▸ (compressed 1).symm
  split
  · rename_i h
    have hb : bs = g1CodecC.toCompressed g1zGen := ByteArray.ext (Array.toList_inj.mp h)
    exact hb.symm ▸ (compressed g1zGen).symm
  · rfl

def env : VerifierEnv r G₁z G2fold G₁z := { input.E with g1 := { g1CodecC with ofCompressed? := decode } }

theorem env_eq : env = input.E := by
  unfold env
  rw [decoder_eq]
  rfl

abbrev Result := Except Fault (DualMSM (Fr r) G₁z G2fold G₁z × Transcript)

def prepared (p : Bytes) : Result :=
  (prepare (Gₜ := G₁z) env Features.solidity vk [[1]] [[[0]]]).run
    (Transcript.initWithHash Digest.frozen p)

theorem evaluation (p : Bytes) : verifyShape params (prepared p) = native p := by
  unfold prepared native
  rw [Digest.frozen_eq,env_eq]
  exact (verifyNative_eq_verifyShape input.E Features.solidity params vk #[0] p).symm

#assert_axioms evaluation [propext, Classical.choice, Quot.sound] native []
/-- The openings have the expected positions. All non-opening bases
carry a zero coefficient or are infinity. The final challenge differs
from the sample SRS scalar. -/
def shape (π : G₁z) : Result → Bool
  | .error _ => false
  | .ok (d,t) =>
    match d.right.scalars.toList with
    | [_,_,_,v,_,_,z,w] =>
      decide (t.buffer.size = t.pos ∧ d.left.scalars.toList = [1] ∧ d.left.bases.toList = [π] ∧
        d.right.bases.toList = [1,1,1,g1zGen,1,1,π,g1zGen⁻¹] ∧ v = 0 ∧ z ≠ 1 ∧ w = 0)
    | _ => false

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

private def value (xs : List (Fr r × G)) : G :=
  (xs.filterMap fun (s,b) => if s = 0 then none else some (s,b)).foldl
    (fun acc (s,b) => acc * gsmul s b) 1

private theorem skip_point (s : Fr r) (xs : List (Fr r × G)) :
    value ((s,1) :: xs) = value xs := by
  by_cases h : s = 0 <;> simp [value,h,gsmul_one_pt]

private theorem skip_scalar (Q : G) (xs : List (Fr r × G)) :
    value ((0,Q) :: xs) = value xs := by
  simp [value]

private theorem right_eval (m : MSMKZG (Fr r) G) {a b c d e z : Fr r} {Q π : G}
    (hs : m.scalars.toList = [a,b,c,0,d,e,z,0])
    (hb : m.bases.toList = [1,1,1,Q,1,1,π,Q⁻¹]) :
    m.eval = gsmul z π := by
  rw [Lowering.MSMKZG.eval_eq_msmSpecific]
  change value (m.scalars.toList.zip m.bases.toList) = _
  rw [hs,hb]
  simp only [List.zip_cons_cons, List.zip_nil_left, skip_point, skip_scalar]
  by_cases h : z = 0 <;> simp [value,h,gsmul_zero]

private theorem left_eval (m : MSMKZG (Fr r) G) {π : G}
    (hs : m.scalars.toList = [1]) (hb : m.bases.toList = [π]) :
    m.eval = π := by
  rw [Lowering.MSMKZG.eval_eq_msmSpecific]
  simp [msmSpecific,hs,hb,gsmul_one]

end

private theorem gen_pair (P : G₁z) :
    pairingC.e (Additive.ofMul P) (Additive.ofMul (g2foldExp 1)) = Additive.ofMul P := by
  change ((1 : ℕ) : ZMod blsR) • Additive.ofMul P = _
  rw [Nat.cast_one, one_smul]

private theorem check_iff (d : DualMSM (Fr r) G₁z G2fold G₁z) :
    d.check params = true ↔ d.left.eval = d.right.eval := by
  unfold DualMSM.check
  rw [LoweringV2.Blocks.FinalPairing.fp_decideBool_true]
  change Additive.toMul
    (pairingC.e (Additive.ofMul d.left.eval) (Additive.ofMul (g2foldExp 1)) +
     pairingC.e (Additive.ofMul d.right.eval) (Additive.ofMul (g2foldExp 1)⁻¹)) = 1 ↔ _
  rw [ofMul_inv, LinearMap.map_neg, toMul_eq_one, gen_pair, gen_pair, ← sub_eq_add_neg,
    sub_eq_zero]
  exact Additive.ofMul.injective.eq_iff

private theorem scale_iff (π : G₁z) (z : Fr r) (h : z ≠ 1) :
    π = gsmul z π ↔ π = 1 := by
  change π = gsmul (p := blsR) z π ↔ π = 1
  let t : Fr blsR := z
  have hn : t - 1 ≠ 0 := sub_ne_zero.mpr h
  constructor
  · intro e
    have sz : (t - 1) • Additive.ofMul π = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact congrArg Additive.ofMul e.symm
    exact ofMul_eq_zero.mp ((smul_eq_zero.mp sz).resolve_left hn)
  · rintro rfl
    exact (gsmul_one_pt _).symm

theorem classify (π : G₁z) (r₀ : Result) (h : shape π r₀ = true) :
    verifyShape params r₀ = .ok () ↔ π = 1 := by
  cases r₀ with
  | error _ => cases h
  | ok pair =>
    obtain ⟨d,t⟩ := pair
    simp only [shape] at h
    split at h
    · rename_i a b c v d₁ e z w hs
      obtain ⟨ht,ls,lb,rb,rfl,hz,rfl⟩ := of_decide_eq_true h
      have hl := left_eval d.left ls lb
      have hr := right_eval d.right hs rb
      have hc : d.check params = true ↔ π = 1 := by
        rw [check_iff,hl,hr]
        exact scale_iff _ _ hz
      have done : t.assertEmpty = .ok () := by simp [Transcript.assertEmpty,ht]
      constructor
      · intro h
        obtain ⟨d',t',eq,_,ok⟩ := verifyShape_ok h
        cases eq
        exact hc.mp ok
      · intro hp
        exact verifyShape_ok_of rfl done (hc.mpr hp)
    · cases h

#assert_axioms classify [propext, Classical.choice, Quot.sound] native []

theorem verdict (π : G₁z) (h : shape π (prepared (proof π)) = true) :
    Native input (proof π) #[0] ↔ π = 1 := by
  change native (proof π) = .ok () ↔ _
  rw [← evaluation]
  exact classify _ _ h

/-- The original verifier accepts the complete 400-byte sample. -/
theorem accepted : Native input (proof 1) #[0] :=
  (verdict _ (by decide +kernel)).mpr rfl

/-- Replacing the final opening by the generator gives another
well-formed proof stream. It reaches the pairing equation and fails. -/
theorem changed_opening : ¬ Native input (proof g1zGen) #[0] :=
  mt (verdict _ (by decide +kernel)).mp g1zGen_ne_one

#assert_axioms verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_opening [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
