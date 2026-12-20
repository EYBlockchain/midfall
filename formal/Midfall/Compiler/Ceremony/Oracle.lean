import Midfall.Compiler.Ceremony.Hybrid

/-! The executable oracle boundary. Every returned frame is a valid
EIP-2537 two-pair input. The attestation requires the canonical success
word, with no dependence on compiler output or on a test scalar. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

variable {x : Pinned.Request} {bs f : Bytes} {q : Input} {s : G2fold}
  {product : PairingProduct}

theorem Input.frame_valid (v : Input) : pairingValidInput v.frame = true := by
  have p := readG2_iff.mp v.point.checked
  let τ := srsTauCommitment v.basis v.key.domain.getOmega
  exact LoweringV3.pairingValidInput_pairingFrame_two
    (Backend.codec.eipWidth τ) (g2foldToEip_size (g2foldExp 1))
    (Backend.codec.eipWidth g1zGen⁻¹) p.1
    (Backend.holds.g1Valid τ) (Backend.holds.g2Valid (g2foldExp 1))
    (Backend.holds.g1Valid g1zGen⁻¹) ⟨_,p.2.1,p.2.2.2⟩

theorem frame_valid (h : frameOf bs = some f) : pairingValidInput f = true := by
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.frame_valid

/-- Exactly 32 bytes, big-endian 1. -/
def success : Bytes := wordToBytesBE 1

private theorem response_true : pairingOutputWord true = success := by
  rw [pairingOutputWord,bytesNatBE_eq_natToBytesBE]
  rfl

private theorem response_false : pairingOutputWord false ≠ success := by
  have h : pairingOutputWord false = Midfall.wordToBytesBE 0 := by
    rw [pairingOutputWord,bytesNatBE_eq_natToBytesBE]
    rfl
  intro he
  have bad := congrArg bytesToWordBE (h.symm.trans he)
  rw [success,bytesToWordBE_wordToBytesBE,bytesToWordBE_wordToBytesBE] at bad
  exact (by decide : (0 : Word256) ≠ 1) bad

theorem response_iff (h : frameOf bs = some f) :
    pairingOutput product f = some success ↔ product f = true := by
  rw [pairingOutput,ite_eq_left (frame_valid h)]
  cases product f
  · simp [response_false]
  · simp [response_true]

theorem attested_response :
    Attested bs ↔ ∃ f, frameOf bs = some f ∧ pairingOutput Backend.product f = some success := by
  constructor
  · rintro ⟨f,hf,hp⟩
    exact ⟨f,hf,(response_iff hf).mpr hp⟩
  · rintro ⟨f,hf,hp⟩
    exact ⟨f,hf,(response_iff hf).mp hp⟩

/-- A pairing implementation satisfying just the two-pair contract agrees
on represented public inputs, irrespective of its behavior elsewhere. -/
theorem Input.oracle_iff (hs : q.Represents s)
    (law : Pairing2 (P := pairingC) g1CodecC g2CodecFold product) :
    product q.frame = true ↔ q.Attested := by
  unfold Input.Attested Input.frame
  dsimp only
  rw [show q.point.bytes = g2foldToEip s from hs]
  exact (law _ _ _ _).trans (Backend.holds.pairing2 _ _ _ _).symm

theorem oracle_iff (law : Pairing2 (P := pairingC) g1CodecC g2CodecFold product) :
    Attested bs ↔ (∃ x, Denotes bs x) ∧
      ∃ f, frameOf bs = some f ∧ pairingOutput product f = some success := by
  constructor
  · intro h
    obtain ⟨x,hx,_⟩ := unique h
    refine ⟨⟨x,hx⟩,?_⟩
    obtain ⟨q,s,hd,hs,_⟩ := hx
    have hf : frameOf bs = some q.frame := by rw [frameOf,hd]; rfl
    exact ⟨_,hf,(response_iff hf).mpr ((Input.oracle_iff hs law).mpr ((attested_iff hd).mp h))⟩
  · rintro ⟨⟨x,q,s,hd,hs,_⟩,f,hf,hp⟩
    have he := (response_iff hf).mp hp
    rw [frameOf,hd,Option.map_some] at hf
    rw [← Option.some.inj hf] at he
    exact (attested_iff hd).mpr ((Input.oracle_iff hs law).mp he)

#assert_axioms Input.frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms response_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms attested_response [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.oracle_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms oracle_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

