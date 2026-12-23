import Midfall.Proofs.Witness.Law
import Midfall.Proofs.Witness.Group
import Midfall.Spec.Precompiles

/-!
# Midfall.Proofs.Witness.Main: the six assumptions can hold together

## Purpose
The algebra theorem of the project has hypotheses about abstract objects: a verifier environment
with Rust's constants, a codec with laws, a decoded key, an honest precompile function, a pairing
product (`RustConstants`, `Decodes`, `G1CodecLaws`, `HonestPrecompiles`, `Eip2537.Holds`, and
`dummyQueries = false`). If they contradicted each other, the theorem would say nothing. This file
gives, for every input whose points are real curve points, objects that satisfy them all.

## Main definitions
* `IsG1`, `RealPoints`: what is asked of an input.
* `curveCodec ξ`: the codec of the first group, from the coordinates `ξ` of its elements.
* `curveG2Enc ξ`, `curveProduct ξ₁ ξ₂`: the encoder of the second group; the pairing product.
* `honestFn product`: the precompile function that answers as the byte model does.

## Main statements
* `curveCodec_laws`: the codec has the eight laws.
* `curve_holds`: the codecs and the product satisfy `Eip2537.Holds`.
* `honestFn_honest`: the function is an honest precompile function.
* `faithful_of_coords`: the six assumptions, for any groups in which the byte model computes.
* `exists_faithful`: **the six assumptions can hold together.**

## Proof strategy
`Group.lean` gives two groups of order `r` in which the byte model computes (`Coords₁`,
`Coords₂`) and an admissible pairing on them. Each clause of `Eip2537.Holds` about the first group
is then one clause of `Coords₁`, read through the frames of the project (`bytesSlice_mid`,
`g1MsmPairs_frame`); the pairing clause is the project's `pairingProductOf_pairing2`. The key is
decoded commitment by commitment. The precompile function is defined by its four answers.

## Assumptions
None of its own; the theorems of `Law.lean` are used as facts. The witness is an example,
and three of its parts are **not** the real ones: the pairing is defined from discrete logarithms
and is not the optimal ate pairing (`logPairing`); the 48-byte form of a point is not Rust's
compressed form (`curveCodec`); and the decoders are chosen, not computed. The points, their
128-byte and 256-byte forms, the addition and the multiplication are the real ones.

## References
SPEC §2.4, §2.6; `Midfall/Spec/Assumptions/Eip2537.lean`, `Codec.lean`; `Midfall/Spec/Input.lean`;
EIP-2537.
-/

set_option autoImplicit false
namespace Midfall.Witness
open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Precompiles)
open Midfall.Proofs.Algebra.Stages (bytesSlice_mid coordsOf g1MsmPairs_frame g1Of_pointBytes)
open Midfall.Lowering (natToBytesBE_size)

/-- The bytes are a point that the precompiles accept. -/
def IsG1 (b : Bytes) : Prop := b.size = 128 ∧ ∃ P, g1Of? b = some P ∧ g1PointMsmValid P = true

/-- **What is asked of an input**: its commitments are points of the first group; its `g2` is a
    point of the second group, not infinity; its `sG2` is a multiple of `g2`. -/
structure RealPoints (I : GenInput) : Prop where
  /-- The fixed commitments are points. -/
  fixed : ∀ b ∈ I.vk.fixedCommitments, IsG1 b
  /-- So are the permutation commitments. -/
  perm : ∀ b ∈ I.vk.permutation.commitments, IsG1 b
  /-- `g2` is a point other than infinity; `sG2` is one of its multiples, as in every setup. -/
  g2 : I.srs.g2.size = 256 ∧ ∃ P, g2Of? I.srs.g2 = some P ∧ g2PointValid P = true ∧
    P ≠ ((0, 0), (0, 0)) ∧ ∃ s : Nat, I.srs.sG2 = g2PointBytes (affineSmul fp2Ops s P)

/-! ### The precompile function -/

/-- **The honest precompile function**: at the address of one of the four precompiles of the model
    it answers as the model does; at any other address the call fails. -/
def honestFn (product : PairingProduct) : Precompiles := fun a input =>
  ((honestRelations product).find? fun rel => rel.address == a).bind fun rel =>
    (rel.respond ⟨.staticcall, 0, a, 0, ⟨input.toArray⟩⟩).map fun o => o.returndata.data.toList

/-- **It is honest in the sense of the project.** The four addresses are different, so the search
    finds the right precompile; one computation for each. -/
theorem honestFn_honest (product : PairingProduct) :
    HonestPrecompiles (honestFn product) product := by
  -- the model's own function answers as the model on every input, so also on those of the contract
  intro rel hrel input _
  have h : (honestRelations product).find? (fun q => q.address == rel.address) = some rel := by
    simp only [honestRelations, List.mem_cons, List.not_mem_nil, or_false] at hrel
    rcases hrel with rfl | rfl | rfl | rfl <;> rfl
  rw [honestFn, h]
  rfl

/-! ### The codecs -/

section Codec
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-- The discrete logarithm of an element, as a number below `r`. -/
noncomputable def logNum (Q : G) : ℕ := (log G (Additive.ofMul Q)).val

/-- The logarithm written with 48 bytes determines the element: `r` is below `256 ^ 48`, and `log`
    is an isomorphism. -/
theorem logBytes_injective : Function.Injective fun Q : G => natToBytesBE (logNum Q) 48 := by
  intro Q R h
  have hlt : ∀ S : G, logNum S < 256 ^ 48 := fun S =>
    (ZMod.val_lt _).trans (by decide +kernel)
  have h' := congrArg bytesToNatBE h
  simp only [bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (hlt _)] at h'
  exact Additive.ofMul.injective ((log G).injective (ZMod.val_injective r h'))

/-- **The codec of the first group.** The 128-byte form is the real one: the padded coordinates of
    the point, as the byte model writes them.

    The 48-byte form is the discrete logarithm in base 256. **It is not the compressed form of the
    Rust code** (the `x` coordinate and three flags): the laws ask only that it has 48 bytes and
    determines the point. Both decoders are the partial inverses of the encoders: they accept the
    encodings and nothing else. They exist by the axiom of choice and are not programs. -/
noncomputable def curveCodec (ξ : G → AffinePt ℕ) : G1Codec G where
  toEip Q := g1PointBytes (ξ Q)
  ofEip? := Function.partialInv fun Q => g1PointBytes (ξ Q)
  toCompressed Q := natToBytesBE (logNum Q) 48
  ofCompressed? := Function.partialInv fun Q : G => natToBytesBE (logNum Q) 48

variable {ξ : G → AffinePt ℕ}

omit [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- The 128-byte form determines the element: it is read back as the coordinates. -/
theorem eip_injective (h : Coords₁ ξ) : Function.Injective fun Q => g1PointBytes (ξ Q) :=
  fun Q R hQR => h.inj (Proofs.Algebra.Stages.g1PointBytes_inj (h.canon Q) (h.canon R) hQR)

/-- **The codec has the eight laws of the project.** The four round trips hold because both encoders
    are injective; the shape of the frame is `g1PointBytes_eq_natToBytesBE_frame`; only the identity
    has the coordinates `(0, 0)`. -/
theorem curveCodec_laws (h : Coords₁ ξ) : G1CodecLaws (curveCodec ξ) where
  eipRoundtrip b Q := ((eip_injective h).isPartialInv Q b).1
  compressedRoundtrip b Q := (logBytes_injective.isPartialInv Q b).1
  ofEip_toEip := Function.partialInv_left (eip_injective h)
  ofCompressed_toCompressed := Function.partialInv_left logBytes_injective
  eipShape Q hQ := ⟨(ξ Q).1, (ξ Q).2, (h.canon Q).1, (h.canon Q).2,
    fun h0 => hQ (h.inj ((Prod.ext h0.1 h0.2 : ξ Q = (0, 0)).trans h.one.symm)),
    g1PointBytes_eq_natToBytesBE_frame _ _⟩
  toEip_one := by
    show g1PointBytes (ξ 1) = _
    rw [h.one, g1PointBytes_eq_natToBytesBE_frame, natToBytesBE_zero_128]
  compressedWidth Q := natToBytesBE_size _ _
  eipWidth Q := g1PointBytes_size (h.canon Q)

/-- The coordinates that the project reads from an encoding are those of the element. By
    `g1Of_pointBytes`. -/
theorem coordsOf_curveCodec (h : Coords₁ ξ) (Q : G) : coordsOf (curveCodec ξ) Q = ξ Q := by
  show (g1Of? (g1PointBytes (ξ Q))).getD (0, 0) = ξ Q
  rw [g1Of_pointBytes _ (h.canon Q)]
  rfl

/-- **Bytes that the precompiles accept are the encoding of an element.** They are read as an
    accepted pair of coordinates, and `Coords₁` says that there are no others. -/
theorem encodes_of_isG1 (h : Coords₁ ξ) {b : Bytes} (hb : IsG1 b) :
    ∃ Q, (curveCodec ξ).toEip Q = b := by
  obtain ⟨hs, P, hP, hv⟩ := hb
  obtain ⟨hc, rfl⟩ := g1PointBytes_of_read hs hP
  obtain ⟨Q, rfl⟩ := h.onto P hc hv
  exact ⟨Q, rfl⟩

end Codec

/-- The encoder of the second group: the 256 bytes of the coordinates, as the model writes them. -/
def curveG2Enc {G : Type} (ξ : G → AffinePt (ℕ × ℕ)) : G2Enc G := ⟨fun R => g2PointBytes (ξ R)⟩

/-- The 256-byte form determines the element: it is read back as the coordinates. -/
theorem eip2_injective {G : Type} [Group G] {ξ : G → AffinePt (ℕ × ℕ)} (h : Coords₂ ξ) :
    Function.Injective (curveG2Enc ξ).toEip := fun Q R hQR => h.inj (by
  have := congrArg g2Of? hQR
  simpa only [curveG2Enc, g2Of_pointBytes (h.canon _), Option.some.injEq] using this)

/-! ### The six assumptions -/

section Holds
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {ξ₁ : G₁ → AffinePt ℕ} {ξ₂ : G₂ → AffinePt (ℕ × ℕ)}

/-- **The pairing product**: read the four points of the frame, and test the pairing equation. It is
    the project's `pairingProductOf` at the two codecs. -/
noncomputable def curveProduct (ξ₁ : G₁ → AffinePt ℕ) (ξ₂ : G₂ → AffinePt (ℕ × ℕ)) :
    PairingProduct :=
  pairingProductOf (P := P) (curveCodec ξ₁) (Function.partialInv (curveG2Enc ξ₂).toEip)

/-- **The byte model and the groups agree as `Eip2537.Holds` asks.** The addition and the
    multiplication are the clauses `mul` and `pow` of `Coords₁`, after reading the frames; the
    decoding clause is `onto`; the pairing clause is `pairingProductOf_pairing2`. -/
theorem curve_holds (h₁ : Coords₁ ξ₁) (h₂ : Coords₂ ξ₂) :
    Eip2537.Holds (curveCodec ξ₁) (curveG2Enc ξ₂) (curveProduct (P := P) ξ₁ ξ₂) where
  g1Valid Q := ⟨ξ₁ Q, g1Of_pointBytes _ (h₁.canon Q), h₁.valid Q⟩
  g2Valid R := ⟨ξ₂ R, g2Of_pointBytes (h₂.canon R), h₂.valid R⟩
  pairing2 := pairingProductOf_pairing2 _ _ _
    { g1_ofEip := (curveCodec_laws h₁).ofEip_toEip
      g1_width := (curveCodec_laws h₁).eipWidth
      g2_ofEip := Function.partialInv_left (eip2_injective h₂)
      g2_width := fun R => g2PointBytes_size (h₂.canon R) }
  g1Add Q R := by
    have hs : ∀ S, (g1PointBytes (ξ₁ S)).size = g1Bytes := fun S => g1PointBytes_size (h₁.canon S)
    have hv : ∀ S, g1PointAddValid (ξ₁ S) = true := fun S =>
      (Bool.and_eq_true _ _ ▸ h₁.valid S : _ ∧ _).1
    show g1AddOutput (g1AddFrame (g1PointBytes (ξ₁ Q)) (g1PointBytes (ξ₁ R))) =
      some (g1PointBytes (ξ₁ (Q * R)))
    -- the two halves of the frame are the two points
    have s1 := bytesSlice_mid ByteArray.empty (g1PointBytes (ξ₁ Q)) (g1PointBytes (ξ₁ R)) 0 g1Bytes
      rfl (hs Q).symm
    have s2 := bytesSlice_mid (g1PointBytes (ξ₁ Q)) (g1PointBytes (ξ₁ R)) ByteArray.empty g1Bytes
      g1Bytes (hs Q).symm (hs R).symm
    rw [ByteArray.empty_append] at s1
    rw [ByteArray.append_empty] at s2
    have hi : g1AddValidInput (g1PointBytes (ξ₁ Q) ++ g1PointBytes (ξ₁ R)) = true := by
      rw [g1AddValidInput, s1, s2, g1Of_pointBytes _ (h₁.canon Q), g1Of_pointBytes _ (h₁.canon R),
        ByteArray.size_append, hs, hs]
      dsimp only
      rw [hv, hv]
      rfl
    rw [g1AddFrame, bytesAppend_eq_append, g1AddOutput, s1, s2, g1Of_pointBytes _ (h₁.canon Q),
      g1Of_pointBytes _ (h₁.canon R)]
    dsimp only
    rw [ite_eq_left hi, h₁.mul]
  g1Msm1 Q s := by
    have hp := g1MsmPairs_frame (curveCodec_laws h₁) [(Q, s)] (List.cons_ne_nil _ _)
    simp only [List.map_cons, List.map_nil, coordsOf_curveCodec h₁] at hp
    -- the scalar acts as a power
    have hs : gsmul s Q = Q ^ s.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val s]
      exact gsmul_nat _ _
    rw [g1MsmOutput, hp]
    dsimp only
    rw [ite_eq_left (by simp [h₁.valid]), List.foldl_cons, List.foldl_nil,
      Proofs.Algebra.Stages.affineAdd_zero, hs, ← h₁.pow]
    rfl
  g1Decodes b hs hb := by
    obtain ⟨Q, rfl⟩ := encodes_of_isG1 h₁ ⟨eq_of_beq hs, hb⟩
    exact ⟨Q, (curveCodec_laws h₁).ofEip_toEip Q, rfl⟩

/-- **The six assumptions hold together in any two groups in which the byte model computes**, for an
    input whose points are encodings: the printed generator encodes `P.g₁`, every commitment encodes
    an element, `g2` encodes `g`, and `sG2` encodes the multiple `s` of `g`.

    The environment has Rust's constants; the key is the input's, with each commitment decoded; the
    SRS points are `g⁻¹` and `g ^ s`. Each clause of `Decodes` is then one hypothesis or one of the
    round trips. -/
theorem faithful_of_coords (I : GenInput) (h₁ : Coords₁ ξ₁) (h₂ : Coords₂ ξ₂)
    (hg₁ : g1PointBytes (ξ₁ P.g₁) = g1GeneratorEip)
    (hf : ∀ b ∈ I.vk.fixedCommitments, IsG1 b) (hp : ∀ b ∈ I.vk.permutation.commitments, IsG1 b)
    (g : G₂) (s : ℕ) (hg : I.srs.g2 = g2PointBytes (ξ₂ g))
    (hs : I.srs.sG2 = g2PointBytes (affineSmul fp2Ops s (ξ₂ g))) :
    ∃ (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
      (params : ParamsVerifierKZG G₁ G₂) (product : PairingProduct) (P : Precompiles),
      E.dummyQueries = false ∧ RustConstants E ∧ Decodes E c₂ I vk params ∧ G1CodecLaws E.g1 ∧
        HonestPrecompiles P product ∧ Eip2537.Holds E.g1 c₂ product := by
  -- the commitment that a string encodes; the default is never used
  let dec : Bytes → G₁ := fun b => ((curveCodec ξ₁).ofEip? b).getD 1
  have hdec : ∀ b, IsG1 b → (curveCodec ξ₁).toEip (dec b) = b := by
    intro b hb
    obtain ⟨Q, rfl⟩ := encodes_of_isG1 h₁ hb
    simp only [dec, (curveCodec_laws h₁).ofEip_toEip, Option.getD_some]
  have hmap : ∀ l : Array Bytes, (∀ b ∈ l, IsG1 b) →
      (l.map dec).map (curveCodec ξ₁).toEip = l := by
    intro l hl
    rw [Array.map_map]
    exact (Array.map_congr_left fun b hb => hdec b (hl b hb)).trans l.map_id
  refine ⟨⟨curveCodec ξ₁, frFc, frDelta, false⟩, curveG2Enc ξ₂, I.vk.mapG dec,
    ⟨g ^ s, g⁻¹, g ^ s⟩, curveProduct (P := P) ξ₁ ξ₂, honestFn (curveProduct (P := P) ξ₁ ξ₂),
    rfl, ⟨rfl, rfl⟩, ?_, curveCodec_laws h₁, honestFn_honest _, curve_holds h₁ h₂⟩
  exact
    { key := by
        simp only [VerifyingKey.mapG, hmap _ hf, hmap _ hp]
      g1Base := hg₁.symm
      g2 := by rw [hg, inv_inv]; rfl
      sG2 := by rw [hs, ← h₂.pow]; rfl
      negSG2 := by
        show g2NegEip (g2PointBytes (ξ₂ (g ^ s))) = g2PointBytes (ξ₂ (g ^ s)⁻¹)
        rw [g2NegEip_pointBytes (h₂.canon _), h₂.inv] }

end Holds

/-- **The six assumptions can hold together**, for every input whose points are points.

    In words: if the commitments of the input are points that the precompiles accept, its `g2` is an
    accepted point other than infinity, and its `sG2` is a multiple of `g2`, then there are groups
    of order `r`, a pairing, a codec, a key, SRS points and a precompile function for which each
    of the six is true. So the six do not contradict each other, and they are not what could make a
    theorem of the project empty for such an input.

    What it does not say: that the other hypotheses of the theorems hold too; that is
    `hypotheses_hold` (`Headline.lean`). Nor that BLS12-381 with the ate
    pairing and Rust's compressed form is such an example: the pairing here is defined from discrete
    logarithms (`logPairing`), and the 48-byte form is not Rust's (`curveCodec`).

    Proof: the first group is all accepted points of the first curve, the second the multiples of
    the input's `g2`; `faithful_of_coords` does the rest. -/
theorem exists_faithful (I : GenInput) (hI : RealPoints I) :
    ∃ (G₁ G₂ Gₜ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Group Gₜ)
      (_ : PrimeOrderWith G₁ r) (_ : PrimeOrderWith G₂ r) (_ : PrimeOrderWith Gₜ r)
      (_ : Module (ZMod r) (Additive G₁)) (_ : Module (ZMod r) (Additive G₂))
      (_ : Module (ZMod r) (Additive Gₜ)) (_ : AdmissiblePairing G₁ G₂ Gₜ)
      (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
      (params : ParamsVerifierKZG G₁ G₂) (product : PairingProduct) (P : Precompiles),
      E.dummyQueries = false ∧ RustConstants E ∧ Decodes E c₂ I vk params ∧ G1CodecLaws E.g1 ∧
        HonestPrecompiles P product ∧ Eip2537.Holds E.g1 c₂ product := by
  -- the point of the second curve that the input's `g2` encodes
  obtain ⟨hsize, P, hP, hv, h0, s, hs⟩ := hI.g2
  obtain ⟨hc, hb⟩ := g2PointBytes_of_read hsize hP
  obtain ⟨Q, rfl⟩ := xy₂_surj P hc (Bool.and_eq_true _ _ ▸ hv : _ ∧ _).1
  have hQ : r • Q = 0 := order_of_valid blsR_eq_r Q hv
  have hQ0 : Q ≠ 0 := fun h => h0 (h ▸ xy₂_zero)
  -- the three groups, of order `r`
  let G₂ : Type := Subgroup.zpowers (Multiplicative.ofAdd Q)
  let Gₜ : Type := Multiplicative (ZMod r)
  have : PrimeOrderWith G₂ r := zpowers_card Q hQ hQ0
  have : PrimeOrderWith Gₜ r := ⟨Nat.card_zmod r⟩
  let := zmodModule Accepted
  let := zmodModule G₂
  let := zmodModule Gₜ
  -- the pairing, with the printed generator and the input's `g2` as generators
  obtain ⟨g₁, hg₁, hg₁b⟩ := generator_accepted
  let g₂ : G₂ := ⟨Multiplicative.ofAdd Q, Subgroup.mem_zpowers _⟩
  have hg₂ : g₂ ≠ 1 := fun h => hQ0 (Multiplicative.ofAdd.injective (congrArg Subtype.val h))
  let : AdmissiblePairing Accepted G₂ Gₜ := logPairing Gₜ g₁ g₂ hg₁ hg₂
  exact ⟨Accepted, G₂, Gₜ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    faithful_of_coords I (coords₁_killed blsR_eq_r) (coords₂_zpowers blsR_eq_r Q hQ) hg₁b hI.fixed
      hI.perm g₂ s hb.symm hs⟩

end Midfall.Witness
