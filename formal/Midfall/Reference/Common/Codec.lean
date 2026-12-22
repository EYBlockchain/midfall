import Midfall.Reference.Common.Curve
import Midfall.Reference.Common.Bytes

/-!
# Midfall.Reference.Common.Codec: scalar and point encodings of the transcript

## Purpose
The byte encodings the Rust Keccak transcript uses for scalars and G1 points, and the
reduction of a digest to a challenge. Layer: Reference (shared helpers). Used by
`Midfall/Reference/Exec/Transcript.lean`, `Verifier.lean`, `Native.lean` and the other
verifier files, and by `Midfall/Spec/Assumptions/Codec.lean`, which states the laws of
`G1Codec`.

There is no concrete BLS12-381 in the Lean ecosystem (see `Common/Curve.lean`), so the
curve-dependent half, the G1 codec, is a structure of functions (`G1Codec`) passed as a
parameter; its laws are named assumptions. The scalar codecs are concrete: `Fr p = ZMod p` is
computable and canonicity is a decidable bound.

## Main definitions
* `frOfDigest`: a 32-byte digest read big-endian and reduced modulo `p` (Rust
  `sample_keccak_digest_be_mod_r`).
* `frToRepr`: a scalar as 32 little-endian bytes, the proof's wire form (Rust `to_bytes`).
* `frOfRepr?`: 32 little-endian bytes as a scalar, rejecting values at or above `p` (Rust
  `read`, `PrimeField::from_repr`).
* `frToInputBE`: a scalar as 32 big-endian bytes, the form the transcript absorbs (Rust
  `to_input`).
* `E1`: pairs of base-field values; a placeholder for the points of the curve equation,
  unused at present.
* `G1Codec`: the four G1 point codecs (compressed read and write, the 128-byte EIP-2537 write
  and its decoder).
* `g1CompressedWidth`, `g1EipWidth`: 48 and 128.
* `G1Codec.eipRoundtrip`, `G1Codec.compressedRoundtrip`: the two canonicity properties
  (whatever a decoder accepts re-encodes to the same bytes).

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
The G1 codec is a parameter: nothing here ties `ofCompressed?` or `toEip` to blst (audit
finding F5). Its laws are stated as `G1CodecLaws` in `Midfall/Spec/Assumptions/Codec.lean`.
`frOfDigest` is Rust's reduction only when `p` is the scalar field modulus
(`Midfall/Spec/Assumptions/Pairing.lean`). `frOfRepr?` accepts exactly the values below `p`,
which is blst's scalar check (audit finding F6, settled).

## References
docs/SPEC.md §2.3 ("Which Rust verifier this is"); `proofs/src/transcript/implementors.rs:20-41`
(digest reduction), `:265-313` (G1 under Keccak), `:316-342` (scalar under Keccak);
`curves/src/bls12_381/g1.rs:369-372` (`from_compressed`); docs/port-audit.md, review table
"Common/", findings F5, F6 and G3.
-/

namespace Midfall

/-- Challenge derivation: the big-endian digest reduced into the scalar field
    (rust: proofs/src/transcript/implementors.rs:20-41,
    sample_keccak_digest_be_mod_r: BigUint::from_bytes_be(&h) % r, then
    from_repr, which is always canonical after the reduction). -/
def frOfDigest {p : ℕ} [Fact (Nat.Prime p)] (d : H256) : Fr p := Nat.cast d.toNat

/-- rust: ff::PrimeField::to_repr for the BLS12-381 scalar field: the canonical
    value in 32 little-endian bytes. This is the *wire* order
    (proofs/src/transcript/implementors.rs:323-325, `to_bytes`). -/
def frToRepr {p : ℕ} [Fact (Nat.Prime p)] (x : Fr p) : Bytes :=
  natToBytesLE x.val 32

/-- rust: proofs/src/transcript/implementors.rs:327-334 (`read` for Fq):
    `PrimeField::from_repr`, which is none unless the little-endian value is
    strictly below the modulus: `from_repr` checks canonicity. -/
def frOfRepr? {p : ℕ} [Fact (Nat.Prime p)] (b : Bytes) : Option (Fr p) :=
  if b.size == 32 && bytesToNatLE b < p then some (Nat.cast (bytesToNatLE b)) else none

/-- rust: proofs/src/transcript/implementors.rs:317-321 (`to_input` for Fq):
    the repr reversed, i.e. big-endian. The transcript absorbs big-endian and
    transmits little-endian; the two must not be confused. -/
def frToInputBE {p : ℕ} [Fact (Nat.Prime p)] (x : Fr p) : Bytes :=
  natToBytesBE x.val 32

/-- The points of the curve equation, all `Fp`-points and not only the r-torsion: EIP-2537
    G1ADD performs no subgroup check, so the precompile's arithmetic lives here. A
    placeholder (a pair of coordinates); nothing uses it at present. -/
abbrev E1 (Fp : Type) : Type := Fp × Fp

/-- The G1 point codecs the transcript and the calldata need, as a structure of functions
    (a parameter: there is no concrete curve).

    Each field stands for one Rust function:

    * `ofCompressed?`: rust `proofs/src/transcript/implementors.rs:305-312` (`read` for
      `G1Projective`), which calls `GroupEncoding::from_bytes`; for BLS12-381 that checks
      that the point is on the curve and torsion-free (`curves/src/bls12_381/g1.rs:369-372`).
      A point on the curve but outside the r-torsion is rejected here, when the transcript
      reads it.
    * `toCompressed`: rust `implementors.rs:301-303` (`to_bytes`), the 48-byte wire encoding.
    * `toEip`: rust `implementors.rs:284-299` (`to_input`): 16 zero bytes, x big-endian (48),
      16 zero bytes, y big-endian (48); 128 zero bytes for the identity (the EIP-2537
      convention, not the BLS-specification form with a leading `0x40`).
    * `ofEip?`: a decoder for the 128-byte form. No Rust code decodes this form: the
      transcript reads the 48-byte compressed form, and `to_input` only writes. `ofEip?` is a
      Lean-side definition for the contract side (the calldata decoder and the precompile
      model), not a port of a Rust function. Nothing here says whether it checks subgroup
      membership; what is required of it is stated in `G1CodecLaws`
      (`Midfall/Spec/Assumptions/Codec.lean`). -/
structure G1Codec (G₁ : Type) where
  ofCompressed? : Bytes → Option G₁
  toCompressed : G₁ → Bytes
  toEip : G₁ → Bytes
  ofEip? : Bytes → Option G₁

/-- The 48-byte compressed width, pinned so that a wrong-length encoding is a shape error
    rather than a silent decode failure. -/
def g1CompressedWidth : Nat := 48
/-- The 128-byte EIP-2537 padded width. -/
def g1EipWidth : Nat := 128

/-- The 128-byte encoding is canonical: whatever `ofEip?` accepts re-encodes to the same
    bytes. This is the anti-malleability property, stated decoder-first over accepted byte
    strings rather than encoder-first over values.

    The encoder-first form `∀ P, ofEip? (toEip P) = some P` fails for any representation
    with redundant structure: with `G1Affine := { isInfinity, x, y }` the value
    `⟨false, 0, 0⟩` is not a point, yet `toEip` maps it to 128 zero bytes and the decoder
    returns the identity, so that form would be false on junk values rather than on a real
    defect. The form below says what matters, that two distinct 128-byte strings cannot
    decode to the same point, and mirrors `compressedRoundtrip`. (The encoder-first law, for
    the abstract group, is the separate field `ofEip_toEip` of `G1CodecLaws`.) -/
def G1Codec.eipRoundtrip {G₁ : Type} (c : G1Codec G₁) : Prop :=
  ∀ b : Bytes, ∀ P : G₁, c.ofEip? b = some P → c.toEip P = b

/-- `ofCompressed?` only returns points whose compressed encoding is the one it was given:
    the 48-byte encoding is canonical. Without it, two different proofs could read to the
    same points and the same transcript. It is the one codec law the message form of the
    verdict needs (`verify_iff_msgs`, `accepts_iff`). -/
def G1Codec.compressedRoundtrip {G₁ : Type} (c : G1Codec G₁) : Prop :=
  ∀ b : Bytes, ∀ P : G₁, c.ofCompressed? b = some P → c.toCompressed P = b

end Midfall
