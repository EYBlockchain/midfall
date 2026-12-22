import Midfall.Reference.Common.Codec
import Midfall.Reference.Common.Bytes
import Midfall.Spec.Assumptions.Pairing

/-!
# Midfall.Spec.Assumptions.Codec: the laws of the G1 point codec, and the scalar repr

## Purpose
The G1 point codec is a parameter of the library (`Midfall.G1Codec`, in
`Reference/Common/Codec.lean`): the contract reads 128-byte EIP-2537 encodings from calldata,
and the Lean verifier absorbs the decoded points re-serialised by the same codec. The two agree
only if the codec is canonical in both directions, so the laws are named here once, as
`G1CodecLaws`, instead of being scattered through the theorems. The file also proves the
scalar half: the 32-byte little-endian repr round-trips in both directions. Layer: Spec, named
assumptions (SPEC §3, §2.6). Imported by `Reference/Calldata/Codec.lean`,
`Reference/Exec/TranscriptLog.lean` and `Reference/Exec/Accumulator.lean`; `G1CodecLaws` is a
hypothesis in `Statements.lean`, `Spec/Exclusions.lean`, `Reference/AccumulatorVerdict.lean`,
`Reference/Calldata/Codec.lean` and `Spec/Assumptions/Eip2537.lean`.

## Main definitions
* `G1CodecLaws c`: the eight laws of a G1 codec `c`.
* `lowDigits`: the digits the little-endian emitter writes, as a list.
* `shortEipCodec`, `nullDecoderCodec`: two degenerate codecs, each refuting some of the laws.
* `logCodec`: a codec that satisfies all of them.
* `frReprKats_ok`, `codecWidthKats_ok`, `frReprBytesKats_ok`: the same facts as computations.

## Main statements
* `natToBytesLowFirst_size`, `frToRepr_size`: the emitter writes exactly `len` bytes.
* `frOfRepr_frToRepr`: for `p ≤ 2^256`, a scalar round-trips through its repr (encoder first);
  `frOfRepr_fails_above_width` shows the bound is needed, and `primes_above_two_pow_256` that
  this counterexample's hypothesis is satisfiable.
* `natToBytesLE_bytesToNatLE`: re-emitting what the little-endian reader read gives back the
  same bytes, at the string's own width.
* `frOfRepr_frToRepr_bytes`: whatever `frOfRepr?` accepts, `frToRepr` re-emits byte for byte
  (decoder first; no bound on `p`). `frOfRepr_bytesRefutesNonCanonical` and
  `frOfRepr_bytesRefutesWrongWidth` show the canonicity test and the width test are needed.
* `ofLowDigits_lt_pow`, `ofLowDigits_inj`: positional notation is bounded and unique on
  equal-length digit lists.
* Three `example`s: `shortEipCodec` and `nullDecoderCodec` do not satisfy `G1CodecLaws`.
* `logCodec_laws`: the eight laws hold together of one codec, so they do not contradict each other.

## Proof strategy
The byte lemmas go through digit lists: `lowDigits_go` describes the emitter's loop, and
`bytesToNatLE_eq_ofLowDigits` and `bytesToNatLE_natToBytesLE` (in `Common/Bytes.lean`) describe
the reader. The decoder-first round trip then needs only that positional notation is injective
on equal-length lists of digits below the base (`ofLowDigits_inj`) and that the value read is
below `256 ^ size` (`ofLowDigits_lt_pow`).

## Assumptions
`G1CodecLaws c` is the named assumption (SPEC §2.6). It is a hypothesis structure, not a class: it
is not proved of the codec that Rust and the chain use. An example on the points of BLS12-381
satisfies it (`curveCodec_laws` in `Midfall/Proofs/Witness/Main.lean`); its 48-byte form is not
Rust's. The fields:
* `eipRoundtrip`, `compressedRoundtrip` (decoder first): whatever the decoder accepts, the
  encoder re-emits byte for byte. Real-world meaning: the 128-byte EIP-2537 form and the
  48-byte compressed form (Rust `to_bytes` and `read` on `G1Projective`,
  `proofs/src/transcript/implementors.rs:301-312`) are canonical. If false, two calldata
  encodings could be absorbed as one transcript input, or the contract and Rust could hash
  different bytes for the same proof.
* `ofEip_toEip` (encoder first): decoding an encoding gives the point back. Needed only where
  the encoder is the library's own (`asPublicInputPoint`, `encodeContractProof`); if false, the
  calldata the library builds would not decode to the points it encodes.
* `ofCompressed_toCompressed` (encoder first, 48-byte form; added with the user's approval on
  2026-12-22, PLAN §3 decision 75): decoding the compressed form of a point gives the point back.
  Real-world meaning: the prover can transmit every point of the group. If false for a point `B`,
  no native proof ever carries `B`, while calldata can (in the 128-byte form); the contract could
  accept such calldata and the Rust verifier could not. The other laws do not imply it
  (`mergeCodec_not_encoderFirst` in `Midfall/Proofs/Algebra/Schedule/Codec.lean`).
* `eipShape`: a non-identity point is encoded in the 16-48-16-48 EIP-2537 frame (EIP-2537,
  "Fine points and encoding of base elements", G1 point encoding) with coordinates below
  `pBase`, not both zero. Real-world meaning: the encoding is one the precompiles and the
  contract's range checks accept (`AssemblyHelpers.yul:75-90` checks the zero padding and the
  coordinate range; for accumulator points `AccumulatorHelpers.yul:152-153` also rejects
  `(0,0)`). If false, the contract would reject, or treat as the identity, a point Rust accepts.
* `toEip_one`: the identity is 128 zero bytes, the EIP-2537 encoding of the point at infinity.
  The contract absorbs the committed-instance point as 128 zero bytes
  (`TranscriptProofParser.yul:30-46`) while Lean absorbs `toEip 1`; if false, the transcripts
  diverge from the first absorb.
* `compressedWidth`, `eipWidth`: the encoders write 48 and 128 bytes; if false, a wrong-length
  encoding would be a silent decoding failure instead of a shape error.
The scalar lemmas carry their own bound `p ≤ 2^256` where it is needed (encoder first).

## References
docs/SPEC.md §2.6 (`G1CodecLaws`); EIP-2537 (G1 encoding, point at infinity). Rust:
`proofs/src/transcript/implementors.rs:284-312` (G1 `to_input`, `to_bytes`, `read`), `:317-334`
(scalar `to_input`, `to_bytes`, `read`, `from_repr`). Templates
(`proofs/solidity-verifier/templates/partials/verifier/`): `AssemblyHelpers.yul:75-90`,
`AccumulatorHelpers.yul:148-153`, `TranscriptProofParser.yul:30-46`.
-/

namespace Midfall.Assumptions
open Midfall

/-! ### The G1 codec law bundle -/

/-- The G1 codec laws the accumulator, calldata and headline statements take as a hypothesis;
    none is proved in the library. The two round trips are decoder-first
    (`G1Codec.eipRoundtrip`, `G1Codec.compressedRoundtrip`); `ofEip_toEip` and
    `ofCompressed_toCompressed` are the encoder-first laws, which `G1Codec` itself does not
    carry. The first is needed only where the encoder is the library's own
    (`asPublicInputPoint`, `encodeContractProof`), the second to turn the messages of a calldata
    into native proof bytes (`schedWire_schedule`).

    `eipShape` is the EIP-2537 frame shape with in-field coordinates, not both zero:
    `AccumulatorHelpers.yul:152-153` rejects `(0,0)` for accumulator points, so a codec that
    encoded a non-identity point as all-zero bytes would make the contract and the
    transcript disagree about the identity. `toEip_one` is the other half: the contract
    absorbs the committed point as 128 zero bytes (`TranscriptProofParser.yul:30-46`) while
    Lean absorbs `toEip 1`. -/
structure G1CodecLaws {G₁ : Type} [Group G₁] (c : G1Codec G₁) : Prop where
  /-- decoder-first: whatever ofEip? accepts re-encodes to the same bytes. -/
  eipRoundtrip : c.eipRoundtrip
  /-- decoder-first for the 48-byte transcript form. -/
  compressedRoundtrip : c.compressedRoundtrip
  /-- encoder-first, restricted to real points: needed by decodeAcc_encode and
      calldata_roundtrip. -/
  ofEip_toEip : ∀ Q : G₁, c.ofEip? (c.toEip Q) = some Q
  /-- encoder-first for the 48-byte transcript form: every point can be transmitted. -/
  ofCompressed_toCompressed : ∀ Q : G₁, c.ofCompressed? (c.toCompressed Q) = some Q
  /-- the 16-48-16-48 EIP-2537 frame, coordinates in field and not both zero. -/
  eipShape : ∀ Q : G₁, Q ≠ 1 → ∃ x y : Nat, x < pBase ∧ y < pBase ∧ ¬ (x = 0 ∧ y = 0) ∧
    c.toEip Q = natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++ natToBytesBE y 48
  /-- identity is exactly 128 zero bytes (the EIP-2537 point at infinity). -/
  toEip_one : c.toEip 1 = natToBytesBE 0 128
  /-- the two widths, so a wrong-length repr is a shape error, not a silent none. -/
  compressedWidth : ∀ Q : G₁, (c.toCompressed Q).size = g1CompressedWidth
  eipWidth : ∀ Q : G₁, (c.toEip Q).size = g1EipWidth

/-! ### Byte lemmas

The byte lemmas the calldata and accumulator statements share. This file holds the shape half
(the emitter writes exactly `len` bytes); the value half, `bytesToNatLE_natToBytesLE`, is in
`Common/Bytes.lean`. -/

/-- The digits natToBytesLowFirst emits, least significant first, as a list. This
    is the shape the emitter's accumulator builds, and naming it is what makes the
    induction go through without reasoning about ByteArray internals. -/
def lowDigits : Nat → Nat → List UInt8
  | _, 0 => []
  | n, k+1 => Nat.toUInt8 (n % 256) :: lowDigits (n / 256) k

/-- The emitter's accumulator step, as a list equation. -/
theorem lowDigits_go : ∀ (len : Nat) (n : Nat) (acc : Bytes),
    (Midfall.natToBytesLowFirst.go n len acc).data.toList =
      acc.data.toList ++ lowDigits n len := by
  -- Induction on `len`, for every value and accumulator. At 0 the loop returns its accumulator and
  -- `lowDigits` is empty. One step pushes the byte `n % 256` (`hpush`) and continues on `n / 256`;
  -- the induction hypothesis at the pushed accumulator, with associativity, gives `acc ++ (n % 256)
  -- :: lowDigits (n / 256) k`, which is `acc ++ lowDigits n (k + 1)` by `rfl`.
  intro len
  induction len with
  | zero => intro n acc; simp [Midfall.natToBytesLowFirst.go, lowDigits]
  | succ k ih =>
      intro n acc
      show (Midfall.natToBytesLowFirst.go (n/256) k
            (acc.push (Nat.toUInt8 (n % 256)))).data.toList = _
      rw [ih (n := n/256) (acc := acc.push (Nat.toUInt8 (n % 256)))]
      have hpush : (acc.push (Nat.toUInt8 (n % 256))).data.toList =
          acc.data.toList ++ [Nat.toUInt8 (n % 256)] := by
        cases acc with
        | mk arr => simp [ByteArray.push, Array.toList_push]
      rw [hpush, List.append_assoc]
      rfl

/-- The emitter always produces exactly len bytes: the half of frOfRepr_frToRepr that is
    about the shape of a repr rather than its value, so `frOfRepr?`'s width test passes on
    `frToRepr`'s output. -/
theorem natToBytesLowFirst_size (n len : Nat) :
    (natToBytesLowFirst n len).size = len := by
  -- Prove the loop adds exactly `len` bytes to any accumulator (`h`), by induction on `len`: each
  -- step is one `push` (`ByteArray.size_push`) followed by the induction hypothesis. Started from
  -- the empty accumulator, whose size is 0, the result has `len` bytes.
  show (Midfall.natToBytesLowFirst.go n len Bytes.empty).size = len
  have h : ∀ (len : Nat) (n : Nat) (acc : Bytes),
      (Midfall.natToBytesLowFirst.go n len acc).size = acc.size + len := by
    intro len
    induction len with
    | zero => intro n acc; simp [Midfall.natToBytesLowFirst.go]
    | succ k ih =>
        intro n acc
        show (Midfall.natToBytesLowFirst.go (n/256) k
              (acc.push (Nat.toUInt8 (n % 256)))).size = _
        rw [ih (n := n/256) (acc := acc.push (Nat.toUInt8 (n % 256)))]
        rw [ByteArray.size_push]
        omega
  rw [h]
  have h0 : Bytes.empty.size = 0 := rfl
  omega

/-- The same fact for the two public spellings, so a caller never has to know that
    natToBytesLE is natToBytesLowFirst. -/
theorem frToRepr_size {p : ℕ} [Fact (Nat.Prime p)] (x : Fr p) :
    (frToRepr x).size = 32 := natToBytesLowFirst_size x.val 32

/-! ### The scalar repr round trip -/

/-- A canonical scalar round-trips through its 32-byte little-endian repr
    (rust: `ff::PrimeField::to_repr` then `from_repr`, `implementors.rs:323-334`). The
    bound p <= 2^256 is needed: frToRepr truncates to 32 bytes (`natToBytesLE` in
    `Common/Bytes.lean`), so for p > 2^256 a value at or above 2^256 decodes to its
    residue, not to itself (`frOfRepr_fails_above_width`). The decoder-first direction
    (`frOfRepr_frToRepr_bytes`) does not need it.

    The shape half is `natToBytesLowFirst_size` (so frOfRepr?'s width test passes) and
    the value half is `bytesToNatLE_natToBytesLE` (`Common/Bytes.lean`). `Array.foldl` is
    not definitionally the list fold, but core exports the equation as
    `Array.foldl_toList` (`Init/Data/Array/Bootstrap.lean:45`), the single step
    `bytesToNatBE_toList` needs. `frReprKats_ok` below computes the round trip at p = 17. -/
theorem frOfRepr_frToRepr {p : ℕ} [Fact (Nat.Prime p)] (hp : p ≤ 2 ^ 256) (x : Fr p) :
    frOfRepr? (p := p) (frToRepr x) = some x := by
  -- The repr is 32 bytes (`frToRepr_size`) and reads back as `x.val` (`bytesToNatLE_natToBytesLE`,
  -- with `x.val < p ≤ 2^256` removing the `mod`), so the decoder's test `x.val < p` passes and it
  -- returns `(x.val : Fr p)`, which is `x` (`hcast`). The failing branch contradicts `x.val < p`.
  have hval : x.val < p := ZMod.val_lt x
  have hv : bytesToNatLE (frToRepr x) = x.val := by
    show bytesToNatLE (Midfall.natToBytesLE x.val 32) = x.val
    rw [Midfall.bytesToNatLE_natToBytesLE, Midfall.pow_256_32]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hval hp)
  have hcast : (x.val : Fr p) = x := by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hval]
  rw [frOfRepr?, frToRepr_size x, hv]
  split
  · rw [hcast]
  · simp_all

/-- The bound p <= 2^256 in frOfRepr_frToRepr is needed: for every modulus above it the
    element 2^256 has a 32-byte repr of all zeros, which decodes to 0 and not to itself, so
    the encoder-first round trip fails.

    It is stated under a hypothesis rather than at a literal prime because a
    Fact (Nat.Prime p) instance for a prime above 2^256 cannot be produced within the
    kernel budget (it is primality of a 257-bit number); the antecedent is shown
    satisfiable by primes_above_two_pow_256. `bytesValueRoundTrip_ok` in
    `Common/Bytes.lean` evaluates `bytesToNatLE (natToBytesLE (2^256) 32) == 0`, the single
    step this lemma turns into a theorem. -/
theorem frOfRepr_fails_above_width {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 ^ 256 < p) :
    ∃ x : Fr p, frOfRepr? (p := p) (frToRepr x) ≠ some x := by
  -- Take `x = 2^256` in `Fr p`; since `2^256 < p` its value is `2^256` (`hval`). Its 32-byte repr
  -- is all zeros, so it reads back as `2^256 mod 2^256 = 0` (`hv`) and the decoder returns 0 (or
  -- nothing). Neither is `x`, because `x.val = 2^256 ≠ 0` (`hzero`).
  set x : Fr p := ((2 ^ 256 : ℕ) : Fr p) with hx
  have hval : x.val = 2 ^ 256 := by
    show ((2 ^ 256 : ℕ) : Fr p).val = 2 ^ 256
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  have hv : bytesToNatLE (frToRepr x) = 0 := by
    show bytesToNatLE (Midfall.natToBytesLE x.val 32) = 0
    rw [hval, Midfall.bytesToNatLE_natToBytesLE, Midfall.pow_256_32, Nat.mod_self]
  have hzero : (0 : Fr p) ≠ x := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_zero, hval] at this
    exact absurd this (by omega)
  have hpos : (0 : Nat) < p := Nat.Prime.pos (Fact.out : Nat.Prime p)
  refine ⟨x, ?_⟩
  rw [frOfRepr?, frToRepr_size x, hv]
  split
  · intro h
    exact hzero (by simpa using h)
  · simp_all

/-- The hypothesis of frOfRepr_fails_above_width is satisfiable, so that lemma is
    not an implication with an impossible antecedent: primes above 2^256 exist
    (Euclid, as Nat.exists_infinite_primes). -/
theorem primes_above_two_pow_256 : ∃ p : ℕ, 2 ^ 256 < p ∧ p.Prime := by
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (2 ^ 256 + 1)
  exact ⟨q, by omega, hq2⟩

/-! ### Non-vacuity -/

/-- The bundle is not the trivial predicate: some of its fields are refuted by the two
    degenerate codecs below. Both are written over `Multiplicative (ZMod 17)`, a
    non-trivial group that needs no curve. -/
def shortEipCodec : G1Codec (Multiplicative (ZMod 17)) where
  toEip := fun _ => natToBytesBE 0 96
  ofEip? := fun _ => none
  toCompressed := fun _ => Bytes.empty
  ofCompressed? := fun _ => none

/-- The honest 128-zero identity encoding with a decoder that answers nothing:
    the shape is right and the encoder-first law is what fails. -/
def nullDecoderCodec : G1Codec (Multiplicative (ZMod 17)) where
  toEip := fun _ => natToBytesBE 0 128
  ofEip? := fun _ => none
  toCompressed := fun _ => natToBytesBE 0 48
  ofCompressed? := fun _ => none

/-- toEip_one and eipWidth are needed: a codec that drops the two padding words satisfies
    every algebraic law and still disagrees with the contract about the committed point.
    Refuted by byte count, which keeps the check within the kernel budget (a 128-element
    `decide` exceeds the recursion depth). -/
example : G1CodecLaws shortEipCodec → False := by
  intro l
  have h : (shortEipCodec.toEip 1).size = (natToBytesBE 0 128).size := congrArg ByteArray.size l.toEip_one
  exact absurd h (by decide)

example : G1CodecLaws shortEipCodec → False := by
  intro l
  have h : (shortEipCodec.toEip (1 : Multiplicative (ZMod 17))).size = g1EipWidth :=
    l.eipWidth (1 : Multiplicative (ZMod 17))
  exact absurd h (by decide)

/-- ofEip_toEip is needed: a decoder that rejects everything makes the encoder-first law
    false at the identity, which is the one point the contract always sees (the committed
    instance column). -/
example : G1CodecLaws nullDecoderCodec → False := by
  intro l
  have h := l.ofEip_toEip (1 : Multiplicative (ZMod 17))
  simp [nullDecoderCodec] at h

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A point of the group of 17 elements, written as its logarithm in `n` big-endian bytes. -/
def logWrite (n : Nat) (Q : Multiplicative (ZMod 17)) : Bytes :=
  natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n

/-- Reads a logarithm back; refuses every string that `logWrite n` does not produce. -/
def logRead (n : Nat) (b : Bytes) : Option (Multiplicative (ZMod 17)) :=
  if natToBytesBE (bytesToNatBE b) n = b ∧ bytesToNatBE b < 17 then
    some (.ofAdd (bytesToNatBE b : ZMod 17)) else none

/-- The encoding has the width asked for. -/
theorem logWrite_size (n : Nat) (Q : Multiplicative (ZMod 17)) : (logWrite n Q).size = n := by
  unfold logWrite natToBytesBE
  rw [ByteArray.size]
  simp [Array.length_toList, natToBytesLowFirst_size]

/-- Decoder first: an accepted string is the encoding of the point read from it. -/
theorem logWrite_logRead (n : Nat) (b : Bytes) (Q : Multiplicative (ZMod 17))
    (h : logRead n b = some Q) : logWrite n Q = b := by
  unfold logRead at h
  split at h
  · rename_i hb
    cases h
    show natToBytesBE (ZMod.val ((bytesToNatBE b : ℕ) : ZMod 17)) n = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb.2, hb.1]
  · cases h

/-- Encoder first: a point is read back from its encoding, if 17 numbers fit in `n` bytes. -/
theorem logRead_logWrite {n : Nat} (hn : 17 ≤ 256 ^ n) (Q : Multiplicative (ZMod 17)) :
    logRead n (logWrite n Q) = some Q := by
  have hval : ZMod.val (Multiplicative.toAdd Q) < 17 := ZMod.val_lt _
  have hread : bytesToNatBE (logWrite n Q) = ZMod.val (Multiplicative.toAdd Q) := by
    rw [logWrite, bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hval hn)]
  rw [logRead, hread, ite_eq_left ⟨rfl, hval⟩, ZMod.natCast_zmod_val]
  rfl

/-- 128 bytes of a logarithm are the EIP-2537 frame with `x = 0` and `y` the logarithm. -/
theorem logWrite_frame (Q : Multiplicative (ZMod 17)) :
    logWrite (48 + 80) Q = natToBytesBE 0 16 ++ natToBytesBE 0 48 ++ natToBytesBE 0 16 ++
      natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) 48 := by
  have h1 := natToBytesBE_split 0 (ZMod.val (Multiplicative.toAdd Q)) 48
    (Nat.lt_of_lt_of_le (ZMod.val_lt _) (by decide)) 80
  have h2 := natToBytesBE_split 0 0 16 (by decide) 64
  have h3 := natToBytesBE_split 0 0 48 (by decide) 16
  rw [Nat.zero_mul, Nat.zero_add] at h1 h2 h3
  rw [logWrite, h1, h2, h3]

/-- The identity has the logarithm 0. -/
theorem logWrite_one (n : Nat) : logWrite n 1 = natToBytesBE 0 n :=
  congrArg (natToBytesBE · n) (ZMod.val_zero (n := 17))

-- From here on only the lemmas above speak of the two functions; unfolding them would make Lean
-- compute 128 bytes.
attribute [local irreducible] logWrite logRead

/-- **A codec with all the laws**: a point is written as its logarithm, in both widths. -/
def logCodec : G1Codec (Multiplicative (ZMod 17)) where
  toEip := logWrite g1EipWidth
  ofEip? := logRead g1EipWidth
  toCompressed := logWrite g1CompressedWidth
  ofCompressed? := logRead g1CompressedWidth

/-- **The eight laws do not contradict each other**: `logCodec` satisfies them. This says nothing
    about the real codec, whose laws are an assumption. -/
theorem logCodec_laws : G1CodecLaws logCodec where
  eipRoundtrip := logWrite_logRead g1EipWidth
  compressedRoundtrip := logWrite_logRead g1CompressedWidth
  ofEip_toEip := logRead_logWrite (by decide)
  ofCompressed_toCompressed := logRead_logWrite (by decide)
  eipShape := by
    intro Q hQ
    -- the logarithm is not 0 for a point other than 1
    have h0 : ZMod.val (Multiplicative.toAdd Q) ≠ 0 := fun h => hQ (by
      have := ZMod.natCast_zmod_val (Multiplicative.toAdd Q)
      rw [h, Nat.cast_zero] at this
      exact Multiplicative.toAdd.injective this.symm)
    exact ⟨0, _, by decide, Nat.lt_trans (ZMod.val_lt _) (by decide), fun h => h0 h.2,
      logWrite_frame Q⟩
  toEip_one := logWrite_one g1EipWidth
  compressedWidth := logWrite_size g1CompressedWidth
  eipWidth := logWrite_size g1EipWidth

/-- The scalar repr check, computed at a small prime so the kernel can reduce it: 32 bytes
    out, the round trip frOfRepr_frToRepr states, and a negative control: a decoder that
    ignored canonicity would answer `some` for the value 17 as well, which is the
    malleability `frOfRepr?` rejects. The last two lines pin the byte order: little-endian,
    so 2 is the first byte and not the last. -/
def frReprKats_ok : Bool :=
  (frToRepr (p := 17) (2 : Fr 17)).size == 32 &&
    frOfRepr? (p := 17) (frToRepr (p := 17) (2 : Fr 17)) == some (2 : Fr 17) &&
    frOfRepr? (p := 17) (frToRepr (p := 17) (16 : Fr 17)) == some (16 : Fr 17) &&
    frOfRepr? (p := 17) (natToBytesLE 17 32) == none &&
    (frToRepr (p := 17) (2 : Fr 17)).data[0]? == some 2 &&
    (frToRepr (p := 17) (2 : Fr 17)).data[1]? == some 0

#guard frReprKats_ok
/-- The two widths the law bundle pins, against the encoders they describe, and
    the 16-48-16-48 split of the EIP frame that eipShape asserts. A codec that
    emitted 47 compressed bytes would satisfy every algebraic law and still be
    wrong on the wire. -/
def codecWidthKats_ok : Bool :=
  g1CompressedWidth == 48 && g1EipWidth == 128 &&
    (natToBytesBE 0 16).size == 16 && (natToBytesBE 0 48).size == 48 &&
    (natToBytesBE 0 16).size + (natToBytesBE 0 48).size +
      (natToBytesBE 0 16).size + (natToBytesBE 0 48).size == g1EipWidth &&
    eipPad.size == 16 && (natToBytesBE 0 128).size == g1EipWidth

#guard codecWidthKats_ok
/-! ### The decoder-first byte-level Fr repr round trip

    `frOfRepr? b = some x` implies `frToRepr x = b`. `frOfRepr_frToRepr` (above) is the
    encoder-first value-level direction; this is the other direction, at byte level: a
    decoder handed raw bytes knows that re-encoding what it decoded reproduces them. There
    is no `p <= 2^256` hypothesis here: the decoder already rejected anything at or above
    `p`, so the value it returns is canonical by construction.

    The proof does not use `lowDigits_go`. It needs `bytesToNatLE_eq_ofLowDigits` and
    `bytesToNatLE_natToBytesLE` (in `Common/Bytes.lean`), that positional notation is
    injective on equal-length digit lists (`ofLowDigits_inj`), and the bound
    `ofLowDigits_lt_pow` that says the value read is small enough for an emitter of the
    same width to reproduce. -/

/-- The element list of a byte array has its size as length. -/
private theorem bytes_toList_length (bs : Bytes) : bs.data.toList.length = bs.size :=
  Array.size_eq_length_toList (xs := bs.data)

/-- The little-endian emitter's output has `len` elements. -/
private theorem natToBytesLE_toList_length (n len : Nat) :
    (natToBytesLE n len).data.toList.length = len :=
  ((bytes_toList_length (natToBytesLowFirst n len)).trans (natToBytesLowFirst_size n len))

/-- A base-`b` digit list whose digits are all `< b` has value below `b ^ length`:
    small enough for an emitter of that width to reproduce it exactly. -/
theorem ofLowDigits_lt_pow {b : ℕ} (_hb : 0 < b) : ∀ (l : List ℕ),
    (∀ d ∈ l, d < b) → ofLowDigits b l < b ^ l.length := by
  -- Induction on the digit list. For `d :: t` the value is `d + b * rest` with `d ≤ b - 1` and
  -- `rest ≤ b ^ t.length - 1` (induction hypothesis), so it is at most `b - 1 + b * (b ^ t.length -
  -- 1) < b * b ^ t.length`; the `calc` (`h5`) spells this out. The positivity hypothesis `_hb` is
  -- not used.
  intro l
  induction l with
  | nil => intro _; rw [ofLowDigits_nil]; simp
  | cons d t ih =>
      intro h
      have hd : d < b := h d List.mem_cons_self
      have ht : ∀ x ∈ t, x < b := fun x hx => h x (List.mem_cons_of_mem d hx)
      have hV := ih ht
      have h1 : d + 1 ≤ b := Nat.succ_le_of_lt hd
      have h2 : ofLowDigits b t + 1 ≤ b ^ t.length := Nat.succ_le_of_lt hV
      have h3 : b * (ofLowDigits b t + 1) ≤ b * b ^ t.length := Nat.mul_le_mul_left b h2
      have h4 : b * (ofLowDigits b t + 1) = b * ofLowDigits b t + b := by
        rw [Nat.mul_add, Nat.mul_one]
      have hpow : b ^ (d :: t).length = b * b ^ t.length := by
        rw [List.length_cons, Nat.pow_succ']
      rw [ofLowDigits_cons, hpow]
      have h5 : d + b * ofLowDigits b t + 1 ≤ b * b ^ t.length := by
        calc d + b * ofLowDigits b t + 1 = (d + 1) + b * ofLowDigits b t := by omega
          _ ≤ b + b * ofLowDigits b t := Nat.add_le_add_right h1 _
          _ = b * (ofLowDigits b t + 1) := by rw [h4]; omega
          _ ≤ b * b ^ t.length := h3
      omega

/-- **Positional notation is unique**: two equal-length lists of digits `< b` with the
    same value are the same list. The length hypothesis is needed: `[0]` and `[0, 0]` have
    the same value at every base, which `frReprBytesKats_ok` checks by computation. -/
theorem ofLowDigits_inj {b : ℕ} (hb : 1 < b) : ∀ (l l' : List ℕ),
    (∀ d ∈ l, d < b) → (∀ d ∈ l', d < b) → l.length = l'.length →
    ofLowDigits b l = ofLowDigits b l' → l = l' := by
  -- Induction on the first list, for every second list. Lists of different lengths are excluded by
  -- `hlen`. For `d :: t` and `d' :: t'`, reduce the equal values mod `b`: both leave their head
  -- digit (`hleft`, `hright`), so `d = d'`; cancelling `d` and the factor `b > 0` gives equal tail
  -- values, and the induction hypothesis makes the tails equal.
  intro l
  induction l with
  | nil =>
      intro l' _ _ hlen _
      cases l'
      · rfl
      · simp at hlen
  | cons d t ih =>
      intro l' hd hl' hlen heq
      cases l'
      · simp at hlen
      · next d' t' =>
          have h1 : ofLowDigits b (d :: t) = d + b * ofLowDigits b t := rfl
          have h2 : ofLowDigits b (d' :: t') = d' + b * ofLowDigits b t' := rfl
          rw [h1, h2] at heq
          have hdv : d < b := hd d List.mem_cons_self
          have hdv' : d' < b := hl' d' List.mem_cons_self
          have hlen' : t.length = t'.length := by simpa using hlen
          have hleft : (d + b * ofLowDigits b t) % b = d := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdv]
          have hright : (d' + b * ofLowDigits b t') % b = d' := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdv']
          have hmod : (d + b * ofLowDigits b t) % b = (d' + b * ofLowDigits b t') % b :=
            congrArg (fun x => x % b) heq
          rw [hleft, hright] at hmod
          have hrest : b * ofLowDigits b t = b * ofLowDigits b t' := by omega
          have hV : ofLowDigits b t = ofLowDigits b t' :=
            Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_one.trans hb) hrest
          have hdd : d = d' := hmod
          subst hdd
          have hsame := ih t' (fun x hx => hd x (List.mem_cons_of_mem d hx))
            (fun x hx => hl' x (List.mem_cons_of_mem d hx)) hlen' hV
          exact congrArg (List.cons d) hsame

/-- Reading a byte list as `Nat`s is injective: the `UInt8` is recoverable from its
    value, which is what lets the digit argument end at the byte array. -/
private theorem uint8_toNat_map_inj : ∀ {l l' : List UInt8},
    l.map UInt8.toNat = l'.map UInt8.toNat → l = l' := by
  -- Induction on the first list, for every second list. Lists of different lengths have maps of
  -- different lengths. For two non-empty lists the heads have equal values, so they are equal bytes
  -- (`UInt8.toNat_inj`), and the induction hypothesis on the tails finishes.
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l'
      · rfl
      · simp at h
  | cons a t ih =>
      intro l' h
      cases l'
      · simp at h
      · next b t' =>
          simp only [List.map_cons] at h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          have hab : a = b := UInt8.toNat_inj.mp h1
          subst hab
          exact congrArg (List.cons a) (ih h2)

/-- Every byte value is below 256. -/
private theorem digits_lt_map (l : List UInt8) :
    ∀ y ∈ l.map UInt8.toNat, y < 256 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact UInt8.toNat_lt x

/-- **The byte half of the decoder-first round trip**: re-encoding what the little-endian
    reader read gives back the same bytes, at the width the string has. It holds at every
    width, not just 32; no side condition is needed, because the reader cannot produce a
    value the emitter of that width would truncate. -/
theorem natToBytesLE_bytesToNatLE (b : Bytes) : natToBytesLE (bytesToNatLE b) b.size = b := by
  -- Compare the byte values of both sides. The value read is below `256 ^ b.size` (`hb`, by
  -- `ofLowDigits_lt_pow`), so re-emitting it at width `b.size` and reading again gives the same
  -- value. Both digit lists have the same length (`hlen`) and digits below 256, so
  -- `ofLowDigits_inj` makes them equal (`hmap`); `uint8_toNat_map_inj` and `ByteArray.ext` lift
  -- that to the byte arrays.
  have hsz : b.size = (b.data.toList.map UInt8.toNat).length := by
    rw [List.length_map]
    exact (bytes_toList_length b).symm
  have hb : bytesToNatLE b < 256 ^ b.size := by
    rw [bytesToNatLE_eq_ofLowDigits, hsz]
    refine ofLowDigits_lt_pow (by decide) _ (digits_lt_map b.data.toList)
  have hlen : (natToBytesLE (bytesToNatLE b) b.size).data.toList.length =
      b.data.toList.length := by
    rw [natToBytesLE_toList_length, bytes_toList_length]
  have hmap : (natToBytesLE (bytesToNatLE b) b.size).data.toList.map UInt8.toNat
      = b.data.toList.map UInt8.toNat := by
    refine ofLowDigits_inj (by decide) _ _ (digits_lt_map _) (digits_lt_map _) ?_ ?_
    · rw [List.length_map, List.length_map, hlen]
    · rw [← bytesToNatLE_eq_ofLowDigits, bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hb,
        ← bytesToNatLE_eq_ofLowDigits]
  apply ByteArray.ext
  rw [← Array.toList_inj]
  exact uint8_toNat_map_inj hmap

/-- **The decoder-first byte-level Fr repr round trip**: whatever `frOfRepr?` accepts,
    `frToRepr` re-emits byte for byte. No `p <= 2^256` hypothesis, in contrast with
    `frOfRepr_frToRepr` above: the canonicity test inside `frOfRepr?` already forces
    `bytesToNatLE b < p`, so the decoded value is the value the bytes spell. -/
theorem frOfRepr_frToRepr_bytes {p : ℕ} [Fact (Nat.Prime p)] {b : Bytes} {x : Fr p}
    (h : frOfRepr? (p := p) b = some x) : frToRepr x = b := by
  -- Unfold `frOfRepr?` and split on its test. If it fails the decoder returns `none`, contradicting
  -- `h`. If it passes, `b` has 32 bytes and value below `p`, so the decoded `x` has `x.val` equal
  -- to the value read (`hval`), and `natToBytesLE_bytesToNatLE` re-emits `b` from it.
  rw [frOfRepr?] at h
  by_cases hc : (b.size == 32 && bytesToNatLE b < p)
  · have hcs : b.size = 32 ∧ bytesToNatLE b < p := by simpa using hc
    rw [ite_eq_left hc] at h
    have hval : x.val = bytesToNatLE b := by
      have hx := Option.some.inj h
      rw [← hx, ZMod.val_natCast, Nat.mod_eq_of_lt hcs.2]
    show natToBytesLE x.val 32 = b
    rw [hval, ← hcs.1]
    exact natToBytesLE_bytesToNatLE b
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)

/-- The hypothesis of `frOfRepr_frToRepr_bytes` is satisfiable, and the conclusion holds of
    a real 32-byte string. -/
theorem frOfRepr_bytes_witness :
    ∃ (b : Bytes) (x : Fr 17), frOfRepr? (p := 17) b = some x ∧ frToRepr (p := 17) x = b := by
  refine ⟨frToRepr (p := 17) (5 : Fr 17), 5, ?_, ?_⟩
  · exact frOfRepr_frToRepr (by decide) 5
  · rfl

/-- The canonicity test inside `frOfRepr?` is what makes the conclusion true. Here is a
    32-byte string whose value is not below `p`: a decoder that drops the `< p` test still
    answers `some x` for the cast of that value, and the re-encoding of that `x` is not the
    string it read. So the round trip is a fact about a canonical decoder, not about any
    function of 32 bytes. -/
theorem frOfRepr_bytesRefutesNonCanonical :
    ∃ (b : Bytes) (x : Fr 17), b.size = 32 ∧ x = (bytesToNatLE b : Fr 17) ∧
      frToRepr (p := 17) x ≠ b := by
  refine ⟨natToBytesLE 17 32, 0, rfl, by decide, by decide⟩

/-- The width argument in `natToBytesLE (bytesToNatLE b) b.size = b` is the string's own
    size, not a nearby constant: at 31 bytes the same reader-emitter pair cannot reproduce
    a 32-byte string, so the `b.size = 32` test inside `frOfRepr?` is needed. -/
theorem frOfRepr_bytesRefutesWrongWidth :
    ∃ (b : Bytes), b.size = 32 ∧ natToBytesLE (bytesToNatLE b) 31 ≠ b := by
  refine ⟨natToBytesLE 256 32, natToBytesLowFirst_size _ _, ?_⟩
  intro h
  have h1 := congrArg ByteArray.size h
  have h2 : (natToBytesLE (bytesToNatLE (natToBytesLE 256 32)) 31).size = 31 :=
    natToBytesLowFirst_size _ _
  rw [h2, show ByteArray.size (natToBytesLE 256 32) = 32 from natToBytesLowFirst_size _ _] at h1
  exact absurd h1 (by decide)

/-- The decoder-first byte round trip computed on real reprs at `p = 17`, the two negative
    controls the theorems above state, and the equal-length hypothesis of
    `ofLowDigits_inj`. -/
def frReprBytesKats_ok : Bool :=
  let b := frToRepr (p := 17) (5 : Fr 17)
  (match frOfRepr? (p := 17) b with
   | some x => frToRepr (p := 17) x == b
   | none => false) &&
  (natToBytesLE (bytesToNatLE b) b.size == b) &&
  (b.size == 32) &&
  (let c := natToBytesLE 16 32;
    match frOfRepr? (p := 17) c with
    | some x => frToRepr (p := 17) x == c
    | none => false) &&
  (frOfRepr? (p := 17) (natToBytesLE 17 32) == none) &&
  (frToRepr (p := 17) (17 : Fr 17) != natToBytesLE 17 32) &&
  (natToBytesLE (bytesToNatLE (natToBytesLE 256 32)) 31 != natToBytesLE 256 32) &&
  (ofLowDigits 256 [0] == ofLowDigits 256 [0, 0])

#guard frReprBytesKats_ok
end Midfall.Assumptions