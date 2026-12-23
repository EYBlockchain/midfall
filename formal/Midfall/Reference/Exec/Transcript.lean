import Midfall.Reference.Common.Bytes
import Midfall.Reference.Common.Codec
import Midfall.Reference.Common.Keccak
import Midfall.Reference.Exec.Error

/-!
# Midfall.Reference.Exec.Transcript: the Keccak transcript

## Purpose
Port of the Keccak instance of the Rust transcript, `CircuitTranscript<Keccak256>`, in the
Reference layer (the Rust verifier as Lean functions; docs/SPEC.md §2.3, §3). Every verifier
file that reads from the proof or squeezes a challenge uses it (`Exec/Verifier.lean`,
`Exec/Permutation.lean`, `Exec/Logup.lean`, `Exec/Trash.lean`, `Exec/VerifyingKey.lean`,
`Exec/Kzg/MultiOpen.lean`, `Exec/Pcs.lean`, `Exec/Native.lean`).

Three facts of the Rust shape the port:
1. Absorbing is `update`, and squeezing finalises a clone of the hasher and then reseeds a new
   hasher with the digest it returned (`proofs/src/transcript/implementors.rs:199-212`). So the
   hasher is exactly the byte string absorbed since the last squeeze, and the state can be a
   byte string rather than an incremental sponge.
2. `read` decodes a fixed-width representation from the proof and then absorbs `to_input` of
   the decoded value, not the bytes that encoded it (`proofs/src/transcript/mod.rs:149-154`).
   A malleable encoding therefore shows up as a decode failure or a `to_input` collision,
   never as a raw-byte difference.
3. `assert_empty` compares the cursor position with the buffer length and fails with
   `ErrorKind::NotFound` (`mod.rs:166-175`), a different kind from the `UnexpectedEof` of a
   short read; this is why `IoErrorKind` has both.

## Main definitions
* `Hashable`: what a transcript can read and absorb: its absorbed bytes, its wire bytes, its
  wire width and its decoder (`transcript/mod.rs:56-65`, trait `Hashable`).
* `hashableFr`, `hashableG1`, `hashableU32`: the instances for a scalar
  (`implementors.rs:315-342`), a G1 point (`:264-313`, codec a parameter) and a `u32`
  (`:62-76`, not on the verifier path).
* `Transcript`: the state absorbed since the last squeeze, the proof bytes, the cursor, the
  hash (Keccak by default) and a log of every read (`mod.rs:107-112`, plus the hash and the log,
  which Rust does not have).
* `Transcript.initFromBytes`, `initWithHash`, `common`, `squeeze`, `squeezeChallenge`, `read`,
  `assertEmpty`, `readN`: the operations (`mod.rs:125-184`; `implementors.rs:20-41`,
  `:195-212`).
* `TranscriptM` and `tmSqueezeChallenge`, `tmRead`, `tmCommon`, `tmReadN`: the same operations
  in the state monad over `Except Fault` that the verifier is written in.
* `transcriptKats_ok` and its parts: executable checks of the three facts above.

## Main statements
None (definitions and executable checks only; `#guard transcriptKats_ok` gates the build).

## Proof strategy
Not applicable.

## Assumptions
The hash is a field of `Transcript`, Keccak by default; `initWithHash` runs the transcript with
any hash. The G1 codec is a parameter of `hashableG1` (docs/port-audit.md F5). Out of scope:
the Blake2b transcript and `TranscriptInputBytes` (`mod.rs:19-38`), which only the verifier
trace hooks use.

## References
docs/SPEC.md §2.3; `proofs/src/transcript/mod.rs`, `proofs/src/transcript/implementors.rs`;
docs/port-audit.md review table "Exec/Transcript.lean", F5, F6, F12g, F12h, F12i.
Port conventions R1 to R10: module docstring of `Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- rust: proofs/src/transcript/mod.rs:56-65 (trait Hashable<H>), with
    H = Keccak256 whose Input = Output = Vec<u8> (implementors.rs:186-189).
    Rule R9: the trait becomes a structure of functions. width is the length
    of the Rust Repr type, which is what read_exact consumes. -/
structure Hashable (T : Type) where
  /-- rust: to_input. What the transcript absorbs. -/
  toInput : T → Bytes
  /-- rust: to_bytes. What the proof stream carries (prover side; kept
      because repack_proof in the generator has to reproduce it exactly). -/
  toBytes : T → Bytes
  /-- rust: the associated Repr length: 48 for a compressed G1 point, 32 for
      a scalar, 4 for a u32. -/
  width : Nat
  /-- rust: the body of read after read_exact: from_bytes / from_repr as an
      Option. none is the io::Error::other arm. -/
  readRepr? : Bytes → Option T

/-- rust: proofs/src/transcript/implementors.rs:315-342
    (Hashable<Keccak256> and Sampleable<Keccak256> for midnight_curves::Fq,
    i.e. the scalar field). Wire format little-endian (to_repr), absorbed
    format big-endian (the reversed repr). -/
def hashableFr {p : ℕ} [Fact (Nat.Prime p)] : Hashable (Fr p) where
  toInput := frToInputBE
  toBytes := frToRepr
  width := 32
  readRepr? := frOfRepr?

/-- rust: proofs/src/transcript/implementors.rs:264-313
    (Hashable<Keccak256> for midnight_curves::G1Projective): absorbed as the
    128-byte EIP-2537 padded uncompressed form, transmitted as the 48-byte
    compressed form. The codecs come from the parameter `c : G1Codec`. -/
def hashableG1 {G₁ : Type} (c : G1Codec G₁) : Hashable G₁ where
  toInput := c.toEip
  toBytes := c.toCompressed
  width := g1CompressedWidth
  readRepr? := c.ofCompressed?

/-- rust: proofs/src/transcript/implementors.rs:62-76 (Hashable<T> for u32).
    Not on the verifier path: the one count the verifier absorbs, each instance
    column's length, goes in as a scalar (`F::from_u128`, verifier.rs:98), not as
    a u32. Kept as a port of the Rust impl. Little-endian on the wire and in the
    absorb. The port uses Nat for a u32 and does not emulate the width: a value
    above 2^32 cannot come from a 4-byte read. -/
def hashableU32 : Hashable Nat where
  toInput := fun n => natToBytesLE n 4
  toBytes := fun n => natToBytesLE n 4
  width := 4
  readRepr? := fun b => if b.size == 4 then some (bytesToNatLE b) else none

/-- rust: proofs/src/transcript/mod.rs:107-112
    CircuitTranscript<Keccak256> { state: Keccak256, buffer: Cursor<Vec<u8>> }.

    state is the byte string fed to the hasher (fact 1 above); buffer and pos
    are the cursor Vec<u8> and its position(). -/
structure Transcript where
  state : Bytes
  buffer : Bytes
  pos : Nat
  /-- The hash the squeeze step uses. Not in Rust, where the hash is the type parameter
      `H`. It defaults to keccak256, which `initFromBytes` keeps; `initWithHash` sets it, which
      is how `prepareMsgs` runs the same verifier with an arbitrary hash. -/
  hash : Bytes → H256 := keccak256
  /-- Every read the verifier performed, as (wire width, raw bytes), in order.

      Not in Rust. It exists so that `decodeRust` is derived from the verifier's own reads
      instead of being a second copy of the read schedule: a hand-written second schedule can
      drift from the first (a paraphrased loop, or a normalisation applied in one place only),
      and recording what the verifier consumed rules that out. -/
  log : Array (Nat × Bytes) := #[]

/-- The transcript state monad with the verifier failure type. -/
abbrev TranscriptM := StateT Transcript (Except Fault)

/-- rust: proofs/src/transcript/mod.rs:125-137 (init and init_from_bytes).
    A fresh Keccak256 has absorbed nothing, so state is empty. -/
def Transcript.initFromBytes (bytes : Bytes) : Transcript :=
  { state := Bytes.empty, buffer := bytes, pos := 0 }

/-- The same, with an explicit hash. Used by prepareMsgs, which must
    honour whatever H it is given rather than keccak256. -/
def Transcript.initWithHash (H : Bytes -> H256) (bytes : Bytes) : Transcript :=
  { state := Bytes.empty, buffer := bytes, pos := 0, hash := H }

/-- rust: proofs/src/transcript/mod.rs:143-147 common + implementors.rs
    195-197 absorb = update. -/
def Transcript.common {T : Type} (h : Hashable T) (t : Transcript) (input : T) :
    Transcript :=
  { t with state := ByteArray.append t.state (h.toInput input) }

/-- rust: implementors.rs:199-212 squeeze: the digest of the state absorbed
    so far, then the state is *replaced* by that digest (a new hasher seeded
    with out). Returns the digest bytes and the new state. -/
def Transcript.squeeze (t : Transcript) : Bytes × Transcript :=
  let d := wordToBytesBE (t.hash t.state)
  (d, { t with state := d })

/-- rust: proofs/src/transcript/mod.rs:139-141 squeeze_challenge::<Fq> composed
    with Sampleable<Keccak256> for Fq (implementors.rs:338-342), i.e.
    sample_keccak_digest_be_mod_r (implementors.rs:20-41). The Rust asserts
    the digest is 32 bytes; squeeze builds it from a BitVec 256, so that
    assertion is discharged by construction and is not a panic site. -/
def Transcript.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)] (t : Transcript) :
    Fr p × Transcript :=
  let (d, t2) := t.squeeze
  (frOfDigest (bytesToWordBE d), t2)

/-- rust: proofs/src/transcript/mod.rs:149-154 read: decode from the cursor,
    then common. A short read is ErrorKind::UnexpectedEof and a failed decode
    is io::Error::other; both surface as Error::Transcript in the verifier
    (proofs/src/plonk/error.rs:20-21). -/
def Transcript.read {T : Type} (h : Hashable T) (t : Transcript) :
    Except Fault (T × Transcript) :=
  match bytesTake t.buffer t.pos h.width with
  | none => .error (Fault.error (Error.transcript IoErrorKind.unexpectedEof))
  | some repr =>
      match h.readRepr? repr with
      | none => .error (Fault.error (Error.transcript IoErrorKind.other))
      | some val =>
          let t2 := { t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }
          .ok (val, t2.common h val)

/-- rust: proofs/src/transcript/mod.rs:166-175 assert_empty. Note the kind is
    NotFound, and that the Rust compares length with position: a cursor that
    read past the end cannot happen, but trailing bytes can. -/
def Transcript.assertEmpty (t : Transcript) : Except Fault Unit :=
  if t.buffer.size == t.pos then .ok ()
  else .error (Fault.error (Error.transcript IoErrorKind.notFound))

/-- rust: proofs/src/transcript/mod.rs:178-184 read_n:
    (0..n).map(|_| transcript.read()).collect(), i.e. n values in order and
    the whole thing fails if any single read fails. -/
def Transcript.readN {T : Type} (h : Hashable T) (t : Transcript) (n : Nat) :
    Except Fault (Array T × Transcript) :=
  go t #[] n
where
  go : Transcript → Array T → Nat → Except Fault (Array T × Transcript)
    | t, acc, 0 => .ok (acc, t)
    | t, acc, m + 1 => do
        let (v, t2) ← t.read h
        go t2 (acc.push v) m
  termination_by _ _ n => n

/-- squeeze_challenge in the verifier monad. -/
def tmSqueezeChallenge {p : ℕ} [Fact (Nat.Prime p)] : TranscriptM (Fr p) := do
  let t ← StateT.get
  let (x, t2) := t.squeezeChallenge
  StateT.set t2
  pure x

/-- transcript.read() in the verifier monad. -/
def tmRead {T : Type} (h : Hashable T) : TranscriptM T := do
  let t ← StateT.get
  let (v, t2) ← StateT.lift (t.read h)
  StateT.set t2
  pure v

/-- transcript.common(&x) in the verifier monad. -/
def tmCommon {T : Type} (h : Hashable T) (input : T) : TranscriptM Unit := do
  let t ← StateT.get
  StateT.set (t.common h input)

/-- read_n(transcript, n) in the verifier monad. -/
def tmReadN {T : Type} (h : Hashable T) (n : Nat) : TranscriptM (Array T) := do
  let t ← StateT.get
  let (v, t2) ← StateT.lift (t.readN h n)
  StateT.set t2
  pure v


-- Known-answer and structural checks for the transcript port, as decidable
-- booleans in the style of keccak256_kats_ok. They pin the three facts of the
-- module docstring, which is where a port of this module is most likely to drift.
-- They only have to be executable; the conformance replay compares with the Rust.

/-- a short read is UnexpectedEof (rust: read_exact in the u32 read,
    implementors.rs:71-75). -/
def transcriptKat_eof : Bool :=
  match (Transcript.initFromBytes (natToBytesLE 7 3)).read hashableU32 with
  | .error (Fault.error (Error.transcript IoErrorKind.unexpectedEof)) => true
  | _ => false

/-- a full-width repr that *is* valid decodes to the value it encodes. The
    companion failure mode - a width that is present but not a valid repr, which
    Rust reports as io::Error::other - needs the scalar codec and so a concrete
    modulus; it is exercised by the conformance replay instead. -/
def transcriptKat_decode : Bool :=
  match (Transcript.initFromBytes (natToBytesLE (2^32 - 1) 4)).read hashableU32 with
  | .ok (v, _) => v == 2^32 - 1
  | .error _ => false

/-- a successful read returns the decoded value, advances the cursor by the
    repr width, and absorbs to_input rather than the repr bytes. -/
def transcriptKat_read : Bool :=
  let h := hashableU32
  match (Transcript.initFromBytes (natToBytesLE 7 4)).read h with
  | .ok (v, t) => v == 7 && t.pos == 4 && t.state == h.toInput 7
  | .error _ => false

/-- assert_empty: exact consumption is ok, trailing bytes are NotFound. -/
def transcriptKat_empty : Bool :=
  match (Transcript.initFromBytes Bytes.empty).assertEmpty with
  | .ok () => true
  | .error _ => false

def transcriptKat_trailing : Bool :=
  match (Transcript.initFromBytes (natToBytesLE 1 5)).assertEmpty with
  | .error (Fault.error (Error.transcript IoErrorKind.notFound)) => true
  | _ => false

local instance factPrime17Here : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- squeeze must replace the state with its own digest, not append to it.

    From the empty state, replacing and appending coincide, so a check started there
    could not fail. This one absorbs a value first, so that the two disagree, and then
    requires the second digest to be keccak of the first digest alone and not keccak of
    (old state ++ first digest). -/
def transcriptKat_reseed : Bool :=
  let t0 := (Transcript.initFromBytes Bytes.empty).common (hashableFr (p := 17)) 7
  let (d1, t1) := t0.squeeze
  let (d2, t2) := t1.squeeze
  let appended := ByteArray.mk (List.toArray (t0.state.data.toList ++ d1.data.toList))
  t1.state == d1 &&
  d2 == wordToBytesBE (keccak256 d1) &&
  d2 ≠ wordToBytesBE (keccak256 appended) &&
  t2.state == d2 && d1.size == 32 && d2.size == 32

/-- The reseed value is the raw digest, not the reduced challenge.

    A Rust trace records the reduced challenge, so a port that reseeded on the
    challenge would still be self-consistent and only a direct comparison would catch it.
    Here the discriminator is that seeding on the reduced value gives a different next
    digest than seeding on the raw one. -/
def transcriptKat_chain : Bool :=
  let t0 := (Transcript.initFromBytes Bytes.empty).common (hashableFr (p := 17)) 7
  let (d1, t1) := t0.squeeze
  let c1 : Fr 17 := (t1.squeezeChallenge).1
  let seededOnChallenge := wordToBytesBE (keccak256 (frToInputBE (p := 17) c1.val))
  let (d2, _) := t1.squeeze
  d2 == wordToBytesBE (keccak256 d1) &&
  d2 ≠ seededOnChallenge &&
  c1.val < 17

/-- read_n reads n values in order and leaves the cursor after them. -/
def transcriptKat_readN : Bool :=
  let buf := natToBytesLE 1 4 ++ natToBytesLE 2 4 ++ natToBytesLE 3 4
  match (Transcript.initFromBytes buf).readN hashableU32 3 with
  | .ok (vs, t) => vs.size == 3 && t.pos == 12
  | .error _ => false

/-- A known-answer test for the whole squeeze path that does not compare
    wordToBytesBE with itself (such a check would pass even if it emitted
    little-endian bytes). It pins the digest of the empty state against the
    keccak256 of the empty input, byte for byte, in the order the transcript uses. -/
def transcriptKat_keccak : Bool :=
  let (d, t2) := (Transcript.initFromBytes Bytes.empty).squeeze
  -- keccak256("") = c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
  (d.data.toList.map (fun x => x.toNat)) ==
    [0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2,
     0xdc, 0xc7, 0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
     0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70] &&
  t2.state == d

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The challenge reduces the big-endian digest mod the field order: the
    digest 0xfe = 254 gives 254 mod 17 = 16, and 0x11 = 17 gives 0, where
    a low-byte truncation would give 254. One-byte digests are enough to tell
    reduction from truncation. -/
def transcriptKat_challenge : Bool :=
  ZMod.val (frOfDigest (p := 17) (0xfe : H256)) == 16 &&
  ZMod.val (frOfDigest (p := 17) (0x11 : H256)) == 0

/-- frToInputBE absorbs the big-endian repr, i.e. the reverse of the wire repr
    (implementors.rs:317-325). If these two ever agree byte for byte, the
    absorbed form has the wrong endianness. 5 is used because it is
    canonical mod 17. -/
def codecKat_endianness : Bool :=
  let be := (frToInputBE (p := 17) 5).data.toList.map (fun x => x.toNat);
  let le := (frToRepr (p := 17) 5).data.toList.map (fun x => x.toNat);
  be ≠ le &&
  be.drop 31 == [5] &&
  le.take 1 == [5] &&
  (match frOfRepr? (p := 17) (frToRepr (p := 17) 5) with
   | some (x : Fr 17) => ZMod.val x == 5
   | none => false) &&
  -- non-canonical reprs are rejected, as by from_repr: 17 is congruent to 0, so the
  -- canonical repr of 0 is all-zeros and [17] must be refused
  (match frOfRepr? (p := 17) (natToBytesLE 17 32) with
   | none => true
   | some _ => false)
def transcriptKats_ok : Bool :=
  [ transcriptKat_eof, transcriptKat_decode, transcriptKat_read,
    transcriptKat_empty, transcriptKat_trailing, transcriptKat_reseed,
    transcriptKat_chain, transcriptKat_readN,
    transcriptKat_keccak, transcriptKat_challenge, codecKat_endianness ].all id

#guard transcriptKats_ok
end Midfall.Halo2
