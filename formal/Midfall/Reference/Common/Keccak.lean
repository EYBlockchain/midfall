import VCVio.Algorithms.Keccak
import Midfall.Reference.Common.Bytes

/-!
# Midfall.Reference.Common.Keccak: Keccak-256 as the EVM computes it

## Purpose
An executable Keccak-256, the hash of the transcript the Rust verifier is built with
(`keccak-transcript`) and of the EVM's `keccak256`. Layer: Reference (shared helpers). Used by
`Midfall/Reference/Exec/Transcript.lean` (the default transcript hash) and
`Midfall/Reference/Exec/Native.lean` (`verifyNative` fixes it), and by the conformance runner.
The statements do not use it: they take the hash as a parameter `H`.

## Main definitions
* `keccak256`: Keccak-256 (rate 136, padding byte `0x01`, 32-byte digest) as a word; it is
  VCVio's pure-Lean `VCVio.Algorithms.Keccak.keccak256`, read as a big-endian word.
* `keccak256_kats`, `keccak256_kats_ok`: one known-answer vector (the empty input), as a
  Boolean.
* `asciiBytes`, `abiSelector`: the bytes of an ASCII string, and the first four bytes of its
  hash (a Solidity function or error selector).
* `abiSelectors_ok`: eight error signatures with their expected selectors, as a Boolean.

## Main statements
None (definitions and executable checks only).

## Proof strategy
Not applicable. The known answers are Booleans to evaluate, not kernel proofs: the kernel
cannot reduce Keccak-f[1600] in reasonable time, so `decide` on a digest fails.

## Assumptions
None in Lean. That this function is the Keccak of the Rust `sha3` crate and of the EVM is not
proved; it rests on VCVio's implementation and on the known answers above (SPEC §2.6, "Keccak
link").

## References
docs/SPEC.md §2.6 (Keccak link); docs/port-audit.md, review table "Common/" (`keccak256`, sha3
`Keccak256`, known answers only); `VCVio/Algorithms/Keccak.lean` in the VCVio package.
-/

namespace Midfall

/-- EVM `keccak256`: rate 136, pad 0x01, 32-byte digest. -/
def keccak256 (bs : Bytes) : H256 :=
  bytesToWordBE (VCVio.Algorithms.Keccak.keccak256 bs)

/-- Known-answer vectors for `keccak256`, as data to evaluate rather than kernel proofs:
    `decide` on a digest fails with "maximum recursion depth has been reached", because the
    kernel cannot reduce Keccak-f[1600] in reasonable time. Nothing in the tree evaluates
    them at present. -/
def keccak256_kats : List (Bytes × H256) :=
  [
    (Bytes.empty,
     0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470),
  ]

def keccak256_kats_ok : Bool :=
  keccak256_kats.all (fun (bs, want) => keccak256 bs == want)


/-- Bytes of an ASCII string (the ABI signature inputs are ASCII). -/
def asciiBytes (s : String) : Bytes :=
  s.toList.foldl (fun (acc : Bytes) (c : Char) =>
    ByteArray.push acc (Nat.toUInt8 c.toNat)) Bytes.empty

def abiSelector (s : String) : BitVec 32 :=
  BitVec.ofNat 32 ((keccak256 (asciiBytes s)).toNat / 2 ^ 224)

/-- Known-answer check on eight Solidity error signatures: `true` when `abiSelector` gives
    the listed selector for each. The expected selectors come from an earlier version of the
    generator's contract; neither the signatures nor the selectors appear in
    `proofs/solidity-verifier` at this commit, and nothing in the tree evaluates this
    Boolean at present. -/
def abiSelectors_ok : Bool :=
  [
    ("BadCalldataShape()", 0x1b99e37c),
    ("VkMismatch()", 0xa447d73e),
    ("NonCanonicalScalar()", 0x77530042),
    ("BadPointEncoding()", 0xf27905ec),
    ("PrecompileFailed()", 0x84e81692),
    ("ProofRejected()", 0xc3b0d8cd),
    ("QuotientProgramInvalid()", 0x3cc81b89),
    ("MemoryLayoutViolated()", 0xc9888d23),
  ].all (fun (sig, sel) => abiSelector sig == sel)

end Midfall
