import Midfall.Reference.Common.Bytes
import Midfall.Reference.Common.Word

/-!
# Midfall.Reference.Calldata.Layout: the Rust generator's proof-calldata layout types

## Purpose
The data types and constants of the Rust generator's proof-calldata layout, and its
`encode_calldata`, as the calldata codec (`Midfall/Reference/Calldata/Codec.lean`) needs them.
Layer: Reference (the calldata side, not the verifier). Imported by `Calldata/Codec.lean`, which
`Midfall/Reference/Verdict.lean` imports for `Reference.repack`; `Midfall/Spec/Exclusions.lean`
and `Midfall/Spec/Supported.lean` use a few of the names.

The declarations were copied from the earlier project's generator port (branch
`formal/baseline`, commit `7730c420`, `Midfall/Generator/{Layout,Api,Encoding,Abi,
Quotient/VmTypes,Evm,Calldata}.lean`; docs/reference-port-inventory.md) rather than importing
it, which would bring in about 17,000 lines of the old generator. Only the declarations the
codec uses are here, and the namespace stays `Midfall.Generator` so that `Codec.lean` compiles
unchanged. The types are data only: the functions that build a layout from a circuit
(`ProofCalldataLayout::from_protocol`, `ProtocolPlan`) are not here; they belong to the new
generator (docs/PLAN.md §5.2).

## Main definitions
* Constants: `wordBytes` (32), `g1WordsCount` (4), `g1Bytes` (128), `g1CompressedBytes` (48),
  `abiSelectorBytes`, `abiVerifyProofHeadWords`, `abiVerifyProofHeadBytes`,
  `abiVerifyProofProofCptr` (`0x64`, where the proof bytes start in the calldata).
* `ProofSection`, `ProofLookupCommitmentsLayout`, `ProofCalldataLayout`: the calldata map of
  the proof argument, and its counting functions (`nonQuotientG1Count`, `commitmentG1Count`,
  `totalG1Count`, `commitmentReadGroups`).
* `RepackedProofLayoutPlan`: the repacker's plan (G1 groups, then the evaluation scalars, the
  point-set scalars and the two trailing points) and its two lengths, compressed and padded.
* `RepackError`, `GeneratorError`: the Rust error enums.
* `fnSigVerifyProof`, `encodeCalldata`: the `verifyProof(bytes,uint256[])` selector and the
  calldata encoder (selector, ABI head, proof, public inputs).
* Byte helpers: `bytesFromNats`, `bytesToNats`, `toU256BeBytes`, `bytesReverse`,
  `hexEncodeLower`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. Rust's `usize` arithmetic is read as `Nat` arithmetic; the docstrings of
`ProofSection.new`, `ProofSection.end` and `RepackedProofLayoutPlan.compressedLen` say why no
reachable value wraps.

## References
docs/SPEC.md §2.3 (the second pass on `repack`); docs/port-audit.md, second pass ("Which Rust
function `repack` models", finding G4). Rust at the pin:
`proofs/solidity-verifier/src/lowering/layout/mod.rs:17-54` and `:190-205` (constants),
`src/lowering/abi/proof.rs:13-90` and `:247-292` (the layout),
`src/lowering/quotient_numerator/vm/mod.rs:163-206` (the plan), `src/api.rs:503-597` and
`:646-651` (errors), `src/evm.rs:14-39` (`encode_calldata`),
`src/lowering/encoding/mod.rs:898-904` (`to_u256_be_bytes`).
-/

namespace Midfall.Generator
open Midfall

/-- rust: `proofs/solidity-verifier/src/lowering/layout/mod.rs:17`
    (`const WORD_BYTES: usize = 0x20`). -/
def wordBytes : Nat := 0x20

/-- rust: `lowering/layout/mod.rs:43` (`const G1_WORDS: usize = 4`). The name `g1Words` was
    taken in the earlier port by a function, so the constant is `g1WordsCount`. -/
def g1WordsCount : Nat := 4

/-- rust: `lowering/layout/mod.rs:49` (`const G1_BYTES`). -/
def g1Bytes : Nat := g1WordsCount * wordBytes

/-- rust: `lowering/layout/mod.rs:54` (`G1_COMPRESSED_BYTES: usize = 48`). -/
def g1CompressedBytes : Nat := 48

/-- A byte list as the Rust's [u8; N] / &[u8]. -/
def bytesFromNats (bs : List Nat) : Bytes :=
  ByteArray.mk (bs.map fun b => Nat.toUInt8 b).toArray

/-- The bytes of a byte array as a list of naturals. -/
def bytesToNats (bs : Bytes) : List Nat := bs.data.toList.map UInt8.toNat

/-- rust: `lowering/encoding/mod.rs:898-904` (`to_u256_be_bytes`). The Rust is generic over `T`
    with `U256: UintTryFrom<T>`; its call sites in `evm.rs:31-36` pass `usize` values and
    `U256` values (the public inputs, through `fe_to_u256`). For each of those the conversion
    is exact and cannot fail, so the port takes a `Nat`. A `Nat` at or above 2^256 has no Rust
    counterpart (`U256::from` would panic), and `natToBytesBE` keeps the low 32 bytes rather
    than faulting. -/
def toU256BeBytes (value : Nat) : List Nat := bytesToNats (natToBytesBE value 32)

/-- rust: `lowering/layout/mod.rs:192` (`abi::SELECTOR_BYTES`). -/
def abiSelectorBytes : Nat := 0x04

/-- rust: `lowering/layout/mod.rs:195` (`abi::VERIFY_PROOF_HEAD_WORDS`). -/
def abiVerifyProofHeadWords : Nat := 2

/-- rust: `lowering/layout/mod.rs:197` (`abi::VERIFY_PROOF_HEAD_BYTES`). -/
def abiVerifyProofHeadBytes : Nat := abiVerifyProofHeadWords * wordBytes

/-- rust: `lowering/layout/mod.rs:200-201` (`abi::VERIFY_PROOF_PROOF_CPTR`): selector, two head
    words, the proof length word. The Rust test at `lowering/layout/mod.rs:621` pins the value
    at `0x64`. -/
def abiVerifyProofProofCptr : Nat :=
  abiSelectorBytes + abiVerifyProofHeadBytes + wordBytes

/-- rust: `proofs/solidity-verifier/src/lowering/abi/proof.rs:13-23` (`struct ProofSection`).
    Four `usize` fields in declaration order. -/
structure ProofSection where
  /-- rust: proof.rs:16 (start: usize) - start byte offset in verifier calldata. -/
  start : Nat
  /-- rust: proof.rs:18 (item_count: usize) - homogeneous item count. -/
  itemCount : Nat
  /-- rust: proof.rs:20 (item_bytes: usize) - byte length of one item. -/
  itemBytes : Nat
  /-- rust: proof.rs:22 (byte_len: usize) - total byte length, derived by `new` and never
      recomputed. A hand-built `ProofSection` can therefore disagree with its own fields. -/
  byteLen : Nat
  deriving BEq

/-- The `#[derive(Default)]` of `proof.rs:13`: four zeros, an empty section at 0. -/
def proofSectionDefault : ProofSection :=
  { start := 0, itemCount := 0, itemBytes := 0, byteLen := 0 }

/-- rust: `proof.rs:26-33` (`ProofSection::new`, private).
    `item_count * item_bytes` is a `usize` multiplication, which wraps in a release build. It
    cannot wrap here: `item_bytes` is always `G1_BYTES` (0x80) or `WORD_BYTES` (0x20) at the
    call sites (`proof.rs:103`, `:131`, `:218`, `:222`), so wrapping needs
    `item_count >= 2^59`, a proof of half an exabyte. In a debug build the same multiplication
    panics instead of wrapping, so the two Rust profiles agree on every reachable value, and
    the `Nat` reading differs from neither. -/
def ProofSection.new (start itemCount itemBytes : Nat) : ProofSection :=
  { start := start
    itemCount := itemCount
    itemBytes := itemBytes
    byteLen := itemCount * itemBytes }

/-- rust: `proof.rs:36-39` (`ProofSection::end`), the exclusive end offset. The same note as
    `ProofSection.new`: `start + byte_len` wraps only for offsets past 2^64. -/
def ProofSection.end (self : ProofSection) : Nat := self.start + self.byteLen

/-- rust: `proof.rs:42-51` (`struct ProofLookupCommitmentsLayout`); field order preserved. -/
structure ProofLookupCommitmentsLayout where
  /-- rust: proof.rs:46 (lookup: usize) - lookup argument index. -/
  lookup : Nat
  /-- rust: proof.rs:48 (helpers: ProofSection) - chunk helper commitments. -/
  helpers : ProofSection
  /-- rust: proof.rs:50 (accumulator: ProofSection) - the LogUp accumulator. -/
  accumulator : ProofSection
  deriving BEq

/-- The `#[derive(Default)]` of `proof.rs:43`: the index 0 and two default sections. -/
def proofLookupCommitmentsLayoutDefault : ProofLookupCommitmentsLayout :=
  { lookup := 0, helpers := proofSectionDefault, accumulator := proofSectionDefault }

/-- rust: `proof.rs:53-90` (`struct ProofCalldataLayout`). All seventeen fields in source
    order: the eleven sections first and the six plain offsets after them, which is the Rust's
    grouping rather than a numeric one. -/
structure ProofCalldataLayout where
  /-- rust: proof.rs:57 (proof_cptr: usize) - first proof payload byte. -/
  proofCptr : Nat
  /-- rust: proof.rs:59 (advice_phases: Vec<ProofSection>) - advice grouped by phase. -/
  advicePhases : List ProofSection
  /-- rust: proof.rs:61 (lookup_multiplicities: ProofSection) -/
  lookupMultiplicities : ProofSection
  /-- rust: proof.rs:63 (permutation_products: ProofSection) -/
  permutationProducts : ProofSection
  /-- rust: proof.rs:65 (lookups: Vec<ProofLookupCommitmentsLayout>) -/
  lookups : List ProofLookupCommitmentsLayout
  /-- rust: proof.rs:67 (trash: ProofSection) -/
  trash : ProofSection
  /-- rust: proof.rs:69 (quotient_limbs: ProofSection) -/
  quotientLimbs : ProofSection
  /-- rust: proof.rs:71 (evals: ProofSection) - main scalar evaluation block. -/
  evals : ProofSection
  /-- rust: proof.rs:73 (f_com: ProofSection) - the KZG f_com commitment. -/
  fCom : ProofSection
  /-- rust: proof.rs:75 (q_evals: ProofSection) - KZG point-set evaluation scalars. -/
  qEvals : ProofSection
  /-- rust: proof.rs:77 (pi: ProofSection) - the KZG proof commitment. -/
  pi : ProofSection
  /-- rust: proof.rs:79 (quotient_comm_cptr: usize) -/
  quotientCommCptr : Nat
  /-- rust: proof.rs:81 (eval_cptr: usize) -/
  evalCptr : Nat
  /-- rust: proof.rs:83 (w_cptr: usize) -/
  wCptr : Nat
  /-- rust: proof.rs:85 (q_eval_cptr: usize) -/
  qEvalCptr : Nat
  /-- rust: proof.rs:87 (proof_end: usize) - end byte offset, exclusive. -/
  proofEnd : Nat
  /-- rust: proof.rs:89 (proof_len: usize) - payload byte length. `proof.rs:243` computes it
      as `proof_end - proof_cptr`, a `usize` subtraction. It cannot underflow in Rust: every
      section's `byte_len` is non-negative and every cursor advance (`proof.rs:113`, `:132`,
      `:219`, `:223`) sets the cursor to a section end, the old cursor plus a `byte_len`, so
      `proof_end >= proof_cptr`. -/
  proofLen : Nat
  deriving BEq

/-- The `#[derive(Default)]` of `proof.rs:54`: every `usize` 0, every section
    `proofSectionDefault`, and the two `Vec` fields empty. -/
def proofCalldataLayoutDefault : ProofCalldataLayout :=
  { proofCptr := 0
    advicePhases := []
    lookupMultiplicities := proofSectionDefault
    permutationProducts := proofSectionDefault
    lookups := []
    trash := proofSectionDefault
    quotientLimbs := proofSectionDefault
    evals := proofSectionDefault
    fCom := proofSectionDefault
    qEvals := proofSectionDefault
    pi := proofSectionDefault
    quotientCommCptr := 0
    evalCptr := 0
    wCptr := 0
    qEvalCptr := 0
    proofEnd := 0
    proofLen := 0 }

/-- rust: `proof.rs:247-258` (`ProofCalldataLayout::non_quotient_g1_count`). Five terms, the
    first and fourth of which are sums over a `Vec`; a `Nat` fold is the same function. -/
def ProofCalldataLayout.nonQuotientG1Count (self : ProofCalldataLayout) : Nat :=
  let adviceSum := (self.advicePhases.map fun sect => sect.itemCount).foldl (fun a b => a + b) 0
  let lookupSum := (self.lookups.map fun lookup =>
    lookup.helpers.itemCount + lookup.accumulator.itemCount).foldl (fun a b => a + b) 0
  adviceSum + self.lookupMultiplicities.itemCount + self.permutationProducts.itemCount
    + lookupSum + self.trash.itemCount

/-- rust: `proof.rs:260-263` (`ProofCalldataLayout::commitment_g1_count`): the
    transcript-facing count, non-quotient plus the quotient limbs. -/
def ProofCalldataLayout.commitmentG1Count (self : ProofCalldataLayout) : Nat :=
  self.nonQuotientG1Count + self.quotientLimbs.itemCount

/-- rust: `proof.rs:265-268` (`ProofCalldataLayout::total_g1_count`): the Solidity-facing
    payload count, the transcript commitments plus `f_com` and `pi`. `f_com` and `pi` are
    counted by `item_count` and not as 1, so a hand-built layout with a two-item `f_com`
    counts two; the Rust reads the field, and so does this. -/
def ProofCalldataLayout.totalG1Count (self : ProofCalldataLayout) : Nat :=
  self.commitmentG1Count + self.fCom.itemCount + self.pi.itemCount

/-- rust: `proof.rs:270-292` (`ProofCalldataLayout::commitment_read_groups`). The group sizes in
    the exact read and repack order.

    This is not the same function as `ProtocolPlan::commitment_read_groups`
    (`lowering/protocol/mod.rs:638-661`), and nothing in the Rust asserts that they agree. That
    one reads the protocol's counts with two `if`s; this one reads the layout's `item_count`s
    and filters a two-element array. They agree because `from_protocol` copies each count into
    the section it reserves, so they can disagree on a layout not produced by `from_protocol`
    (`proofCalldataLayoutDefault`, or a structure update).

    The iterator chain is mirrored exactly: advice phases filtered for non-zero, then the
    two-element array filtered for non-zero, then a `flat_map` with no filter (so a zero-chunk
    lookup contributes `[0, 1]`, not nothing), then `then_some` for trash, then `once` for the
    quotient limbs.

    The Rust test `proof_layout_handles_zero_lookup_and_trash` (`proof.rs:451-460`) uses the
    shape `vec![0, 4] / vec![] / 0 / 0 / 1`. It pins the advice-phase filter, the
    multiplicity and permutation filter and the trash filter, but its quotient count is 1, so
    it does not pin the unconditional quotient push. -/
def ProofCalldataLayout.commitmentReadGroups (self : ProofCalldataLayout) : List Nat :=
  let groups0 := (self.advicePhases.map fun sect => sect.itemCount).filter fun count => count != 0
  let pair := [self.lookupMultiplicities.itemCount, self.permutationProducts.itemCount]
  let groups1 := groups0 ++ pair.filter (fun count => count != 0)
  let perLookup := self.lookups.flatMap fun lookup =>
    [lookup.helpers.itemCount, lookup.accumulator.itemCount]
  let groups2 := groups1 ++ perLookup
  let groups3 := if self.trash.itemCount != 0 then groups2 ++ [self.trash.itemCount] else groups2
  groups3 ++ [self.quotientLimbs.itemCount]

/-- rust: `proofs/solidity-verifier/src/lowering/quotient_numerator/vm/mod.rs:163-171`
    (`struct RepackedProofLayoutPlan`). -/
structure RepackedProofLayoutPlan where
  /-- rust: vm/mod.rs:165-166 (`g1_groups: Vec<usize>`) - "Counts of compressed G1
      commitments read before scalar evaluations." -/
  g1Groups : List Nat
  /-- rust: vm/mod.rs:167-168 (`num_evals: usize`) - "Number of ordinary evaluation
      scalars." -/
  numEvals : Nat
  /-- rust: vm/mod.rs:169-170 (`num_point_sets: usize`) - "Number of quotient-opening
      point-set scalars." -/
  numPointSets : Nat
  deriving BEq

/-- rust: vm/mod.rs:174-183 (`RepackedProofLayoutPlan::from_proof_layout`).
    "Build a proof repacking plan from the typed Solidity calldata layout." -/
def RepackedProofLayoutPlan.fromProofLayout (layout : ProofCalldataLayout) :
    RepackedProofLayoutPlan :=
  { g1Groups := layout.commitmentReadGroups
    numEvals := layout.evals.itemCount
    numPointSets := layout.qEvals.itemCount }

/-- rust: vm/mod.rs:185-188 (`prefix_g1_count`). "Number of compressed G1 points before the
    scalar eval block." `iter().sum()` over a `Vec<usize>` is an order-independent fold, so
    `List.foldl` is exact. -/
def RepackedProofLayoutPlan.prefixG1Count (self : RepackedProofLayoutPlan) : Nat :=
  self.g1Groups.foldl (fun acc n => acc + n) 0

/-- rust: vm/mod.rs:190-197 (`compressed_len`). "Native compressed proof byte length expected
    by the repacker." Five terms: prefix G1s, the eval block, one trailing G1, the point-set
    block, one more trailing G1. The Rust's `usize` addition wraps in a release build; 2^64
    proof bytes are not reachable, so no wrapping is modelled. -/
def RepackedProofLayoutPlan.compressedLen (self : RepackedProofLayoutPlan) : Nat :=
  self.prefixG1Count * g1CompressedBytes + self.numEvals * wordBytes
    + g1CompressedBytes + self.numPointSets * wordBytes + g1CompressedBytes

/-- rust: vm/mod.rs:199-206 (`repacked_len`). "Solidity-facing EIP-2537-padded proof byte
    length after repacking." The only difference from `compressedLen` is the G1 width:
    `G1_BYTES` (128, the EIP-2537 padded form) against `G1_COMPRESSED_BYTES` (48). -/
def RepackedProofLayoutPlan.repackedLen (self : RepackedProofLayoutPlan) : Nat :=
  self.prefixG1Count * g1Bytes + self.numEvals * wordBytes
    + g1Bytes + self.numPointSets * wordBytes + g1Bytes

/-- rust: `proofs/solidity-verifier/src/api.rs:503-526` (`enum RepackError`). Variant and
    field order preserved. The pinned Rust has two variants; a third that the earlier port
    carried (`nonCanonicalScalar`, from an older generator) is gone (audit finding G4). -/
inductive RepackError
  /-- rust: api.rs:506-518 (LengthMismatch) - the native compressed proof does not
      match the generated proof schema. -/
  | lengthMismatch (expected actual prefixG1 numEvals numPointSets : Nat)
  /-- rust: api.rs:519-525 (InvalidCompressedG1) - one compressed G1 commitment
      failed host-side decompression. bytes_hex is Rust String, already hexed by
      the caller: the Display impl only splices it after a literal 0x. -/
  | invalidCompressedG1 (offset : Nat) (bytesHex : String)
  deriving BEq

/-- rust: `api.rs:553-597` (`enum GeneratorError`). Variant and field order preserved. The
    four fields of `UnsupportedInstanceColumnShape` carry no doc comment in the Rust and none
    here.

    The rotation of `RotatedInstanceQuery` is a Rust `i32` (`rotation.0`, from a `Rotation` at
    `proofs/solidity-verifier/src/builder/api.rs:57-65`), so it is `Int` and not `Nat`: a
    rotation of -1 must print as -1. -/
inductive GeneratorError
  /-- rust: api.rs:558-560 (NoAdviceColumns) - a verifier with no advice commitments
      has no proof commitment phase to bind into the transcript. -/
  | noAdviceColumns
  /-- rust: api.rs:561-569 (UnsupportedInstanceColumnShape) - the generated
      transcript and instance-evaluation path supports exactly one committed and
      one non-committed instance column. -/
  | unsupportedInstanceColumnShape
      (total committed expectedCommitted expectedNonCommitted : Nat)
  /-- rust: api.rs:570-572 (RotatedInstanceQuery) - instance columns are read as
      direct public inputs and Lagrange-interpolated only at the current row. -/
  | rotatedInstanceQuery (column : Nat) (rotation : Int)
  /-- rust: api.rs:573-582 (UnsupportedAccumulatorEncoding) - the optional public
      accumulator pairing batch supports only the Midnight BLS12-381 public-input
      encoding used by the IVC decider fixtures. `reason` is a Rust `&'static str`. -/
  | unsupportedAccumulatorEncoding
      (offset numLimbs numLimbBits numInstances : Nat) (reason : String)
  /-- rust: api.rs:583-589 (Planning) - internal render/layout planning failed before
      Solidity was emitted. -/
  | planning (stage message : String)
  /-- rust: api.rs:590-594 (Render) - formatting the Askama model into a Solidity
      string failed. -/
  | render (artifact : String)
  /-- rust: api.rs:595-596 (Repack(RepackError)) - a tuple variant; the field is named
      err after the binding of the From impl at api.rs:648, because Lean needs a name. -/
  | repack (err : RepackError)
  deriving BEq

/-- rust: `api.rs:646-651` (`impl From<RepackError> for GeneratorError`). `From::from` has no
    name of its own, so inside the `GeneratorError` namespace this is `fromRepackError`. -/
def GeneratorError.fromRepackError (err : RepackError) : GeneratorError :=
  GeneratorError.repack err

/-- rust: `proofs/solidity-verifier/src/evm.rs:14-15` (`pub const FN_SIG_VERIFY_PROOF:
    [u8; 4]`). "Function signature of `verifyProof(bytes,uint256[])`." The port keeps the four
    bytes, which is what the Rust stores and what `evm.rs:30` puts at the front of the
    calldata. -/
def fnSigVerifyProof : Bytes := bytesFromNats [0x1e, 0x8e, 0x1e, 0x13]

/-- rust: `evm.rs:17-39` (`encode_calldata`). "Encode proof into calldata to invoke
    `Halo2Verifier.verifyProof`."

    The seven `chain!` terms (`evm.rs:30-36`) appear in the same order, with the proof bytes
    in the middle where the Rust puts them: selector, proof head, instances head, proof length,
    proof, instance count, instances. In `evm.rs:36`,
    `map(fe_to_u256).flat_map(to_u256_be_bytes)`, the instances arrive here already as the
    words `fe_to_u256` produces, so this function does the `to_u256_be_bytes` half. -/
def encodeCalldata (proof : Bytes) (instances : List Word256) : Bytes :=
  let offset : Nat := 0x40
  let numInstances : Nat := instances.length
  let head : List Nat :=
    bytesToNats fnSigVerifyProof
      -- evm.rs:31-32: offset of proof, then offset of instances.
      ++ toU256BeBytes offset
      ++ toU256BeBytes (offset + 0x20 + proof.size)
      -- evm.rs:33: length of proof.
      ++ toU256BeBytes proof.size
  let tail : List Nat :=
    -- evm.rs:35: length of instances.
    toU256BeBytes numInstances
      -- evm.rs:36: the instances themselves, big-endian.
      ++ instances.flatMap fun w => toU256BeBytes w.toNat
  bytesFromNats (head ++ bytesToNats proof ++ tail)

/-- Reverse a byte buffer, Rust's `<[u8]>::reverse`. The one primitive the repacker's
    reversal (`scalar_le_to_be_word`, `lowering/quotient_numerator/vm/mod.rs:934-940`) needs;
    `Common/Bytes.lean` has no in-place reverse because `Bytes` is an immutable `ByteArray`. -/
def bytesReverse (bs : Bytes) : Bytes :=
  ByteArray.mk (bs.data.toList.reverse.toArray)

/-- `hex::encode` (an external crate), called at `lowering/calldata.rs:70`. Not a Rust item of
    the ported files, but the payload of `InvalidCompressedG1` is a `String` built from it.
    Lowercase, no `0x`: the `Display` impl at `api.rs:542-546` supplies the `0x` itself. -/
def hexEncodeLower (bs : Bytes) : String :=
  (bytesToNats bs).foldl (fun (acc : String) (b : Nat) =>
    let hi := (Nat.toDigits 16 (b / 16)).head?.getD '0'
    let lo := (Nat.toDigits 16 (b % 16)).head?.getD '0'
    (acc.push hi).push lo) ""

end Midfall.Generator
