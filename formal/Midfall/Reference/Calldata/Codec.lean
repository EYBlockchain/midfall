import Midfall.Reference.Calldata.Layout
import Midfall.Reference.Exec.Native
import Midfall.Reference.Exec.Accumulator
import Midfall.Reference.Exec.TranscriptLogSized
import Midfall.Spec.Assumptions.Codec

/-!
# Midfall.Reference.Calldata.Codec: the contract's calldata, encoded and decoded

## Purpose
The byte form in which the contract receives a proof, and a decoder that says which calldata
the contract accepts. Layer: Reference (the calldata side, not the verifier). Used by
`Midfall/Reference/Verdict.lean`, whose `Reference.repack` is `calldataOf` of the messages the
verifier read, and by `Midfall/Spec/Exclusions.lean`.

The encoder is a port: each message's contract bytes are what the Rust repacker writes
(`lowering/calldata.rs`), and the envelope is Rust's `encode_calldata`. The decoder is not a
port, because there is no Rust calldata decoder: the contract's acceptance rules live in the Yul
templates, and each guard of `decodeCalldata` cites the template line it models. The Rust side
has `decodeRust` (`Midfall/Reference/Exec/Native.lean`), which runs the transcript and returns
the messages it read; that is a different function.

The decoder is exact: the templates pin `calldatasize` to the last instance byte, reject
instance and proof scalars at or above the modulus, and require each G1 coordinate's high word
to be below 2^128 and the coordinate below the base-field modulus. So an accepted calldata is
byte for byte the encoding of what it decodes to (`calldata_canonical`), in both accumulator
modes, with no "equal up to trailing bytes" fallback.

The decoder also checks `L.proofEnd = L.proofCptr + L.proofLen`. The walk runs from
`L.proofCptr` to `L.proofEnd` while the length word is compared with `L.proofLen`, and nothing
ties the two for a hand-built `ProofCalldataLayout` (a `ProofSection`'s `byteLen` is never
recomputed). Without the check, a layout with `proofLen = 7` and `proofEnd = proofCptr + 416`
decodes a 416-byte proof region while `calldataOf` writes 416 at `0x44`, and
`calldata_canonical` fails; `decodeCalldataGuards_ok` checks this case.

## Main definitions
* `WireSlot`, `Msg.slot`, `RepackedProofLayoutPlan.slots`: the slot kinds of the repacked
  proof (a 128-byte G1 block or a 32-byte scalar word) and the order the plan lays them out.
* `msgContractBytes`, `encodeContractProof`: the contract bytes of one message, and of a list.
* `encodeCalldataRaw`, `calldataOf`: the full calldata (selector, ABI head, proof, public
  inputs) of a message list and the public-input words.
* `cdWord`, `g1WordsOk`, `decodeSlots`, `decodeCalldata`: the EVM's `calldataload`, the G1
  range checks, the slot walk and the decoder.
* `CdKats`: a toy codec and layout, and executable checks of every guard.

## Main statements
* `calldata_roundtrip`: decoding the calldata of a message list of the layout's shape, with
  canonical public inputs, gives back the messages and the public inputs.
* `calldata_canonical`: whatever the decoder accepts is the calldata of what it decoded to.
* `sum_commitmentReadGroups`: the plan's count of leading G1 points is the layout's count of
  transcript commitments.
* `decodeCalldata_none_of_layout_skew`, `decodeCalldata_none_of_pointer_skew`,
  `decodeCalldata_hend_of_some`: a layout that is not self-consistent, or not at the ABI proof
  pointer, decodes nothing.
* `decodeSlots_encode`, `decodeSlots_encode_from`, `decodeCalldata_facts`: the slot walk and
  the decoder, inverted.

## Proof strategy
`calldata_roundtrip` writes the calldata as one byte list of seven pieces and reads each guard
of the decoder off its slice; the proof region is handled by `decodeSlots_encode_from`, an
induction over the message list that shifts the walk along the region (`decodeSlots_shift`).
`calldata_canonical` goes the other way: `decodeCalldata_facts` gives every guard,
`decodeSlots_encode` gives the proof region as the encoding of the messages, and the slices
tile the whole calldata (`BlocksOk`, `eq_flatten_of_blocks`), so the calldata is `calldataOf`.

## Assumptions
The G1 codec is a parameter. `calldata_roundtrip` assumes `G1CodecLaws`
(`Midfall/Spec/Assumptions/Codec.lean`); `calldata_canonical` assumes only its decoder-first
law `eipRoundtrip`. The scalar modulus is the parameter `p`, which the statements fix to the
scalar field modulus (`Midfall.Assumptions.r`); the contract compares against its
`FR_MODULUS` literal.

## References
docs/SPEC.md §2.3; docs/port-audit.md, second pass ("Which Rust function `repack` models",
finding G4). Rust: `proofs/solidity-verifier/src/lowering/calldata.rs:42-113` (`repack_proof`),
`src/evm.rs:17-39` (`encode_calldata`). Templates, under
`proofs/solidity-verifier/templates/`: `contracts/Halo2Verifier.sol:75` (the ABI head),
`partials/verifier/VkLoading.yul:102-110` (length words and size),
`partials/verifier/TranscriptProofParser.yul:56-68`, `:319`, `:382`, `:416` (canonical
scalars, end of proof), `partials/verifier/AssemblyHelpers.yul:75-90` (G1 range checks).
-/

namespace Midfall.Lowering
open Midfall Midfall.Halo2
open Midfall.Generator (RepackedProofLayoutPlan ProofCalldataLayout RepackError)

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### 1. The wire slots -/

/-- One slot of the repacked proof: a padded G1 block or a 32-byte scalar word.
    The two-way split is what calldata.rs's walk alternates over. The transcript
    reads a G1 at 48 bytes (`hashableG1.width = g1CompressedWidth`,
    `Exec/Transcript.lean`) but absorbs its 128-byte EIP-2537 form
    (`G1Codec.toEip`, `Common/Codec.lean`); the repacked slot is the 128-byte
    contract block that `push_g1` writes. The scalar slot is the same 32 bytes in
    both walks, with the wire order LE and the contract order BE. -/
inductive WireSlot
  /-- rust: calldata.rs:60-86 (push_g1) - one 48-byte compressed commitment widened to 128. -/
  | g1
  /-- rust: calldata.rs:87-92 (push_scalar_be) - one 32-byte LE proof scalar as a BE word. -/
  | fr
  deriving DecidableEq, Repr

/-- The slot a message occupies. The schedule is not stored anywhere in the
    contract-facing form - it is a property of the message list - which is why
    encodeContractProof needs no plan and why hshape is a hypothesis of
    calldata_roundtrip rather than a parameter. -/
def Msg.slot {F G : Type} : Msg F G → WireSlot
  | .g1 _ => .g1
  | .fr _ => .fr

/-! The repack walk order (calldata.rs:93-110), which is also the transcript read
    order: the advice/lookup/perm/trash/quotient commitment groups, the eval block,
    f_com, the q_eval block, pi. The two trailing singletons are why
    compressedLen and repackedLen each carry two extra G1 terms.

    Declared in Midfall.Generator.RepackedProofLayoutPlan's own namespace (not this
    file's) so that the plan's dotted spelling plan.slots resolves: Lean's dot
    notation looks up the head constant's namespace, and a Lowering-namespaced
    RepackedProofLayoutPlan.slots would be unreachable from a plan term. The
    This is why the definition sits between two halves of this file's
    `Midfall.Lowering` namespace block. -/

end Midfall.Lowering

namespace Midfall.Generator.RepackedProofLayoutPlan

/-- The slot kinds of the repacked proof, in order: the prefix G1 points, the evaluation
    scalars, `f_com`, the point-set scalars, `pi` (`lowering/calldata.rs:93-110`). -/
def slots (plan : RepackedProofLayoutPlan) : List Midfall.Lowering.WireSlot :=
  List.replicate plan.prefixG1Count Midfall.Lowering.WireSlot.g1 ++
    List.replicate plan.numEvals Midfall.Lowering.WireSlot.fr ++
      [Midfall.Lowering.WireSlot.g1] ++
    List.replicate plan.numPointSets Midfall.Lowering.WireSlot.fr ++
      [Midfall.Lowering.WireSlot.g1]

end Midfall.Generator.RepackedProofLayoutPlan

namespace Midfall.Lowering
open Midfall Midfall.Halo2
open Midfall.Generator (RepackedProofLayoutPlan ProofCalldataLayout RepackError)
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Contract-side bytes of one message: the EIP-2537 padded point (calldata.rs:73-84)
    or the 32-byte big-endian scalar (scalar_le_to_be_word). This is the encoder half
    of what the transcript absorbs. It is generic in the codec, which is a parameter
    (there is no concrete BLS12-381 codec in the library). -/
def msgContractBytes {G₁ : Type} (c : G1Codec G₁) : Msg (Fr p) G₁ → Bytes
  | .g1 Q => c.toEip Q
  | .fr s => Midfall.frToInputBE s

/-- The concatenation of the messages' contract
    bytes. Layout-independent, because the schedule is carried by ms itself. Rust:
    the walk of `lowering/calldata.rs:93-112`, which writes each message's contract
    bytes in transcript order. -/
def encodeContractProof {G₁ : Type} (c : G1Codec G₁) (ms : List (Msg (Fr p) G₁)) : Bytes :=
  ms.foldl (fun acc m => acc ++ msgContractBytes c m) Bytes.empty

/-! ### 2. The repack walk: removed

`repackSlot`, `repackProof` and `decodeWire` (and, in section 3, `encodeCalldata` and
`repackThenEncode`) were removed 2026-12-21 (audit G4). They ported the older generator
(`formal/baseline` 7730c420): `repackProof` rejected a non-canonical scalar with a third
`RepackError` variant that the pinned Rust does not have (`api.rs:505-526`; the pinned
`push_scalar_be`, `lowering/calldata.rs:87-92`, only reverses the bytes), and nothing on
the verdict path used them. The verdict's repack is `Reference.repack` (Verdict.lean). -/

/-! ### 3. The envelope -/

/-- The calldata encoder, `evm.rs:22-39` (`encode_calldata`). An alias of
    `Midfall.Generator.encodeCalldata` (`Calldata/Layout.lean`), the port of the same Rust
    function, rather than a second definition of the same byte shape. -/
def encodeCalldataRaw (proof : Bytes) (instances : List Word256) : Bytes :=
  Midfall.Generator.encodeCalldata proof instances

/-- The canonical calldata of a message list and raw instance
    words. This is the right-hand side of both calldata specs. -/
def calldataOf {G₁ : Type} (c : G1Codec G₁) (ms : List (Msg (Fr p) G₁))
    (inst : List Word256) : Bytes :=
  encodeCalldataRaw (encodeContractProof c ms) inst

/-! ### 4. The contract-shaped decoder -/

/-- calldataload semantics: 32 bytes at i, zero past the end (the EVM pads a short
    read with zeros rather than faulting, which is what makes the trailing-byte and
    short-calldata guards in VkLoading.yul the only defence). -/
def cdWord (cd : Bytes) (i : Nat) : Word256 :=
  let bs := cd.data.toList
  BitVec.ofNat 256 ((List.range 32).foldl
    (fun acc j => acc * 256 + ((bs.drop (i + j)).head?.map UInt8.toNat).getD 0) 0)

/-- common_uncompressed_g1's range checks (AssemblyHelpers.yul:80-90): each
    coordinate's high word below 2^128 and the reconstructed 384-bit value below
    pBase. This is the gate that makes an accepted G1 block the canonical encoding
    of its point, and therefore what the exactness of calldata_canonical rests on. -/
def g1WordsOk (cd : Bytes) (cptr : Nat) : Bool :=
  let xh := (cdWord cd cptr).toNat
  let xl := (cdWord cd (cptr + 32)).toNat
  let yh := (cdWord cd (cptr + 64)).toNat
  let yl := (cdWord cd (cptr + 96)).toNat
  xh < 2 ^ 128 && yh < 2 ^ 128 &&
    xh * 2 ^ 256 + xl < Midfall.Assumptions.pBase &&
    yh * 2 ^ 256 + yl < Midfall.Assumptions.pBase

/-- The slot walk over the repacked proof region. Each guard is a template line,
    cited at the site. `ofEip?` success is required here even though the contract does
    not decode at parse time: the contract rejects off-curve and off-subgroup points
    later, through the precompile calls of the accumulator and PCS blocks. The model
    decodes at parse time, because the alternative is a decoder that returns points it
    knows are junk. -/
def decodeSlots {G₁ : Type} (c : G1Codec G₁) (cd : Bytes) :
    List WireSlot → Nat → Option (List (Msg (Fr p) G₁) × Nat)
  | [], cur => some ([], cur)
  | .g1 :: rest, cur => do
    guard (g1WordsOk cd cur)                        -- AssemblyHelpers.yul:80-90
    let b ← bytesTake cd cur g1EipWidth
    let Q ← c.ofEip? b
    let (ms, cur') ← decodeSlots c cd rest (cur + g1EipWidth)
    pure (Msg.g1 Q :: ms, cur')
  | .fr :: rest, cur => do
    let w := cdWord cd cur
    guard (w.toNat < p)                             -- TranscriptProofParser.yul:319, :382
    let (ms, cur') ← decodeSlots c cd rest (cur + 32)
    pure (Msg.fr (Nat.cast w.toNat) :: ms, cur')

/-- The contract's calldata decoder, over raw Word256 instances (the rejection of
    words at or above the modulus must stay visible, so nothing here reduces mod p).
    Every guard cites the template line it models; the modulus test is against `p`,
    which the statements fix to `Midfall.Assumptions.r` (the contract compares against
    the `FR_MODULUS` literal).

    The third guard, L.proofEnd == L.proofCptr + L.proofLen, is needed for
    `calldata_canonical` on hand-built layouts; see this file's header. The last two
    guards are the parser's own end-of-proof cursor check (TranscriptProofParser.yul:416)
    and the instance canonicality fold (:56-68). -/
def decodeCalldata {G₁ : Type} (L : ProofCalldataLayout) (numInstances : Nat)
    (c : G1Codec G₁) (cd : Bytes) :
    Option (List (Msg (Fr p) G₁) × Array Word256) := do
  let plan := RepackedProofLayoutPlan.fromProofLayout L
  let numInstCptr := L.proofEnd
  let instCptr := numInstCptr + 32
  guard (bytesTake cd 0 4 == some Midfall.Generator.fnSigVerifyProof)  -- solc dispatcher
  guard (L.proofCptr == Midfall.Generator.abiVerifyProofProofCptr)     -- 0x64
  guard (L.proofEnd == L.proofCptr + L.proofLen)                       -- layout check
  guard ((cdWord cd 4).toNat == 0x40 &&
         (cdWord cd 0x24).toNat == numInstCptr - 4)                    -- Halo2Verifier.sol:75
  guard ((cdWord cd 0x44).toNat == L.proofLen)                         -- VkLoading.yul:102
  guard ((cdWord cd numInstCptr).toNat == numInstances)                -- VkLoading.yul:103
  guard (cd.size == instCptr + 32 * numInstances)                      -- VkLoading.yul:107-110
  let (ms, cur) ← decodeSlots (p := p) c cd plan.slots L.proofCptr
  guard (cur == numInstCptr)                                           -- TranscriptProofParser.yul:416
  let inst := (List.range numInstances).map (fun i => cdWord cd (instCptr + 32 * i))
  guard (inst.all (fun w => w.toNat < p))                              -- TranscriptProofParser.yul:63-68
  pure (ms, inst.toArray)

/-! ### 5. Layout arithmetic -/

/-- Every repacked proof is a whole number of words, which is what lets the ABI
    heads be 32-byte aligned without any padding term. -/
theorem repackedLen_mod32 (plan : RepackedProofLayoutPlan) :
    plan.repackedLen % 32 = 0 := by
  have hg : Midfall.Generator.g1Bytes = 128 := rfl
  have hw : Midfall.Generator.wordBytes = 32 := rfl
  have heq : plan.repackedLen =
      32 * (4 * plan.prefixG1Count + plan.numEvals + 8 + plan.numPointSets) := by
    rw [RepackedProofLayoutPlan.repackedLen, hg, hw]
    omega
  rw [heq]
  omega

/-- A left fold of addition is its seed plus its total. The reference's two sums are
    left folds seeded at a running cursor rather than at 0, so this is the step that
    turns "fold from anywhere" into "seed + fold from 0". -/
theorem foldl_add_seed : ∀ (l : List Nat) (acc : Nat),
    l.foldl (fun a n => a + n) acc = acc + l.foldl (fun a n => a + n) 0 := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x rest ih =>
      intro acc
      show rest.foldl (fun a n => a + n) (acc + x) = acc + (x :: rest).foldl (fun a n => a + n) 0
      rw [ih (acc + x), List.foldl_cons, ih (0 + x)]
      omega

/-- Dropping the zero entries of a list of naturals does not change its sum, however
    the left fold of addition is seeded. This is the whole content of the filter in
    commitmentReadGroups: it drops only counts that would have added 0. -/
theorem foldl_add_filter_ne_zero : ∀ (l : List Nat) (acc : Nat),
    (l.filter (fun x => x != 0)).foldl (fun a n => a + n) acc =
      l.foldl (fun a n => a + n) acc := by
  -- Induction on the list, generalising the seed. In the cons case split on whether the head is
  -- zero: a non-zero head is kept by the filter and both folds take the same step; a zero head is
  -- dropped by the filter and adds 0 on the right.
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons a rest ih =>
      intro acc
      rw [List.filter_cons]
      by_cases h : (a != 0) = true
      · rw [ite_eq_left h, List.foldl_cons, ih, List.foldl_cons]
      · rw [ite_eq_right (by simpa using h), ih, List.foldl_cons]
        have ha : a = 0 := by simpa using h
        rw [ha, Nat.add_zero]

/-- A flat-map of a pair is a map of the pair's sum, under a left fold of addition.
    This is the lookup row: AP:271-292 pushes \[helpers, accumulator\] per lookup with
    NO filter, while nonQuotientG1Count adds the same two counts per lookup. -/
theorem foldl_flatMap_pair {α : Type} (f g : α → Nat) :
    ∀ (l : List α) (acc : Nat),
      (l.flatMap (fun x => [f x, g x])).foldl (fun a n => a + n) acc =
        (l.map (fun x => f x + g x)).foldl (fun a n => a + n) acc := by
  -- Induction on the list, generalising the seed. In the cons case unfold one step of both sides
  -- with `show`: the left fold adds `f x` and then `g x`, the right adds `f x + g x`, and
  -- `Nat.add_assoc` with the induction hypothesis closes it.
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons x rest ih =>
      intro acc
      show ((f x :: g x :: rest.flatMap (fun y => [f y, g y]))).foldl (fun a n => a + n) acc = _
      show ((f x :: g x :: rest.flatMap (fun y => [f y, g y]))).foldl (fun a n => a + n) acc =
        ((f x + g x) :: rest.map (fun y => f y + g y)).foldl (fun a n => a + n) acc
      simp only [List.foldl_cons, ih, Nat.add_assoc]

/-- The plan's prefix G1 count is the layout's transcript-facing commitment count.
    The filter in commitmentReadGroups drops only zero counts, so the sum is
    unchanged; that is the whole content, and it is why the lemma is not rfl: the
    two sides are different folds over different fields. The three
    helpers above are the three things the two spellings differ by - the seed of a
    left fold, the zero filter, and the unfiltered per-lookup pair push. -/
theorem sum_commitmentReadGroups (L : ProofCalldataLayout) :
    (RepackedProofLayoutPlan.fromProofLayout L).prefixG1Count = L.commitmentG1Count := by
  -- Unfold both counts and split on whether the trash section is empty (the `if` in
  -- `commitmentReadGroups`). In each case `simp only` removes the zero filter
  -- (`foldl_add_filter_ne_zero`) and turns the per-lookup pair push into a per-lookup sum
  -- (`foldl_flatMap_pair`); `foldl_add_seed` moves the seed out and `omega` matches the remaining
  -- sums.
  show L.commitmentReadGroups.foldl (fun acc n => acc + n) 0 = L.commitmentG1Count
  simp only [ProofCalldataLayout.commitmentReadGroups, ProofCalldataLayout.commitmentG1Count,
    ProofCalldataLayout.nonQuotientG1Count]
  by_cases ht : (L.trash.itemCount != 0) = true
  · rw [ite_eq_left ht]
    simp only [List.foldl_append, foldl_add_filter_ne_zero,
      foldl_flatMap_pair (fun (l : Midfall.Generator.ProofLookupCommitmentsLayout) =>
        l.helpers.itemCount) (fun l => l.accumulator.itemCount),
      List.foldl_cons, List.foldl_nil]
    rw [foldl_add_seed]
  · rw [ite_eq_right (by simpa using ht)]
    have hz : L.trash.itemCount = 0 := by simpa using ht
    rw [hz]
    simp only [List.foldl_append, foldl_add_filter_ne_zero,
      foldl_flatMap_pair (fun (l : Midfall.Generator.ProofLookupCommitmentsLayout) =>
        l.helpers.itemCount) (fun l => l.accumulator.itemCount),
      List.foldl_cons, List.foldl_nil]
    rw [foldl_add_seed]
    omega

/-! Small helpers: `except_bind_ok` (a do-block that returned `ok` had every bind return
    `ok`), `sumNat` (the left fold of addition, named once) and `sectIsG1`. They supported
    lemmas about the old generator's layout construction, which are not in this tree (see
    docs/reference-port-inventory.md, section 3, "Cuts and additions"); nothing outside
    this group uses them now. -/

/-- A bind in `Except` that returns `ok y` had a first step returning some `ok x` from which the
    continuation returned `ok y`. -/
theorem except_bind_ok {ε α β : Type} (m : Except ε α) (f : α → Except ε β) {y : β}
    (h : m >>= f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | ok x => exact ⟨x, rfl, h⟩
  | error e => cases h

-- [reference-port cut] Removed: `takeCommitmentSection_ok`.
-- Reason: states a fact about the old generator's planning (`ProtocolPlan`, `ProofCalldataLayout.fromProtocol`), which is not copied.
-- See docs/reference-port-inventory.md, section 3, "Cuts and additions".

/-- The sum of a list of naturals, as a left fold of addition from 0. -/
def sumNat (l : List Nat) : Nat := l.foldl (fun a b => a + b) 0

/-- The sum of the empty list is 0. -/
theorem sumNat_nil : sumNat [] = 0 := rfl
/-- The sum of a list with a head is the head plus the sum of the tail. -/
theorem sumNat_cons (x : Nat) (l : List Nat) : sumNat (x :: l) = x + sumNat l := by
  show l.foldl (fun a b => a + b) (0 + x) = x + sumNat l
  rw [Nat.zero_add, foldl_add_seed]
  rfl
/-- The sum of a concatenation is the sum of the sums. -/
theorem sumNat_append (l l' : List Nat) : sumNat (l ++ l') = sumNat l + sumNat l' := by
  induction l generalizing l' with
  | nil => simp [sumNat_nil]
  | cons x rest ih =>
      rw [sumNat_cons]
      show sumNat (x :: (rest ++ l')) = (x + sumNat rest) + sumNat l'
      rw [sumNat_cons, ih]
      omega

/-- A section whose item width is the G1 width and whose byte length is derived. -/
def sectIsG1 (s : Midfall.Generator.ProofSection) : Prop :=
  s.itemBytes = Midfall.Generator.g1Bytes ∧ s.byteLen = s.itemCount * Midfall.Generator.g1Bytes

/-- A section built by `ProofSection.new` with the G1 item width is a G1 section. -/
theorem sectIsG1_new (start count : Nat) :
    sectIsG1 (Midfall.Generator.ProofSection.new start count Midfall.Generator.g1Bytes) :=
  ⟨rfl, rfl⟩

-- [reference-port cut] Removed: `foldlM_take_ok`.
-- Reason: states a fact about the old generator's planning (`ProtocolPlan`, `ProofCalldataLayout.fromProtocol`), which is not copied.
-- See docs/reference-port-inventory.md, section 3, "Cuts and additions".


/-- Scaling every element by `k` scales the sum by `k`. -/
theorem sumNat_map_mul (k : Nat) (l : List Nat) :
    sumNat (l.map (fun c => c * k)) = k * sumNat l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
      rw [List.map_cons, sumNat_cons, sumNat_cons, ih]
      ring

-- [reference-port cut] Removed: `foldlM_lookups_ok`.
-- Reason: states a fact about the old generator's planning (`ProtocolPlan`, `ProofCalldataLayout.fromProtocol`), which is not copied.
-- See docs/reference-port-inventory.md, section 3, "Cuts and additions".


-- [reference-port cut] Removed: `proofLen_eq_repackedLen`.
-- Reason: states a fact about the old generator's planning (`ProtocolPlan`, `ProofCalldataLayout.fromProtocol`), which is not copied.
-- See docs/reference-port-inventory.md, section 3, "Cuts and additions".




/-! ### 6. The four specs -/

-- `calldata_roundtrip` lives in the CalldataByteLemmas section below (it needs the
-- byte-list plumbing and `encodeContractProof`'s read schedule).

/-- **A layout that is not self-consistent decodes nothing.**
    `decodeCalldata` guards on `L.proofEnd = L.proofCptr + L.proofLen`, so a
    successful decode already carries the equation (`decodeCalldata_hend_of_some`), and
    `calldata_canonical` needs no hypothesis for it. With
    `decodeCalldata_none_of_pointer_skew` it shows the guards are not vacuous: break
    either one and nothing decodes. -/
theorem decodeCalldata_none_of_layout_skew {G₁ : Type} (L : ProofCalldataLayout)
    (numInstances : Nat) (c : G1Codec G₁)
    (h : L.proofEnd ≠ L.proofCptr + L.proofLen) (cd : Bytes) :
    decodeCalldata (p := p) L numInstances c cd = none := by
  unfold decodeCalldata
  simp [h]

/-- A layout whose proof pointer is not the ABI one (0x64) decodes nothing. -/
theorem decodeCalldata_none_of_pointer_skew {G₁ : Type} (L : ProofCalldataLayout)
    (numInstances : Nat) (c : G1Codec G₁)
    (h : L.proofCptr ≠ Midfall.Generator.abiVerifyProofProofCptr) (cd : Bytes) :
    decodeCalldata (p := p) L numInstances c cd = none := by
  unfold decodeCalldata
  simp [h]

/-- A successful decode implies the layout-consistency equation `proofEnd = proofCptr +
    proofLen`. -/
theorem decodeCalldata_hend_of_some {G₁ : Type} (L : ProofCalldataLayout)
    (numInstances : Nat) (c : G1Codec G₁) (cd : Bytes)
    (ms : List (Msg (Fr p) G₁)) (inst : Array Word256)
    (h : decodeCalldata (p := p) L numInstances c cd = some (ms, inst)) :
    L.proofEnd = L.proofCptr + L.proofLen := by
  by_contra H
  rw [decodeCalldata_none_of_layout_skew L numInstances c H cd] at h
  cases h

-- calldata_canonical lives in the CalldataByteLemmas section below (it needs the
-- slot-walk byte lemma `decodeSlots_encode`).

/-! The encoder's fold lemmas (`encodeContractProof_go`, `encodeContractProof_append`)
    and the byte lemmas behind `calldata_roundtrip` and `calldata_canonical`. -/

section
variable {G₁ : Type}


variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

/-- The encoder's fold started from any accumulator is that accumulator followed by the encoding
    of the list. -/
theorem encodeContractProof_go (c : G1Codec G₁) :
    ∀ (l : List (Msg (Fr p) G₁)) (acc : Bytes),
      l.foldl (fun a m => a ++ Midfall.Lowering.msgContractBytes (p := p) c m) acc =
        acc ++ Midfall.Lowering.encodeContractProof (p := p) c l := by
  -- Induction on the message list, generalising the accumulator. The nil case is
  -- `ByteArray.append_empty`. In the cons case the fold's next accumulator is `acc ++ bytes m`; the
  -- induction hypothesis applied to it (`h1`) and to `bytes m` alone (`h2`, after `empty_append`)
  -- give both sides, and associativity closes it.
  intro l
  induction l with
  | nil =>
      intro acc
      show acc = acc ++ Midfall.Lowering.encodeContractProof (p := p) c []
      rw [show Midfall.Lowering.encodeContractProof (p := p) c [] = ByteArray.empty from rfl,
        ByteArray.append_empty]
  | cons m rest ih =>
      intro acc
      show rest.foldl (fun a x => a ++ Midfall.Lowering.msgContractBytes (p := p) c x)
        (acc ++ Midfall.Lowering.msgContractBytes (p := p) c m) =
        acc ++ Midfall.Lowering.encodeContractProof (p := p) c (m :: rest)
      have h1 : rest.foldl (fun a x => a ++ Midfall.Lowering.msgContractBytes (p := p) c x)
          (acc ++ Midfall.Lowering.msgContractBytes (p := p) c m)
          = (acc ++ Midfall.Lowering.msgContractBytes (p := p) c m) ++
              Midfall.Lowering.encodeContractProof (p := p) c rest :=
        ih (acc ++ Midfall.Lowering.msgContractBytes (p := p) c m)
      have h2 : Midfall.Lowering.encodeContractProof (p := p) c (m :: rest)
          = (Midfall.Lowering.msgContractBytes (p := p) c m) ++
              Midfall.Lowering.encodeContractProof (p := p) c rest := by
        show rest.foldl (fun a x => a ++ Midfall.Lowering.msgContractBytes (p := p) c x)
            (ByteArray.empty ++ Midfall.Lowering.msgContractBytes (p := p) c m) = _
        rw [ByteArray.empty_append]
        exact ih (Midfall.Lowering.msgContractBytes (p := p) c m)
      rw [h1, h2, ← ByteArray.append_assoc]

/-- The encoding of a concatenation of message lists is the concatenation of their encodings. -/
theorem encodeContractProof_append (c : G1Codec G₁) (l₁ l₂ : List (Msg (Fr p) G₁)) :
    Midfall.Lowering.encodeContractProof (p := p) c (l₁ ++ l₂) =
      Midfall.Lowering.encodeContractProof (p := p) c l₁ ++
        Midfall.Lowering.encodeContractProof (p := p) c l₂ := by
  show (l₁ ++ l₂).foldl (fun a m => a ++ Midfall.Lowering.msgContractBytes (p := p) c m)
      ByteArray.empty = _
  rw [List.foldl_append,
    show (List.foldl (fun a m => a ++ Midfall.Lowering.msgContractBytes (p := p) c m)
        ByteArray.empty l₁) = Midfall.Lowering.encodeContractProof (p := p) c l₁ from rfl,
    encodeContractProof_go c l₂ (Midfall.Lowering.encodeContractProof (p := p) c l₁)]

section CalldataByteLemmas

open Midfall.Generator


open Midfall.Generator

/-- `bytesFromNats` turns list concatenation into byte-array concatenation. -/
theorem bytesFromNats_append (a b : List Nat) :
    bytesFromNats (a ++ b) = bytesFromNats a ++ bytesFromNats b := by
  unfold bytesFromNats
  apply ByteArray.ext
  simp [List.map_append]

/-- `bytesFromNats l` has one byte per element of `l`. -/
theorem bytesFromNats_size (l : List Nat) : (bytesFromNats l).size = l.length := by
  unfold bytesFromNats
  rw [ByteArray.size]
  simp

/-- Reading back the bytes of `bytesFromNats l` gives each element of `l` reduced mod 256. -/
theorem bytesToNats_bytesFromNats (l : List Nat) :
    bytesToNats (bytesFromNats l) = l.map (fun n => n % 256) := by
  unfold bytesToNats bytesFromNats
  simp only [Nat.toUInt8, List.map_map]
  rfl

/-- For a list of values below 256, `bytesToNats` inverts `bytesFromNats`. -/
theorem bytesToNats_bytesFromNats_of_lt (l : List Nat) (h : ∀ n ∈ l, n < 256) :
    bytesToNats (bytesFromNats l) = l := by
  rw [bytesToNats_bytesFromNats]
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : a % 256 = a := Nat.mod_eq_of_lt (h a List.mem_cons_self)
      rw [List.map_cons, ha, ih (fun n hn => h n (List.mem_cons_of_mem a hn))]

/-- `bytesFromNats` inverts `bytesToNats`. -/
theorem bytesFromNats_bytesToNats (b : Bytes) :
    bytesFromNats (bytesToNats b) = b := by
  unfold bytesFromNats bytesToNats
  apply ByteArray.ext
  simp only [List.map_map, Function.comp_def, Nat.toUInt8, UInt8.ofNat_toNat]
  simp

/-- Within bounds, a slice of `bytesFromNats l` is `bytesFromNats` of the same slice of `l`. -/
theorem bytesTake_bytesFromNats {l : List Nat} {i n : Nat} (h : i + n ≤ l.length) :
    bytesTake (bytesFromNats l) i n = some (bytesFromNats ((l.drop i).take n)) := by
  -- The bound makes `bytesTake` take its `some` branch. The rest is an equation of arrays, proved
  -- on their lists: `extract` becomes `take`/`drop` (`List.extract_eq_take_drop`), and `map_take`
  -- and `map_drop` move the byte conversion inside.
  have hsz : (bytesFromNats l).size = l.length := bytesFromNats_size l
  unfold bytesTake
  rw [ite_eq_left (by omega)]
  congr 1
  apply ByteArray.ext
  rw [← Array.toList_inj]
  show ((bytesFromNats l).data.extract i (i + n)).toList =
    (bytesFromNats ((l.drop i).take n)).data.toList
  rw [Array.toList_extract]
  unfold bytesFromNats
  rw [List.toList_toArray, List.toList_toArray, List.extract_eq_take_drop,
    List.map_take, List.map_drop]
  rw [show i + n - i = n by omega]

/-- Within bounds, the bytes of a slice of `cd` are the same slice of the bytes of `cd`. -/
theorem bytesToNats_bytesTake {cd : Bytes} {i n : Nat} (h : i + n ≤ cd.size) :
    bytesToNats ((bytesTake cd i n).getD Bytes.empty) =
      ((bytesToNats cd).drop i).take n := by
  unfold bytesTake
  rw [ite_eq_left h]
  simp only [Option.getD_some, bytesToNats]
  rw [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
  rw [show i + n - i = n by omega]

/-- A slice that succeeds has the requested length. -/
theorem bytesTake_size {cd : Bytes} {i n : Nat} {b : Bytes} (h : bytesTake cd i n = some b) :
    b.size = n := by
  unfold bytesTake at h
  split at h
  · cases h
    rw [ByteArray.size, Array.size_extract]
    have : cd.data.size = cd.size := rfl
    omega
  · cases h

/-- A slice that lies inside the left operand of a concatenation is a slice of the left operand. -/
theorem bytesTake_append_left {a b : Bytes} {i n : Nat} (h : i + n ≤ a.size) :
    bytesTake (a ++ b) i n = bytesTake a i n := by
  -- Both slices are in bounds, so both `bytesTake`s take their `some` branch.
  -- `Array.extract_append` splits the extract of the concatenation into a part of `a` and a part of
  -- `b`; the part of `b` starts and ends at index 0 (`h0`, `h1`) and is empty.
  have h' : i + n ≤ a.data.size := by rwa [← ByteArray.size_data] at h
  have hsize : i + n ≤ (a ++ b).data.size := by
    rw [ByteArray.data_append, Array.size_append]; omega
  unfold bytesTake
  rw [show (a ++ b).size = (a ++ b).data.size from rfl, ite_eq_left hsize,
    show a.size = a.data.size from rfl, ite_eq_left h']
  congr 1
  apply ByteArray.ext
  show (a ++ b).data.extract i (i + n) = a.data.extract i (i + n)
  rw [ByteArray.data_append, Array.extract_append]
  have h0 : i - a.data.size = 0 := by omega
  have h1 : i + n - a.data.size = 0 := by omega
  rw [h0, h1]
  simp

/-- A slice that starts past the left operand of a concatenation is a slice of the right operand,
    shifted by the left operand's size. -/
theorem bytesTake_append_right {a b : Bytes} {i n : Nat} (h : a.size ≤ i) :
    bytesTake (a ++ b) i n = bytesTake b (i - a.size) n := by
  -- Split on whether the slice fits in `b`. If it does, both sides take the `some` branch and
  -- `Array.extract_append` splits the extract; the part of `a` is empty because the slice starts
  -- past `a` (`extract_eq_empty_of_le`). If it does not, both sides take the `none` branch.
  have h' : a.data.size ≤ i := by rwa [← ByteArray.size_data] at h
  unfold bytesTake
  by_cases hb : (i - a.data.size) + n ≤ b.data.size
  · rw [show (i - a.size) = (i - a.data.size) from by rw [ByteArray.size_data]]
    have hsize : i + n ≤ (a ++ b).data.size := by
      rw [ByteArray.data_append, Array.size_append]; omega
    rw [show (a ++ b).size = (a ++ b).data.size from rfl, ite_eq_left hsize,
      show b.size = b.data.size from rfl, ite_eq_left hb]
    congr 1
    apply ByteArray.ext
    show (a ++ b).data.extract i (i + n) =
      b.data.extract (i - a.data.size) (i - a.data.size + n)
    rw [ByteArray.data_append, Array.extract_append]
    rw [Array.extract_eq_empty_of_le (le_trans (Nat.min_le_right _ _) h')]
    rw [Array.empty_append]
    rw [show i + n - a.data.size = i - a.data.size + n by omega]
  · rw [show (i - a.size) = (i - a.data.size) from by rw [ByteArray.size_data]]
    rw [show (a ++ b).size = (a ++ b).data.size from rfl,
      ite_eq_right (by rw [ByteArray.data_append, Array.size_append]; omega),
      show b.size = b.data.size from rfl, ite_eq_right hb]


/-! ## `cdWord` on a full 32-byte read -/

/-- `List.range (n + 1)` is 0 followed by the successors of `List.range n`. -/
private theorem range_succ_head' : ∀ n : Nat,
    List.range (n + 1) = 0 :: (List.range n).map (fun x => x + 1) := by
  -- Induction on `n`. The successor case peels the last element off both sides with
  -- `List.range_succ` (`h1`, `h2`) and uses the induction hypothesis on the prefix.
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      have h1 : List.range (Nat.succ (m + 1))
          = (0 :: List.map (fun x => x + 1) (List.range m)) ++ [m + 1] := by
        rw [List.range_succ, ih]
      have h2 : 0 :: List.map (fun x => x + 1) (List.range (Nat.succ m))
          = 0 :: (List.map (fun x => x + 1) (List.range m) ++ [m + 1]) := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [h1, h2]
      rfl

/-- `cdWord`'s index fold over the first `n` positions of a list equals the big-endian fold over
    its first `n` elements, when the list has at least `n` elements. -/
private theorem foldl_range_head?_eq_take' (bl : List UInt8) :
    ∀ (n : Nat), n ≤ bl.length → ∀ (init : Nat),
      (List.range n).foldl
          (fun acc j => acc * 256 + ((bl.drop j).head?.map UInt8.toNat).getD 0) init
        = (bl.take n).foldl (fun acc x => acc * 256 + x.toNat) init := by
  -- Induction on the list, generalising `n` and the seed. The empty list forces `n = 0`. For `a ::
  -- t` and `n = m + 1`: `range_succ_head'` makes the first index 0, whose byte is `a`; the
  -- remaining indices are shifted by one, and dropping `y + 1` from `a :: t` is dropping `y` from
  -- `t` (`hstep`), so the induction hypothesis applies with seed `init * 256 + a`.
  induction bl with
  | nil =>
      intro n hn init
      rw [List.length_nil] at hn
      have hn0 : n = 0 := by omega
      subst hn0
      rfl
  | cons a t ih =>
      intro n hn init
      cases n with
      | zero => rfl
      | succ m =>
          have hm : m ≤ t.length := by rw [List.length_cons] at hn; omega
          have hstep : (fun x y => x * 256 + ((List.drop (y + 1) (a :: t)).head?.map UInt8.toNat).getD 0)
              = (fun x y => x * 256 + ((List.drop y t).head?.map UInt8.toNat).getD 0) := by
            funext x y
            have hd : List.drop (y + 1) (a :: t) = List.drop y t := by
              show List.drop (Nat.succ y) (a :: t) = _
              rw [List.drop_cons (Nat.succ_pos y)]
              have : Nat.succ y - 1 = y := by omega
              rw [this]
            rw [hd]
          rw [range_succ_head' m, List.foldl_cons, List.drop_zero, List.head?_cons,
              Option.map_some, Option.getD_some, List.foldl_map, hstep,
              ih m hm (init * 256 + a.toNat), List.take_cons (by omega : 0 < m + 1),
              List.foldl_cons]
          simp

/-- Within bounds, `cdWord cd i` is the big-endian value of the 32-byte slice at `i`. -/
theorem cdWord_eq_bytesToNatBE_of_take {cd : Bytes} {i : Nat} (h : i + 32 ≤ cd.size) :
    cdWord cd i = BitVec.ofNat 256 (bytesToNatBE ((bytesTake cd i 32).getD Bytes.empty)) := by
  -- Within bounds the slice is the extract at `i` (`hslice`). `cdWord` folds over the 32 indices
  -- from `i`; `foldl_range_head?_eq_take'` turns that into the big-endian fold over the 32 bytes
  -- from `i` (`hf`), which is `bytesToNatBE` of the extract (`bytesToNatBE_toList`).
  have hslice : (bytesTake cd i 32).getD Bytes.empty =
      ByteArray.mk (cd.data.extract i (i + 32)) := by
    unfold bytesTake
    rw [ite_eq_left h]
    rfl
  rw [hslice]
  have hlen : cd.data.toList.length = cd.size := Array.length_toList
  have h32 : 32 ≤ (cd.data.toList.drop i).length := by
    rw [List.length_drop, hlen]; omega
  have hf : (List.range 32).foldl
        (fun acc j => acc * 256 + ((cd.data.toList.drop (i + j)).head?.map UInt8.toNat).getD 0) 0
      = ((cd.data.toList.drop i).take 32).foldl (fun acc x => acc * 256 + x.toNat) 0 := by
    have := foldl_range_head?_eq_take' (cd.data.toList.drop i) 32 h32 0
    simp only [List.drop_drop] at this
    exact this
  unfold cdWord
  dsimp only
  rw [hf]
  congr 1
  rw [bytesToNatBE_toList, Array.toList_extract, List.extract_eq_take_drop]
  rw [show i + 32 - i = 32 by omega]


/-! ## The 32-byte big-endian word round trip -/

/-- A 32-byte array is the 32-byte big-endian encoding of its own big-endian value. -/
theorem natToBytesBE_bytesToNatBE_of_size {b : Bytes} (h : b.size = 32) :
    natToBytesBE (bytesToNatBE b) 32 = b := by
  -- Go through the little-endian round trip `natToBytesLE_bytesToNatLE` applied to the reversed
  -- array, which has size 32 (`hsz`). The little-endian value of the reversed array is the big-
  -- endian value of `b` (`hbe`), and the big-endian encoding is the reversed little-endian one
  -- (`hrev`); two reversals cancel.
  have hsz : (ByteArray.mk b.data.toList.reverse.toArray).size = 32 := by
    rw [ByteArray.size]
    simp [Array.length_toList, h]
  have h1 := Midfall.Assumptions.natToBytesLE_bytesToNatLE
    (ByteArray.mk b.data.toList.reverse.toArray)
  rw [hsz] at h1
  have hbe : bytesToNatLE (ByteArray.mk b.data.toList.reverse.toArray) = bytesToNatBE b := by
    unfold bytesToNatLE
    apply congrArg bytesToNatBE
    apply ByteArray.ext
    simp [List.reverse_reverse]
  rw [hbe] at h1
  have h2 : (natToBytesLE (bytesToNatBE b) 32).data.toList = b.data.toList.reverse := by
    rw [congrArg ByteArray.data h1]
  apply ByteArray.ext
  rw [← Array.toList_inj]
  show (natToBytesBE (bytesToNatBE b) 32).data.toList = b.data.toList
  have hrev : (natToBytesBE (bytesToNatBE b) 32).data.toList =
      (natToBytesLE (bytesToNatBE b) 32).data.toList.reverse := by
    simp [natToBytesBE, natToBytesLE]
  rw [hrev, h2, List.reverse_reverse]

/-- `toU256BeBytes` always produces 32 bytes. -/
theorem toU256BeBytes_length (v : Nat) : (toU256BeBytes v).length = 32 := by
  unfold toU256BeBytes bytesToNats
  rw [List.length_map, Array.length_toList]
  unfold natToBytesBE
  simp [Midfall.Assumptions.natToBytesLowFirst_size]

/-- Every element of `toU256BeBytes v` is a byte value, below 256. -/
theorem toU256BeBytes_lt (v : Nat) : ∀ x ∈ toU256BeBytes v, x < 256 := by
  intro x hx
  unfold toU256BeBytes at hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact UInt8.toNat_lt b

/-- `toU256BeBytes v`, turned back into bytes, is the 32-byte big-endian encoding of `v`. -/
theorem bytesFromNats_toU256BeBytes (v : Nat) :
    bytesFromNats (toU256BeBytes v) = natToBytesBE v 32 := by
  unfold toU256BeBytes
  rw [bytesFromNats_bytesToNats]

/-- For a 32-byte array, `toU256BeBytes` of its big-endian value is its own list of bytes. -/
theorem toU256BeBytes_bytesToNatBE_of_size {b : Bytes} (h : b.size = 32) :
    toU256BeBytes (bytesToNatBE b) = bytesToNats b := by
  unfold toU256BeBytes
  rw [natToBytesBE_bytesToNatBE_of_size h]

/-- The big-endian value of `b` is below `256 ^ b.size`. -/
theorem bytesToNatBE_lt_pow (b : Bytes) : bytesToNatBE b < 256 ^ b.size := by
  rw [bytesToNatBE_eq_ofLowDigits_reverse]
  have hdig : ∀ x ∈ (b.data.toList.map UInt8.toNat).reverse, x < 256 := by
    intro x hx
    rw [List.mem_reverse] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact UInt8.toNat_lt y
  have := Midfall.Assumptions.ofLowDigits_lt_pow (b := 256) (by decide) _ hdig
  rwa [List.length_reverse, List.length_map, Array.length_toList] at this

/-- If the 32 elements of `l` at `i` are `toU256BeBytes v`, the calldata word at `i` of
    `bytesFromNats l` is `v mod 2^256`. -/
theorem cdWord_bytesFromNats {l : List Nat} {i v : Nat}
    (h : (l.drop i).take 32 = toU256BeBytes v) (hi : i + 32 ≤ l.length) :
    (cdWord (bytesFromNats l) i).toNat = v % 2 ^ 256 := by
  have hlen : (bytesFromNats l).size = l.length := bytesFromNats_size l
  rw [cdWord_eq_bytesToNatBE_of_take (by rw [hlen]; exact hi)]
  rw [bytesTake_bytesFromNats hi, h]
  simp only [Option.getD_some]
  rw [bytesFromNats_toU256BeBytes, bytesToNatBE_natToBytesBE, Midfall.pow_256_32,
    BitVec.toNat_ofNat, Nat.mod_mod]

/-- Within bounds, the 32 bytes at `i` are `toU256BeBytes` of the calldata word at `i`. -/
theorem word_take_eq {cd : Bytes} {i : Nat} (h : i + 32 ≤ cd.size) :
    ((bytesToNats cd).drop i).take 32 = toU256BeBytes ((cdWord cd i).toNat) := by
  -- Within bounds the 32-byte slice exists (`b`), and its bytes are the 32 elements of `bytesToNats
  -- cd` at `i` (`hdrop`). The word at `i` is `bytesToNatBE b`, which is below 2^256 so the
  -- `BitVec.ofNat` does not truncate (`hb_lt`), and `toU256BeBytes_bytesToNatBE_of_size` turns it
  -- back into `b`'s bytes.
  rcases htake : bytesTake cd i 32 with _ | b
  · unfold bytesTake at htake
    rw [ite_eq_left h] at htake
    cases htake
  · have hb_size : b.size = 32 := bytesTake_size htake
    have hdrop : ((bytesToNats cd).drop i).take 32 = bytesToNats b := by
      have hb := bytesToNats_bytesTake (cd := cd) (i := i) (n := 32) h
      rw [htake] at hb
      simpa using hb.symm
    rw [hdrop]
    have hb_lt : bytesToNatBE b < 2 ^ 256 := by
      have := bytesToNatBE_lt_pow b
      rwa [hb_size, Midfall.pow_256_32] at this
    have hcd := cdWord_eq_bytesToNatBE_of_take (cd := cd) h
    rw [htake] at hcd
    simp only [Option.getD_some] at hcd
    rw [hcd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
    exact (toU256BeBytes_bytesToNatBE_of_size hb_size).symm


/-- `bytesToNats` turns byte-array concatenation into list concatenation. -/
theorem bytesToNats_append (a b : Bytes) :
    bytesToNats (a ++ b) = bytesToNats a ++ bytesToNats b := by
  unfold bytesToNats
  rw [ByteArray.toList_data_append, List.map_append]

/-- A slice of a slice is a slice of the original, at the summed offset. -/
theorem bytesTake_bytesTake {cd : Bytes} {o m i n : Nat} {b : Bytes}
    (h : bytesTake cd o m = some b) (hi : i + n ≤ m) :
    bytesTake b i n = bytesTake cd (o + i) n := by
  -- Case on whether the outer slice is in bounds (out of bounds contradicts `h`). In bounds, `b` is
  -- the extract at `o` of size `m`, so both inner slices take the `some` branch, and
  -- `Array.extract_extract` composes the two extracts into one at `o + i`.
  unfold bytesTake at h
  by_cases ho : o + m ≤ cd.size
  · rw [ite_eq_left ho] at h
    cases h
    have hd : cd.data.size = cd.size := rfl
    have hb : (ByteArray.mk (cd.data.extract o (o + m))).size = m := by
      rw [ByteArray.size, Array.size_extract,
        Nat.min_eq_left (by omega : o + m ≤ cd.data.size)]
      omega
    unfold bytesTake
    rw [ite_eq_left (by rw [hb]; exact hi)]
    rw [ite_eq_left (by omega)]
    congr 1
    apply ByteArray.ext
    have harr : (cd.data.extract o (o + m)).extract i (i + n) =
        cd.data.extract (o + i) (o + i + n) := by
      rw [Array.extract_extract, Nat.min_eq_left (by omega)]
      rw [show o + (i + n) = o + i + n by omega]
    exact harr
  · rw [ite_eq_right ho] at h
    cases h


/-! ## The slot walk shifts along a proof region -/

def slotEipWidth : WireSlot → Nat
  | WireSlot.g1 => g1EipWidth
  | WireSlot.fr => 32

def eipWidthSum (slots : List WireSlot) : Nat := slots.foldl (fun a s => a + slotEipWidth s) 0

/-- The width sum of a slot list with a head is the head's width plus the width sum of the tail. -/
theorem eipWidthSum_cons (x : WireSlot) (l : List WireSlot) :
    eipWidthSum (x :: l) = slotEipWidth x + eipWidthSum l := by
  show l.foldl (fun a s => a + slotEipWidth s) (0 + slotEipWidth x) = _
  rw [Nat.zero_add]
  have h := foldlW_seed' l (slotEipWidth x)
  exact h
where
  foldlW_seed' : ∀ (l : List WireSlot) (acc : Nat),
      l.foldl (fun a s => a + slotEipWidth s) acc = acc + eipWidthSum l := by
    intro l
    induction l with
    | nil => intro acc; simp [eipWidthSum]
    | cons x rest ih =>
        intro acc
        show rest.foldl (fun a s => a + slotEipWidth s) (acc + slotEipWidth x) =
          acc + rest.foldl (fun a s => a + slotEipWidth s) (0 + slotEipWidth x)
        rw [Nat.zero_add, ih (acc + slotEipWidth x), ih (slotEipWidth x)]
        omega

/-- The width sum of a concatenation of slot lists is the sum of their width sums. -/
theorem eipWidthSum_append (l l' : List WireSlot) :
    eipWidthSum (l ++ l') = eipWidthSum l + eipWidthSum l' := by
  induction l with
  | nil => simp [eipWidthSum]
  | cons x rest ih =>
      rw [List.cons_append, eipWidthSum_cons, ih, eipWidthSum_cons]
      omega

/-- The width sum of a plan's slots, written out from the five runs that make up `plan.slots`. -/
theorem eipWidthSum_slots (plan : RepackedProofLayoutPlan) :
    eipWidthSum plan.slots =
      plan.prefixG1Count * g1EipWidth + plan.numEvals * 32 + g1EipWidth +
        plan.numPointSets * 32 + g1EipWidth := by
  -- Unfold `plan.slots` into its five runs and split the width sum over them
  -- (`eipWidthSum_append`). A run of `n` copies of one slot has width sum `n` times the slot's
  -- width (`hrep`, by induction on `n`); the two singleton G1 slots are computed by `simp`.
  have hgw : slotEipWidth WireSlot.g1 = g1EipWidth := rfl
  have hfw : slotEipWidth WireSlot.fr = 32 := rfl
  show eipWidthSum (List.replicate plan.prefixG1Count WireSlot.g1
      ++ List.replicate plan.numEvals WireSlot.fr ++ [WireSlot.g1]
      ++ List.replicate plan.numPointSets WireSlot.fr ++ [WireSlot.g1]) = _
  rw [eipWidthSum_append, eipWidthSum_append, eipWidthSum_append, eipWidthSum_append]
  have hrep : ∀ (n w : Nat) (sl : WireSlot), slotEipWidth sl = w →
      eipWidthSum (List.replicate n sl) = n * w := by
    intro n w sl h
    induction n with
    | zero => simp [eipWidthSum]
    | succ n ih => rw [List.replicate_succ, eipWidthSum_cons, ih, h, Nat.succ_mul]; omega
  rw [hrep plan.prefixG1Count g1EipWidth _ hgw,
      hrep plan.numEvals 32 _ hfw, hrep plan.numPointSets 32 _ hfw]
  simp [eipWidthSum, hgw]

/-- A slice that succeeds lies within the array. -/
theorem bytesTake_bound {cd : Bytes} {i n : Nat} {b : Bytes} (h : bytesTake cd i n = some b) :
    i + n ≤ cd.size := by
  unfold bytesTake at h
  by_cases hh : i + n ≤ cd.size
  · exact hh
  · rw [ite_eq_right hh] at h
    cases h

/-- Within bounds, a slice succeeds and is the extracted sub-array. -/
theorem bytesTake_some_of_le {cd : Bytes} {i n : Nat} (h : i + n ≤ cd.size) :
    bytesTake cd i n = some (ByteArray.mk (cd.data.extract i (i + n))) := by
  unfold bytesTake
  rw [ite_eq_left h]

/-- Two calldata buffers whose 32-byte slices at `i` and `j` agree have the same word there. -/
theorem cdWord_eq_of_take_some {cd₁ cd₂ : Bytes} {i j : Nat} {b : Bytes}
    (h₁ : bytesTake cd₁ i 32 = some b) (h₂ : bytesTake cd₂ j 32 = some b) :
    cdWord cd₁ i = cdWord cd₂ j := by
  have hb₁ : i + 32 ≤ cd₁.size := bytesTake_bound h₁
  have hb₂ : j + 32 ≤ cd₂.size := bytesTake_bound h₂
  rw [cdWord_eq_bytesToNatBE_of_take hb₁, cdWord_eq_bytesToNatBE_of_take hb₂, h₁, h₂]

/-- `g1WordsOk` reads only the four words at offsets 0, 32, 64 and 96, so agreeing words give the
    same verdict. -/
theorem g1WordsOk_eq_of_cdWord_eq {cd₁ cd₂ : Bytes} {i j : Nat}
    (h0 : cdWord cd₁ i = cdWord cd₂ j)
    (h1 : cdWord cd₁ (i + 32) = cdWord cd₂ (j + 32))
    (h2 : cdWord cd₁ (i + 64) = cdWord cd₂ (j + 64))
    (h3 : cdWord cd₁ (i + 96) = cdWord cd₂ (j + 96)) :
    g1WordsOk cd₁ i = g1WordsOk cd₂ j := by
  unfold g1WordsOk
  dsimp only
  rw [h0, h1, h2, h3]

/-- Two buffers whose 128-byte slices at `i` and `j` agree give the same `g1WordsOk` verdict. -/
theorem g1WordsOk_eq_of_take_some {cd₁ cd₂ : Bytes} {i j : Nat} {b : Bytes}
    (h₁ : bytesTake cd₁ i 128 = some b) (h₂ : bytesTake cd₂ j 128 = some b) :
    g1WordsOk cd₁ i = g1WordsOk cd₂ j := by
  -- `g1WordsOk_eq_of_cdWord_eq` reduces the claim to the four words at offsets 0, 32, 64 and 96.
  -- Each 32-byte slice of either buffer at those offsets is the same slice of `b`
  -- (`bytesTake_bytesTake`, giving `hc0`–`hc3`), and equal slices give equal words
  -- (`cdWord_eq_of_take_some`).
  have hb₁ : i + 128 ≤ cd₁.size := bytesTake_bound h₁
  have hb₂ : j + 128 ≤ cd₂.size := bytesTake_bound h₂
  have hc0 : bytesTake cd₁ (i + 0) 32 = bytesTake cd₂ (j + 0) 32 := by
    rw [show i + 0 = i from rfl, show j + 0 = j from rfl]
    exact (bytesTake_bytesTake h₁ (i := 0) (n := 32) (by omega)).symm.trans
      (bytesTake_bytesTake h₂ (i := 0) (n := 32) (by omega))
  have hc1 : bytesTake cd₁ (i + 32) 32 = bytesTake cd₂ (j + 32) 32 :=
    (bytesTake_bytesTake h₁ (i := 32) (n := 32) (by omega)).symm.trans
      (bytesTake_bytesTake h₂ (i := 32) (n := 32) (by omega))
  have hc2 : bytesTake cd₁ (i + 64) 32 = bytesTake cd₂ (j + 64) 32 :=
    (bytesTake_bytesTake h₁ (i := 64) (n := 32) (by omega)).symm.trans
      (bytesTake_bytesTake h₂ (i := 64) (n := 32) (by omega))
  have hc3 : bytesTake cd₁ (i + 96) 32 = bytesTake cd₂ (j + 96) 32 :=
    (bytesTake_bytesTake h₁ (i := 96) (n := 32) (by omega)).symm.trans
      (bytesTake_bytesTake h₂ (i := 96) (n := 32) (by omega))
  have hex : ∀ (k : Nat), (k = 0 ∨ k = 32 ∨ k = 64 ∨ k = 96) →
      cdWord cd₁ (i + k) = cdWord cd₂ (j + k) := by
    intro k hk
    have htake : bytesTake cd₁ (i + k) 32 = bytesTake cd₂ (j + k) 32 := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
    have hbound : i + k + 32 ≤ cd₁.size := by omega
    rcases ht : bytesTake cd₁ (i + k) 32 with _ | b'
    · rw [bytesTake_some_of_le hbound] at ht
      cases ht
    · have hsame : bytesTake cd₂ (j + k) 32 = some b' := by
        rw [← htake]; exact ht
      exact cdWord_eq_of_take_some ht hsame
  exact g1WordsOk_eq_of_cdWord_eq (hex 0 (by omega)) (hex 32 (by omega))
    (hex 64 (by omega)) (hex 96 (by omega))



/-- A slot walk that succeeds on `proof` succeeds in the same way on any buffer `cd` that
    contains `proof` at offset `off`, with the cursor shifted by `off`, provided the walk stays
    inside `proof`. -/
theorem decodeSlots_shift {G : Type} (c : G1Codec G) (cd proof : Bytes) (off : Nat)
    (hsub : bytesTake cd off proof.size = some proof) :
    ∀ (slots : List WireSlot) (k : Nat),
      k + eipWidthSum slots ≤ proof.size →
      ∀ (ms : List (Msg (Fr p) G)) (cur : Nat),
        decodeSlots (p := p) c proof slots k = some (ms, cur) →
        decodeSlots (p := p) c cd slots (off + k) = some (ms, off + cur) := by
  -- Induction on the slot list, generalising the start `k`, the messages and the end cursor. The
  -- key facts are that the 128-byte G1 slice and the 32-byte scalar slice at `off + k` in `cd` are
  -- the slices at `k` in `proof` (`bytesTake_bytesTake` with `hsub`), so the G1 guard and the
  -- scalar word agree (`hg`, `hw`); the decoder then takes the same branch, and the induction
  -- hypothesis handles the rest at `k + width`.
  intro slots
  induction slots with
  -- (1) no slots: both walks return their start cursor
  | nil =>
      intro k hk ms cur h
      simp only [decodeSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [decodeSlots]
  | cons sl rest ih =>
      intro k hk ms cur h
      have hcdsize : off + proof.size ≤ cd.size := bytesTake_bound hsub
      cases sl with
      -- (2) a G1 slot: same guard and same 128 bytes, then the rest of the walk
      | g1 =>
        have hsum : eipWidthSum (WireSlot.g1 :: rest) = 128 + eipWidthSum rest := by
          rw [eipWidthSum_cons]; rfl
        have hk128 : k + 128 ≤ proof.size := by rw [hsum] at hk; omega
        have hkrest : k + 128 + eipWidthSum rest ≤ proof.size := by
          rw [hsum] at hk; omega
        have hg : g1WordsOk cd (off + k) = g1WordsOk proof k := by
          have hbt : bytesTake cd (off + k) g1EipWidth = bytesTake proof k g1EipWidth :=
            (bytesTake_bytesTake hsub (i := k) (n := 128) hk128).symm
          have hbound : off + k + 128 ≤ cd.size := by omega
          rcases ht : bytesTake cd (off + k) 128 with _ | b
          · rw [bytesTake_some_of_le hbound] at ht; cases ht
          · have hsame : bytesTake proof k g1EipWidth = some b := by
              rw [← hbt]; exact ht
            exact g1WordsOk_eq_of_take_some ht hsame
        have hbt : bytesTake cd (off + k) g1EipWidth = bytesTake proof k g1EipWidth :=
          (bytesTake_bytesTake hsub (i := k) (n := 128) hk128).symm
        unfold decodeSlots at h ⊢
        simp only [guard] at h ⊢
        by_cases hgp : g1WordsOk proof k = true
        · simp only [hg, hgp] at h ⊢
          simp only [hbt] at ⊢
          simp at h ⊢
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨b, _hb, h⟩ := h
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨Q, _hq, h⟩ := h
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨⟨ms0, cur0⟩, hrec, hpair⟩ := h
          simp only [Option.some.injEq, Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          rw [show off + k + g1EipWidth = off + (k + g1EipWidth) by omega,
            ih (k + g1EipWidth) hkrest ms0 cur0 hrec]
          simp [_hb, _hq]
        · simp only [hg, hgp] at h ⊢
          cases h
      -- (3) a scalar slot: same word, so the same `< p` test, then the rest of the walk
      | fr =>
        have hsum : eipWidthSum (WireSlot.fr :: rest) = 32 + eipWidthSum rest := by
          rw [eipWidthSum_cons]; rfl
        have hk32 : k + 32 ≤ proof.size := by rw [hsum] at hk; omega
        have hkrest : k + 32 + eipWidthSum rest ≤ proof.size := by
          rw [hsum] at hk; omega
        have hw : cdWord cd (off + k) = cdWord proof k := by
          have hbt : bytesTake cd (off + k) 32 = bytesTake proof k 32 :=
            (bytesTake_bytesTake hsub (i := k) (n := 32) hk32).symm
          have hbound : off + k + 32 ≤ cd.size := by omega
          rcases ht : bytesTake cd (off + k) 32 with _ | b
          · rw [bytesTake_some_of_le hbound] at ht; cases ht
          · have hsame : bytesTake proof k 32 = some b := by rw [← hbt]; exact ht
            exact cdWord_eq_of_take_some ht hsame
        unfold decodeSlots at h ⊢
        simp only [guard] at h ⊢
        simp only [hw] at h ⊢
        by_cases hlt : (cdWord proof k).toNat < p
        · simp only [hlt] at h ⊢
          simp at h ⊢
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨⟨ms0, cur0⟩, hrec, hpair⟩ := h
          simp only [Option.some.injEq, Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          rw [show off + k + 32 = off + (k + 32) by omega,
            ih (k + 32) hkrest ms0 cur0 hrec]
          simp
        · simp only [hlt] at h ⊢
          cases h


/-! ## The identity frame and word arithmetic for the G1 guard -/

/-- The low-first emitter's loop on the value 0 appends `len` zero bytes to its accumulator. -/
theorem natToBytesLowFirst_zero_go (len : Nat) (acc : Bytes) :
    (natToBytesLowFirst.go 0 len acc).data.toList =
      acc.data.toList ++ List.replicate len 0 := by
  -- Induction on `len`, generalising the accumulator. One step of the loop pushes the byte `0 % 256
  -- = 0`, and the induction hypothesis appends the remaining zeros.
  induction len generalizing acc with
  | zero => simp [natToBytesLowFirst.go]
  | succ k ih =>
      rw [show natToBytesLowFirst.go 0 (k + 1) acc =
            natToBytesLowFirst.go 0 k (acc.push (Nat.toUInt8 (0 % 256))) from rfl]
      rw [ih (acc.push (Nat.toUInt8 0))]
      rw [show (Nat.toUInt8 0 : UInt8) = 0 from rfl]
      rw [ByteArray.data_push, Array.toList_push]
      simp [List.replicate_succ, List.append_assoc]

/-- The big-endian encoding of 0 on `n` bytes is `n` zero bytes. -/
theorem natToBytesBE_zero (n : Nat) :
    natToBytesBE 0 n = bytesFromNats (List.replicate n 0) := by
  have h : (natToBytesLowFirst 0 n).data.toList = List.replicate n 0 := by
    have := natToBytesLowFirst_zero_go n Bytes.empty
    simpa [natToBytesLowFirst, Bytes.empty] using this
  unfold natToBytesBE bytesFromNats
  congr 1
  rw [← Array.toList_inj, h]
  simp

/-- Every in-bounds calldata word of an all-zero buffer is 0. -/
theorem cdWord_natToBytesBE_zero {i len : Nat} (h : i + 32 ≤ len) :
    cdWord (natToBytesBE 0 len) i = 0 := by
  -- The 32-byte slice at `i` of an all-zero buffer is the 32-byte encoding of 0
  -- (`natToBytesBE_zero`, `bytesTake_bytesFromNats`, and `drop`/`take` of a `replicate`). Its big-
  -- endian value is 0 by `bytesToNatBE_natToBytesBE`.
  have hsz : (natToBytesBE 0 len).size = len := by
    rw [natToBytesBE_zero, bytesFromNats_size, List.length_replicate]
  have hb : bytesTake (natToBytesBE 0 len) i 32 = some (natToBytesBE 0 32) := by
    rw [natToBytesBE_zero]
    rw [bytesTake_bytesFromNats (by rw [List.length_replicate]; omega)]
    congr 2
    rw [List.drop_replicate, List.take_replicate]
    rw [show min 32 (len - i) = 32 by omega]
    exact (natToBytesBE_zero 32).symm
  rw [cdWord_eq_bytesToNatBE_of_take (by rw [hsz]; omega), hb]
  simp only [Option.getD_some]
  rw [bytesToNatBE_natToBytesBE, Midfall.pow_256_32, Nat.zero_mod]
  rfl

/-- The all-zero 128-byte block (the encoding of the identity) passes `g1WordsOk`. -/
theorem g1WordsOk_natToBytesBE_zero : g1WordsOk (natToBytesBE 0 128) 0 = true := by
  have hpB : 0 < Midfall.Assumptions.pBase := by decide
  unfold g1WordsOk
  dsimp only
  rw [cdWord_natToBytesBE_zero (by omega : (0:Nat) + 32 ≤ 128),
    cdWord_natToBytesBE_zero (by omega : 0 + 32 + 32 ≤ 128),
    cdWord_natToBytesBE_zero (by omega : 0 + 64 + 32 ≤ 128),
    cdWord_natToBytesBE_zero (by omega : 0 + 96 + 32 ≤ 128)]
  simp [hpB]


/-- Taking a whole array from offset 0 gives the array. -/
theorem bytesTake_whole_size (b : Bytes) : bytesTake b 0 b.size = some b := by
  unfold bytesTake
  rw [ite_eq_left (by omega : 0 + b.size ≤ b.size)]
  congr 1
  apply ByteArray.ext
  rw [show 0 + b.size = b.size by omega,
    Array.extract_eq_self_of_le (by simp : b.data.size ≤ b.size)]

/-- Taking `n` bytes from offset 0 of an array of size `n` gives the array. -/
theorem bytesTake_whole_of_size {b : Bytes} {n : Nat} (h : b.size = n) :
    bytesTake b 0 n = some b := by
  rw [← h]
  exact bytesTake_whole_size b

/-- The 48-byte big-endian encoding of `z` is its high part (`z / 2^256`) on 16 bytes followed by
    its low part (`z % 2^256`) on 32 bytes. The bound `_hz` is not used by the proof. -/
theorem natToBytesBE_48_eq (z : Nat) (_hz : z < 2 ^ 384) :
    natToBytesBE z 48 = natToBytesBE (z / 2 ^ 256) 16 ++ natToBytesBE (z % 2 ^ 256) 32 := by
  -- `natToBytesBE_split` splits the encoding of `hi * 256^32 + lo` on `32 + 16` bytes into `hi` on
  -- 16 bytes and `lo` on 32 bytes. Take `hi = z / 2^256` and `lo = z % 2^256`, which is below
  -- `256^32`; `Nat.div_add_mod` recombines them into `z`.
  have hlo : z % 2 ^ 256 < 256 ^ 32 := by
    rw [Midfall.pow_256_32]; exact Nat.mod_lt _ (by decide)
  have h := natToBytesBE_split (z / 2 ^ 256) (z % 2 ^ 256) 32 hlo 16
  have hz' : z / 2 ^ 256 * 256 ^ 32 + z % 2 ^ 256 = z := by
    rw [Midfall.pow_256_32]
    have := Nat.div_add_mod z (2 ^ 256)
    rw [Nat.mul_comm] at this
    omega
  rw [hz', show 32 + 16 = 48 by omega] at h
  exact h

/-- Sixteen zero bytes followed by a 16-byte encoding of `hi < 2^128` is the 32-byte encoding of
    `hi`. -/
theorem natToBytesBE_zero16_combine (hi : Nat) (hhi : hi < 2 ^ 128) :
    natToBytesBE 0 16 ++ natToBytesBE hi 16 = natToBytesBE hi 32 := by
  have h := natToBytesBE_split 0 hi 16 (by rw [Midfall.pow_256_16]; exact hhi) 16
  rw [Nat.zero_mul, Nat.zero_add, show 16 + 16 = 32 by omega] at h
  exact h.symm

/-- The four calldata words of a concatenation of four 32-byte arrays are the big-endian values
    of the four arrays. -/
theorem cdWord_append4 (a b c d : Bytes) (ha : a.size = 32) (hb : b.size = 32)
    (hc : c.size = 32) (hd : d.size = 32) :
    cdWord (a ++ (b ++ (c ++ d))) 0 = BitVec.ofNat 256 (bytesToNatBE a) ∧
    cdWord (a ++ (b ++ (c ++ d))) 32 = BitVec.ofNat 256 (bytesToNatBE b) ∧
    cdWord (a ++ (b ++ (c ++ d))) 64 = BitVec.ofNat 256 (bytesToNatBE c) ∧
    cdWord (a ++ (b ++ (c ++ d))) 96 = BitVec.ofNat 256 (bytesToNatBE d) := by
  -- Compute the four 32-byte slices of the concatenation and read each word with
  -- `cdWord_eq_bytesToNatBE_of_take`. Each slice is found by stepping right past whole operands
  -- (`bytesTake_append_right`) and then left into the operand that contains it
  -- (`bytesTake_append_left`); `bytesTake_whole_of_size` finishes.
  -- (1) sizes of the suffixes and of the whole block
  have hbc : (b ++ (c ++ d)).size = 96 := by
    rw [ByteArray.size_append, ByteArray.size_append, hb, hc, hd]
  have hcd : (c ++ d).size = 64 := by rw [ByteArray.size_append, hc, hd]
  have hs : (a ++ (b ++ (c ++ d))).size = 128 := by
    rw [ByteArray.size_append, ha, hbc]
  -- (2) the four 32-byte slices are `a`, `b`, `c` and `d`
  have h0 : bytesTake (a ++ (b ++ (c ++ d))) 0 32 = some a := by
    rw [Midfall.bytesTake_append_left a (b ++ (c ++ d)) 0 32 (by rw [ha])]
    exact bytesTake_whole_of_size ha
  have h32 : bytesTake (a ++ (b ++ (c ++ d))) 32 32 = some b := by
    have h := Midfall.bytesTake_append_right a (b ++ (c ++ d)) 0 32 (by omega)
    rw [show a.size + 0 = 32 by rw [ha]] at h
    rw [h, Midfall.bytesTake_append_left b (c ++ d) 0 32 (by rw [hb])]
    exact bytesTake_whole_of_size hb
  have h64 : bytesTake (a ++ (b ++ (c ++ d))) 64 32 = some c := by
    have h := Midfall.bytesTake_append_right a (b ++ (c ++ d)) 32 32 (by omega)
    rw [show a.size + 32 = 64 by rw [ha]] at h
    rw [h]
    have h' := Midfall.bytesTake_append_right b (c ++ d) 0 32 (by omega)
    rw [show b.size + 0 = 32 by rw [hb]] at h'
    rw [h', Midfall.bytesTake_append_left c d 0 32 (by rw [hc])]
    exact bytesTake_whole_of_size hc
  have h96 : bytesTake (a ++ (b ++ (c ++ d))) 96 32 = some d := by
    have h := Midfall.bytesTake_append_right a (b ++ (c ++ d)) 64 32 (by omega)
    rw [show a.size + 64 = 96 by rw [ha]] at h
    rw [h]
    have h' := Midfall.bytesTake_append_right b (c ++ d) 32 32 (by omega)
    rw [show b.size + 32 = 64 by rw [hb]] at h'
    rw [h']
    have h'' := Midfall.bytesTake_append_right c d 0 32 (by omega)
    rw [show c.size + 0 = 32 by rw [hc]] at h''
    rw [h'']
    exact bytesTake_whole_of_size hd
  -- (3) read each word off its slice
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cdWord_eq_bytesToNatBE_of_take (by omega), h0]
    simp only [Option.getD_some]
  · rw [cdWord_eq_bytesToNatBE_of_take (by omega), h32]
    simp only [Option.getD_some]
  · rw [cdWord_eq_bytesToNatBE_of_take (by omega), h64]
    simp only [Option.getD_some]
  · rw [cdWord_eq_bytesToNatBE_of_take (by omega), h96]
    simp only [Option.getD_some]


/-- `natToBytesBE n len` has `len` bytes. -/
theorem natToBytesBE_size (n len : Nat) : (natToBytesBE n len).size = len := by
  unfold natToBytesBE
  rw [ByteArray.size]
  simp [Array.length_toList, Midfall.Assumptions.natToBytesLowFirst_size]

/-- A 128-byte block made of four 32-byte words passes `g1WordsOk` when both high words are below
    2^128 and both recombined coordinates are below `pBase`. -/
theorem g1WordsOk_words (a b c d : Bytes) (ha : a.size = 32) (hb : b.size = 32)
    (hc : c.size = 32) (hd : d.size = 32)
    (hxa : bytesToNatBE a < 2 ^ 128) (hyc : bytesToNatBE c < 2 ^ 128)
    (hx : bytesToNatBE a * 2 ^ 256 + bytesToNatBE b < Midfall.Assumptions.pBase)
    (hy : bytesToNatBE c * 2 ^ 256 + bytesToNatBE d < Midfall.Assumptions.pBase) :
    g1WordsOk (a ++ (b ++ (c ++ d))) 0 = true := by
  -- `cdWord_append4` gives the four words as the big-endian values of `a`, `b`, `c`, `d`. Each
  -- value is below 2^256 (`bytesToNatBE_lt_pow` with size 32), so the `BitVec.toNat` round trip is
  -- the identity (`hal`–`hdl`). After rewriting, `g1WordsOk` is the conjunction of the four
  -- hypotheses.
  obtain ⟨e0, e1, e2, e3⟩ := cdWord_append4 a b c d ha hb hc hd
  have hal : (BitVec.ofNat 256 (bytesToNatBE a)).toNat = bytesToNatBE a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hlt := bytesToNatBE_lt_pow a
    rwa [ha, Midfall.pow_256_32] at hlt
  have hbl : (BitVec.ofNat 256 (bytesToNatBE b)).toNat = bytesToNatBE b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hlt := bytesToNatBE_lt_pow b
    rwa [hb, Midfall.pow_256_32] at hlt
  have hcl : (BitVec.ofNat 256 (bytesToNatBE c)).toNat = bytesToNatBE c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hlt := bytesToNatBE_lt_pow c
    rwa [hc, Midfall.pow_256_32] at hlt
  have hdl : (BitVec.ofNat 256 (bytesToNatBE d)).toNat = bytesToNatBE d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hlt := bytesToNatBE_lt_pow d
    rwa [hd, Midfall.pow_256_32] at hlt
  unfold g1WordsOk
  dsimp only
  rw [e0, e1, e2, e3, hal, hbl, hcl, hdl]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hxa, hyc⟩, hx⟩, hy⟩

/-- Under the codec laws, the padded encoding of every point passes the contract's coordinate
    range check `g1WordsOk`. -/
theorem g1WordsOk_toEip {G : Type} [Group G] (c : G1Codec G)
    (hc : Midfall.Assumptions.G1CodecLaws c) (Q : G) :
    g1WordsOk (c.toEip Q) 0 = true := by
  -- The identity encodes to 128 zero bytes (`toEip_one`), which pass. Otherwise `eipShape` gives
  -- the frame `0^16 ‖ x ‖ 0^16 ‖ y` with `x, y < pBase < 2^384`; each `0^16 ‖ x` is re-split into
  -- the words `x / 2^256 < 2^128` and `x % 2^256` (`natToBytesBE_48_eq`,
  -- `natToBytesBE_zero16_combine`), and `g1WordsOk_words` checks the four words.
  -- (1) the identity: 128 zero bytes
  by_cases hQ : Q = 1
  · subst hQ
    rw [hc.toEip_one]
    exact g1WordsOk_natToBytesBE_zero
  -- (2) a point other than the identity: its frame, and bounds on the coordinates and their halves
  · obtain ⟨x, y, hx, hy, _hxy, hframe⟩ := hc.eipShape Q hQ
    have hpb384 : Midfall.Assumptions.pBase < 2 ^ 384 := by
      calc Midfall.Assumptions.pBase < 2 ^ 381 := by decide
        _ < 2 ^ 384 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by norm_num : 381 < 384)
    have hx384 : x < 2 ^ 384 := Nat.lt_trans hx hpb384
    have hy384 : y < 2 ^ 384 := Nat.lt_trans hy hpb384
    have hxh : x / 2 ^ 256 < 2 ^ 128 := by
      apply Nat.div_lt_of_lt_mul
      calc x < 2 ^ 384 := hx384
        _ = 2 ^ 128 * 2 ^ 256 := by rw [show 384 = 128 + 256 by norm_num, Nat.pow_add]
    have hyh : y / 2 ^ 256 < 2 ^ 128 := by
      apply Nat.div_lt_of_lt_mul
      calc y < 2 ^ 384 := hy384
        _ = 2 ^ 128 * 2 ^ 256 := by rw [show 384 = 128 + 256 by norm_num, Nat.pow_add]
    have hxl : x / 2 ^ 256 * 2 ^ 256 + x % 2 ^ 256 = x := by
      have := Nat.div_add_mod x (2 ^ 256)
      rw [Nat.mul_comm] at this
      exact this
    have hyl : y / 2 ^ 256 * 2 ^ 256 + y % 2 ^ 256 = y := by
      have := Nat.div_add_mod y (2 ^ 256)
      rw [Nat.mul_comm] at this
      exact this
    -- (3) re-split the frame into four 32-byte words
    have hxcoord : natToBytesBE 0 16 ++ natToBytesBE x 48 =
        natToBytesBE (x / 2 ^ 256) 32 ++ natToBytesBE (x % 2 ^ 256) 32 := by
      rw [natToBytesBE_48_eq x hx384, ← ByteArray.append_assoc,
        natToBytesBE_zero16_combine (x / 2 ^ 256) hxh]
    have hycoord : natToBytesBE 0 16 ++ natToBytesBE y 48 =
        natToBytesBE (y / 2 ^ 256) 32 ++ natToBytesBE (y % 2 ^ 256) 32 := by
      rw [natToBytesBE_48_eq y hy384, ← ByteArray.append_assoc,
        natToBytesBE_zero16_combine (y / 2 ^ 256) hyh]
    have hframe' : c.toEip Q =
        natToBytesBE (x / 2 ^ 256) 32 ++ (natToBytesBE (x % 2 ^ 256) 32 ++
          (natToBytesBE (y / 2 ^ 256) 32 ++ natToBytesBE (y % 2 ^ 256) 32)) := by
      rw [hframe]
      rw [show ((natToBytesBE 0 16 ++ natToBytesBE x 48) ++ natToBytesBE 0 16) ++
            natToBytesBE y 48 =
            (natToBytesBE 0 16 ++ natToBytesBE x 48) ++
              (natToBytesBE 0 16 ++ natToBytesBE y 48) from ByteArray.append_assoc]
      rw [hxcoord, hycoord, ByteArray.append_assoc]
    rw [hframe']
    -- (4) `g1WordsOk_words`, discharging its four bounds
    refine g1WordsOk_words _ _ _ _ (natToBytesBE_size _ _) (natToBytesBE_size _ _)
      (natToBytesBE_size _ _) (natToBytesBE_size _ _) ?_ ?_ ?_ ?_
    · have hlt : x / 2 ^ 256 < 2 ^ 256 := lt_trans hxh (by norm_num)
      rw [bytesToNatBE_natToBytesBE, Midfall.pow_256_32, Nat.mod_eq_of_lt hlt]
      exact hxh
    · have hlt : y / 2 ^ 256 < 2 ^ 256 := lt_trans hyh (by norm_num)
      rw [bytesToNatBE_natToBytesBE, Midfall.pow_256_32, Nat.mod_eq_of_lt hlt]
      exact hyh
    · have hlt : x / 2 ^ 256 < 2 ^ 256 := lt_trans hxh (by norm_num)
      have hlt2 : x % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
      rw [bytesToNatBE_natToBytesBE, bytesToNatBE_natToBytesBE, Midfall.pow_256_32,
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2, hxl]
      exact hx
    · have hlt : y / 2 ^ 256 < 2 ^ 256 := lt_trans hyh (by norm_num)
      have hlt2 : y % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
      rw [bytesToNatBE_natToBytesBE, bytesToNatBE_natToBytesBE, Midfall.pow_256_32,
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2, hyl]
      exact hy


/-! ## The proof walk: `decodeSlots` accepts the encoder's own bytes -/

/-- Reassociation of a four-way byte-array concatenation. -/
theorem append4' (a b c d : Bytes) : (a ++ (b ++ c)) ++ d = ((a ++ b) ++ c) ++ d := by
  rw [← ByteArray.append_assoc]

/-- Reassociation of a four-way byte-array concatenation to the right. -/
theorem append5 (a b c d : Bytes) : (a ++ (b ++ c)) ++ d = a ++ (b ++ (c ++ d)) := by
  rw [ByteArray.append_assoc, ByteArray.append_assoc]

/-- Reassociation of a left-nested four-way byte-array concatenation to the right. -/
theorem append6 (a b c d : Bytes) : ((a ++ b) ++ c) ++ d = a ++ (b ++ (c ++ d)) := by
  simp only [ByteArray.append_assoc]

/-- The empty byte array is a left identity for concatenation. -/
theorem bytesEmpty_append (a : Bytes) : Bytes.empty ++ a = a := by
  apply ByteArray.ext
  simp [Bytes.empty]

/-- The encoding of a message list with a head is the head's contract bytes followed by the
    encoding of the tail. -/
theorem encodeContractProof_cons {G : Type} (c : G1Codec G) (m : Msg (Fr p) G)
    (rest : List (Msg (Fr p) G)) :
    encodeContractProof c (m :: rest) = msgContractBytes c m ++ encodeContractProof c rest := by
  show (m :: rest).foldl (fun acc m => acc ++ msgContractBytes c m) Bytes.empty =
    msgContractBytes c m ++ encodeContractProof c rest
  rw [List.foldl_cons, bytesEmpty_append]
  exact encodeContractProof_go c rest (msgContractBytes c m)

/-- The first calldata word of the 32-byte encoding of `v < 2^256` is `v`. -/
theorem cdWord_natToBytesBE_32 {v : Nat} (hv : v < 2 ^ 256) :
    cdWord (natToBytesBE v 32) 0 = BitVec.ofNat 256 v := by
  rw [cdWord_eq_bytesToNatBE_of_take (by rw [natToBytesBE_size])]
  rw [bytesTake_whole_of_size (natToBytesBE_size v 32), Option.getD_some]
  rw [bytesToNatBE_natToBytesBE, Midfall.pow_256_32, Nat.mod_eq_of_lt hv]

/-- Under the codec laws and `p ≤ 2^256`, the slot walk over the encoder's own bytes, embedded
    between any `pre` and `post`, recovers the messages and ends right after them. -/
theorem decodeSlots_encode_from {G : Type} [Group G] (c : G1Codec G)
    (hc : Midfall.Assumptions.G1CodecLaws c) (hp : p ≤ 2 ^ 256) :
    ∀ (ms : List (Msg (Fr p) G)) (pre post : Bytes),
      decodeSlots c (pre ++ encodeContractProof c ms ++ post) (ms.map Msg.slot) pre.size =
        some (ms, pre.size + eipWidthSum (ms.map Msg.slot)) := by
  -- Induction on the message list, generalising `pre` and `post`. Each step reads the head's
  -- contract bytes at `pre.size` (`bytesTake_append_right` then `_left`), shows the decoder accepts
  -- them (G1: `g1WordsOk_toEip` and `ofEip_toEip`; scalar: the word is `sc.val < p`, which casts
  -- back to `sc`), and moves the head's bytes into `pre` to apply the induction hypothesis.
  intro ms
  induction ms with
  -- (1) no messages: the walk returns its start cursor
  | nil =>
      intro pre post
      simp [decodeSlots, encodeContractProof, eipWidthSum]
  | cons m rest ih =>
      intro pre post
      rw [encodeContractProof_cons]
      cases m with
      -- (2) a G1 message: the 128-byte block passes the guard and decodes to `Q`
      | g1 Q =>
          change decodeSlots c (pre ++ (c.toEip Q ++ encodeContractProof c rest) ++ post)
            (WireSlot.g1 :: rest.map Msg.slot) pre.size =
            some (Msg.g1 Q :: rest, pre.size + eipWidthSum (WireSlot.g1 :: rest.map Msg.slot))
          have hsz : (c.toEip Q).size = g1EipWidth := hc.eipWidth Q
          have hmid : pre ++ (c.toEip Q ++ encodeContractProof c rest) ++ post =
              pre ++ c.toEip Q ++ encodeContractProof c rest ++ post :=
            append4' pre (c.toEip Q) (encodeContractProof c rest) post
          have hpre : pre ++ (c.toEip Q ++ encodeContractProof c rest) ++ post =
              (pre ++ c.toEip Q) ++ encodeContractProof c rest ++ post :=
            append4' pre (c.toEip Q) (encodeContractProof c rest) post
          have htake : bytesTake (pre ++ (c.toEip Q ++ encodeContractProof c rest) ++ post)
              pre.size g1EipWidth = some (c.toEip Q) := by
            rw [hmid]
            rw [show pre ++ c.toEip Q ++ encodeContractProof c rest ++ post =
                pre ++ (c.toEip Q ++ (encodeContractProof c rest ++ post)) from
              append6 pre (c.toEip Q) (encodeContractProof c rest) post]
            have h := Midfall.bytesTake_append_right pre
              (c.toEip Q ++ (encodeContractProof c rest ++ post)) 0 g1EipWidth
              (by simp [ByteArray.size_append, hsz])
            rw [show pre.size + 0 = pre.size by omega] at h
            rw [h, Midfall.bytesTake_append_left (c.toEip Q)
              (encodeContractProof c rest ++ post) 0 g1EipWidth (by omega)]
            exact bytesTake_whole_of_size hsz
          have htake' : bytesTake (c.toEip Q) 0 g1EipWidth = some (c.toEip Q) :=
            bytesTake_whole_of_size hsz
          have hgw : g1WordsOk (pre ++ (c.toEip Q ++ encodeContractProof c rest) ++ post)
              pre.size = true := by
            rw [g1WordsOk_eq_of_take_some htake htake']
            exact g1WordsOk_toEip c hc Q
          unfold decodeSlots
          simp only [guard]
          simp [hgw, htake]
          rw [hc.ofEip_toEip Q]
          simp
          rw [show pre.size + g1EipWidth = (pre ++ c.toEip Q).size by
            rw [ByteArray.size_append, hsz]]
          rw [hpre]
          rw [ih (pre ++ c.toEip Q) post]
          have hs : eipWidthSum (WireSlot.g1 :: rest.map Msg.slot) =
              g1EipWidth + eipWidthSum (rest.map Msg.slot) := by
            rw [eipWidthSum_cons]; rfl
          rw [hs, ByteArray.size_append, hsz]
          simp
          omega
      -- (3) a scalar message: the word is the canonical value of `sc`
      | fr sc =>
          change decodeSlots c (pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post)
            (WireSlot.fr :: rest.map Msg.slot) pre.size =
            some (Msg.fr sc :: rest, pre.size + eipWidthSum (WireSlot.fr :: rest.map Msg.slot))
          have hsz : (frToInputBE sc).size = 32 := by
            unfold frToInputBE
            exact natToBytesBE_size sc.val 32
          have hmid : pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post =
              pre ++ (frToInputBE sc ++ (encodeContractProof c rest ++ post)) :=
            append5 pre (frToInputBE sc) (encodeContractProof c rest) post
          have htake : bytesTake (pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post)
              pre.size 32 = some (frToInputBE sc) := by
            rw [hmid]
            have h := Midfall.bytesTake_append_right pre
              (frToInputBE sc ++ (encodeContractProof c rest ++ post)) 0 32
              (by simp [ByteArray.size_append, hsz])
            rw [show pre.size + 0 = pre.size by omega] at h
            rw [h, Midfall.bytesTake_append_left (frToInputBE sc)
              (encodeContractProof c rest ++ post) 0 32 (by omega)]
            exact bytesTake_whole_of_size hsz
          have hw : cdWord (pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post)
              pre.size = BitVec.ofNat 256 sc.val := by
            rw [cdWord_eq_bytesToNatBE_of_take (by
              simp [ByteArray.size_append, hsz]; omega), htake]
            simp only [Option.getD_some]
            unfold frToInputBE
            rw [bytesToNatBE_natToBytesBE, Midfall.pow_256_32, Nat.mod_eq_of_lt]
            exact lt_of_lt_of_le (ZMod.val_lt sc) hp
          have hlt : (cdWord (pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post)
              pre.size).toNat < p := by
            rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt sc) hp)]
            exact ZMod.val_lt sc
          have hcast : Nat.cast (cdWord (pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post)
              pre.size).toNat = sc := by
            rw [hw, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt sc) hp)]
            exact ZMod.natCast_zmod_val sc
          have hpre : pre ++ (frToInputBE sc ++ encodeContractProof c rest) ++ post =
              (pre ++ frToInputBE sc) ++ encodeContractProof c rest ++ post :=
            append4' pre (frToInputBE sc) (encodeContractProof c rest) post
          unfold decodeSlots
          simp only [guard]
          rw [ite_eq_left hlt]
          simp only [hcast]
          rw [show pre.size + 32 = (pre ++ frToInputBE sc).size by
            rw [ByteArray.size_append, hsz]]
          rw [hpre]
          rw [ih (pre ++ frToInputBE sc) post]
          have hs : eipWidthSum (WireSlot.fr :: rest.map Msg.slot) =
              32 + eipWidthSum (rest.map Msg.slot) := by
            rw [eipWidthSum_cons]; rfl
          rw [hs, ByteArray.size_append, hsz]
          simp
          omega


/-! ## Tiling blocks and encoder sizes -/

def BlocksOk {α : Type} (l : List α) : Nat → List (Nat × List α) → Prop
  | _, [] => True
  | o, (w, b) :: rest => (l.drop o).take w = b ∧ b.length = w ∧ BlocksOk l (o + w) rest

/-- If `segs` tiles `l` from offset `o`, dropping `o` elements of `l` gives the tiles' contents
    followed by whatever lies after the last tile. -/
theorem drop_eq_flatten_blocks {α : Type} (l : List α) :
    ∀ (o : Nat) (segs : List (Nat × List α)), BlocksOk l o segs →
      l.drop o = (segs.map Prod.snd).flatten ++ l.drop (o + (segs.map Prod.fst).sum) := by
  -- Induction on the segment list, generalising the offset. For a segment `(w, b)` at `o`, split
  -- the dropped list at `w` (`take_append_drop`): the first part is `b` by the tiling, and the rest
  -- is `l` dropped at `o + w`, which the induction hypothesis rewrites.
  intro o segs
  induction segs generalizing o with
  | nil => intro _; simp
  | cons seg rest ih =>
      intro h
      obtain ⟨hb, hlen, hrest⟩ := h
      have hih := ih (o + seg.1) hrest
      rw [show (seg :: rest).map Prod.snd = seg.2 :: rest.map Prod.snd from rfl,
        show (seg :: rest).map Prod.fst = seg.1 :: rest.map Prod.fst from rfl,
        List.flatten_cons, List.sum_cons]
      rw [← List.take_append_drop seg.1 (l.drop o), List.drop_drop, hb, hih]
      rw [List.append_assoc]
      congr 2
      rw [Nat.add_assoc]

/-- Tilings compose: a tiling from `o` followed by a tiling from where it ends is a tiling of the
    concatenated segment lists. -/
theorem blocksOk_append {α : Type} (l : List α) :
    ∀ (s1 s2 : List (Nat × List α)) (o : Nat),
      BlocksOk l o s1 → BlocksOk l (o + (s1.map Prod.fst).sum) s2 →
      BlocksOk l o (s1 ++ s2) := by
  -- Induction on the first segment list, generalising the offset. The first segment's conditions
  -- carry over unchanged, and the second tiling's start `o + (w + sum rest)` is reassociated to `(o
  -- + w) + sum rest` before the induction hypothesis is applied.
  intro s1
  induction s1 with
  | nil => intro s2 o _ h2; exact h2
  | cons seg rest ih =>
      intro s2 o h1 h2
      obtain ⟨hb, hlen, hrest⟩ := h1
      refine ⟨hb, hlen, ?_⟩
      rw [show (List.map Prod.fst (seg :: rest)).sum =
          seg.1 + (List.map Prod.fst rest).sum from by simp] at h2
      have h2' : BlocksOk l (o + seg.1 + (rest.map Prod.fst).sum) s2 := by
        rw [Nat.add_assoc]
        exact h2
      exact ih s2 (o + seg.1) hrest h2'

/-- A single segment tiles `l` at `o` when it is the slice of `l` at `o` of its stated width. -/
theorem blocksOk_single {α : Type} (l : List α) (o w : Nat) (b : List α) :
    (l.drop o).take w = b → b.length = w → BlocksOk l o [(w, b)] := by
  intro h hl
  exact ⟨h, hl, trivial⟩

/-- A tiling from 0 whose widths add up to the length of `l` reconstructs `l` as the
    concatenation of its tiles. -/
theorem eq_flatten_of_blocks {α : Type} (l : List α) (segs : List (Nat × List α)) :
    BlocksOk l 0 segs → (segs.map Prod.fst).sum = l.length → l = (segs.map Prod.snd).flatten := by
  intro h hs
  have hd := drop_eq_flatten_blocks l 0 segs h
  rw [Nat.zero_add, hs, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil] at hd
  exact hd

/-- `bytesToNats b` has one element per byte of `b`. -/
theorem bytesToNats_length (b : Bytes) : (bytesToNats b).length = b.size := by
  unfold bytesToNats
  rw [List.length_map, Array.length_toList]
  rfl

/-- The size of the encoding is the sum of the sizes of the messages' contract bytes. -/
theorem encodeContractProof_size' {G : Type} (c : G1Codec G) (ms : List (Msg (Fr p) G)) :
    (encodeContractProof c ms).size = (ms.map (fun m => (msgContractBytes c m).size)).sum := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
      rw [encodeContractProof_cons, ByteArray.size_append, ih, List.map_cons, List.sum_cons]

/-- The bytes of the encoding are the concatenation of the bytes of each message's contract
    bytes. -/
theorem encodeContractProof_nats {G : Type} (c : G1Codec G) (ms : List (Msg (Fr p) G)) :
    bytesToNats (encodeContractProof c ms) =
      (ms.map (fun m => bytesToNats (msgContractBytes c m))).flatten := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
      rw [encodeContractProof_cons, bytesToNats_append, ih, List.map_cons, List.flatten_cons]

/-- The width sum of a plan's slots is the plan's repacked length. -/
theorem eipWidthSum_slots_eq_repackedLen (plan : RepackedProofLayoutPlan) :
    eipWidthSum plan.slots = plan.repackedLen := by
  rw [eipWidthSum_slots]
  unfold RepackedProofLayoutPlan.repackedLen Midfall.Generator.g1Bytes
  norm_num [g1EipWidth, Midfall.Generator.g1WordsCount, Midfall.Generator.wordBytes]

/-- Under the codec laws, the size of the encoding is the width sum of the messages' slots. -/
theorem encodeContractProof_size {G : Type} [Group G] (c : G1Codec G)
    (hc : Midfall.Assumptions.G1CodecLaws c) (ms : List (Msg (Fr p) G)) :
    (encodeContractProof c ms).size = eipWidthSum (ms.map Msg.slot) := by
  -- Induction on the message list; the size of the cons is the head's size plus the tail's. Case on
  -- the head: a G1 message has size `g1EipWidth` by the codec law `eipWidth`, a scalar has size 32
  -- by `natToBytesBE_size`, and each is its slot's width in `eipWidthSum_cons`.
  induction ms with
  | nil => rfl
  | cons m rest ih =>
      rw [encodeContractProof_cons, ByteArray.size_append, ih]
      cases m with
      | g1 Q =>
          rw [List.map_cons, show Msg.slot (Msg.g1 Q) = WireSlot.g1 from rfl,
            eipWidthSum_cons,
            show (msgContractBytes c (Msg.g1 Q)).size = g1EipWidth from hc.eipWidth Q,
            show slotEipWidth WireSlot.g1 = g1EipWidth from rfl]
      | fr sc =>
          rw [List.map_cons, show Msg.slot (Msg.fr sc) = WireSlot.fr from rfl,
            eipWidthSum_cons,
            show (msgContractBytes c (Msg.fr sc)).size = 32 from by
              unfold msgContractBytes frToInputBE
              exact natToBytesBE_size sc.val 32,
            show slotEipWidth WireSlot.fr = 32 from rfl]


/-- Dropping past the left operand of a list concatenation drops into the right operand. -/
theorem list_drop_offset_append {α : Type} (a b : List α) (j : Nat) :
    (a ++ b).drop (a.length + j) = b.drop j := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [show a.length + j - a.length = j by omega]

/-- Dropping exactly the left operand of a list concatenation leaves the right operand. -/
theorem list_drop_append_left {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_eq_nil_of_le (Nat.le_refl _),
    List.nil_append]

/-- Segments whose contents have their stated widths tile their own concatenation, placed after
    any prefix `a` and before any suffix `c`. -/
theorem blocksOk_of_prefix_flatten {α : Type} (a : List α)
    (segs : List (Nat × List α)) (c : List α)
    (hlen : ∀ s ∈ segs, s.2.length = s.1) :
    BlocksOk (a ++ (segs.map Prod.snd).flatten ++ c) a.length segs := by
  -- Induction on the segment list, generalising the prefix `a`. For the head `(w, b)` the slice of
  -- the list at `a.length` is `b` (drop the prefix, then take `w` of `b ++ …`); for the rest, move
  -- `b` into the prefix, so the offset becomes `(a ++ b).length`, and apply the induction
  -- hypothesis.
  induction segs generalizing a with
  | nil => trivial
  | cons seg rest ih =>
      obtain ⟨w, b⟩ := seg
      have hb : b.length = w := hlen (w, b) (by simp)
      have hrest : ∀ s ∈ rest, s.2.length = s.1 :=
        fun s hs => hlen s (List.mem_cons_of_mem _ hs)
      constructor
      · show (List.drop a.length (a ++ List.flatten (List.map Prod.snd ((w, b) :: rest)) ++ c)).take w = b
        have hsplit : a ++ List.flatten (List.map Prod.snd ((w, b) :: rest)) ++ c =
            a ++ (b ++ (List.flatten (List.map Prod.snd rest) ++ c)) := by
          simp [List.append_assoc]
        rw [hsplit, list_drop_append_left]
        rw [List.take_append_of_le_length (by rw [hb]), List.take_of_length_le (by rw [hb])]
      · constructor
        · exact hb
        · have hrec := ih (a ++ b) hrest
          rw [show a.length + w = (a ++ b).length by rw [List.length_append, hb]]
          rw [show a ++ List.flatten (List.map Prod.snd ((w, b) :: rest)) ++ c =
              (a ++ b) ++ List.flatten (List.map Prod.snd rest) ++ c by
            simp [List.append_assoc]]
          exact hrec

/-- In a tiling, each segment is the slice of `l` at its offset (the start plus the widths before
    it). -/
theorem blocksOk_get {α : Type} (l : List α) :
    ∀ (segs : List (Nat × List α)) (o : Nat), BlocksOk l o segs →
      ∀ (pre : List (Nat × List α)) (seg : Nat × List α) (post : List (Nat × List α)),
        segs = pre ++ seg :: post →
        (l.drop (o + (pre.map Prod.fst).sum)).take seg.1 = seg.2 := by
  -- Induction on the segment list, generalising the offset. If `pre` is empty the segment is the
  -- head, whose slice is the first tiling condition. Otherwise strip the head from both the segment
  -- list and `pre`, and apply the induction hypothesis at offset `o + w`; the sum of `pre`'s widths
  -- gains `w` on the right.
  intro segs
  induction segs with
  | nil =>
      intro o _ pre seg post h
      have hne : ([] : List (Nat × List α)) ≠ pre ++ seg :: post := by
        cases pre <;> simp
      exact absurd h hne
  | cons s rest ih =>
      intro o hb pre seg post h
      cases pre with
      | nil =>
          simp only [List.nil_append] at h
          injection h with h1 h2
          subst h1
          subst h2
          simpa using hb.1
      | cons p ps =>
          simp only [List.cons_append] at h
          injection h with h1 h2
          subst h1
          subst h2
          obtain ⟨hb1, hblen, hrest⟩ := hb
          have hpre := ih (o + s.1) hrest ps seg post rfl
          rw [show (List.map Prod.fst (s :: ps)).sum =
              s.1 + (List.map Prod.fst ps).sum by simp]
          rw [show o + (s.1 + (List.map Prod.fst ps).sum) =
              o + s.1 + (List.map Prod.fst ps).sum by omega]
          exact hpre


/-- `calldataOf` written out as one list of byte values: selector, two head words, the proof
    length word, the proof bytes, the instance count and the instance words. -/
theorem calldataOf_eq {G : Type} (c : G1Codec G) (ms : List (Msg (Fr p) G))
    (inst : List Word256) :
    calldataOf c ms inst = bytesFromNats (bytesToNats Midfall.Generator.fnSigVerifyProof
      ++ toU256BeBytes 0x40
      ++ toU256BeBytes (0x40 + 0x20 + (encodeContractProof c ms).size)
      ++ toU256BeBytes (encodeContractProof c ms).size
      ++ bytesToNats (encodeContractProof c ms)
      ++ toU256BeBytes inst.length
      ++ inst.flatMap (fun w => toU256BeBytes w.toNat)) := by
  unfold calldataOf encodeCalldataRaw Midfall.Generator.encodeCalldata
  simp only [List.append_assoc]


/-- The 32-byte encodings of a list of words have 32 bytes per word. -/
theorem flatMap_toU256_length (l : List Word256) :
    (l.flatMap (fun w => toU256BeBytes w.toNat)).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, toU256BeBytes_length, ih, List.length_cons]
      ring

/-- The `i`-th 32-byte slice of the concatenated encodings of a word list is the encoding of the
    `i`-th word. -/
theorem flatMap_toU256_getElem (l : List Word256) :
    ∀ (i : Nat) (hi : i < l.length),
      ((l.flatMap (fun w => toU256BeBytes w.toNat)).drop (32 * i)).take 32 =
        toU256BeBytes (l[i].toNat) := by
  -- Induction on the word list, generalising the index. Index 0 is the first 32-byte block. For
  -- index `k + 1`, the first block has length 32, so dropping `32 + 32 * k` drops it and then `32 *
  -- k` into the rest, and the induction hypothesis applies.
  induction l with
  | nil =>
      intro i hi
      simp at hi
  | cons w ws ih =>
      intro i hi
      cases i with
      | zero =>
          rw [List.flatMap_cons, show 32 * 0 = 0 by omega, List.drop_zero,
            List.take_append_of_le_length (by rw [toU256BeBytes_length]),
            List.take_of_length_le (by rw [toU256BeBytes_length])]
          simp
      | succ k =>
          rw [List.flatMap_cons, show 32 * (k + 1) = 32 + 32 * k by ring, List.drop_append]
          have hk : k < ws.length := by simpa using hi
          rw [List.drop_eq_nil_of_le (by rw [toU256BeBytes_length]; omega), List.nil_append]
          rw [show 32 + 32 * k - (toU256BeBytes w.toNat).length = 32 * k by
            rw [toU256BeBytes_length]; omega]
          simpa [List.getElem_cons_succ] using ih k hk


/-- Reassociation of a seven-way list concatenation to the left. -/
theorem assoc7 {α : Type} (a b c d e f g : List α) :
    a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) = a ++ b ++ c ++ d ++ e ++ f ++ g := by
  simp only [List.append_assoc]

/-- Reassociation of a seven-way list concatenation that splits off the last part. -/
theorem assoc7_split {α : Type} (a b c d e f g : List α) :
    a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) =
      (a ++ (b ++ (c ++ (d ++ (e ++ f))))) ++ g := by
  simp only [List.append_assoc]

/-- Reassociation of a seven-way list concatenation that splits it after the fourth part. -/
theorem assoc7_split2 {α : Type} (a b c d e f g : List α) :
    a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g))))) =
      (a ++ (b ++ (c ++ d))) ++ (e ++ (f ++ g)) := by
  simp only [List.append_assoc]

set_option maxHeartbeats 2000000 in
/-- **`decodeCalldata` inverts `calldataOf`.** Decoding the calldata of a message list that has
    the layout's slot shape, with canonical public-input words, returns the messages and the
    words. Hypotheses, each needed:
    * hL / hlen / hend - the layout must be at the ABI pointer and self-consistent (a layout
      built by the generator from a protocol satisfies them; that construction is not in this
      tree).
    * hc : G1CodecLaws c - eipShape and toEip_one make every G1 message pass
      g1WordsOk, and ofEip_toEip recovers the point from those bytes.
    * hshape - the message list has the layout's slot shape.
    * hinst / hp - the instance words are canonical and p <= 2^256 (the .fr slot is
      encoded by frToInputBE, which truncates at 2^256).
    * hbound - the ABI length words are u256 words, so `toU256BeBytes` truncates
      `proof.size` and `inst.length` at 2^256; without a bound on the proof region the
      decoder's length-word guard compares the truncated word with the untruncated
      `L.proofLen`. Every EVM calldata satisfies it.
    Nothing else in the tree uses this theorem at present. -/
theorem calldata_roundtrip {G₁ : Type} [Group G₁]
    (hp : p ≤ 2 ^ 256) (L : ProofCalldataLayout)
    (hL : L.proofCptr = Midfall.Generator.abiVerifyProofProofCptr)
    (hlen : L.proofLen = (RepackedProofLayoutPlan.fromProofLayout L).repackedLen)
    (hend : L.proofEnd = L.proofCptr + L.proofLen)
    (c : G1Codec G₁) (hc : Midfall.Assumptions.G1CodecLaws c)
    (ms : List (Msg (Fr p) G₁))
    (hshape : ms.map Msg.slot = (RepackedProofLayoutPlan.fromProofLayout L).slots)
    (numInstances : Nat) (inst : List Word256) (hn : inst.length = numInstances)
    (hinst : ∀ w ∈ inst, w.toNat < p)
    (hbound : L.proofEnd + 32 + 32 * numInstances < 2 ^ 256) :
    decodeCalldata (p := p) L numInstances c (calldataOf c ms inst) =
      some (ms, inst.toArray) := by
  -- Write the calldata as one byte list `Ln` of seven pieces (`calldataOf_eq`) and read each guard
  -- of `decodeCalldata` off its slice: the selector, the head words (`cdWord_bytesFromNats`;
  -- `hbound` keeps lengths below 2^256), the size, the proof region (`decodeSlots_encode_from` on
  -- the split `pre ++ P ++ post`) and the instance words (`flatMap_toU256_getElem`). Then pass the
  -- guards.
  -- (1) name the seven pieces of `calldataOf` as byte lists and compute their lengths
  let P := encodeContractProof c ms
  let S := bytesToNats Midfall.Generator.fnSigVerifyProof
  let W0 := toU256BeBytes 0x40
  let W1 := toU256BeBytes (0x40 + 0x20 + P.size)
  let W2 := toU256BeBytes P.size
  let PN := bytesToNats P
  let Wn := toU256BeBytes inst.length
  let IN := inst.flatMap (fun w => toU256BeBytes w.toNat)
  let Ln := S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN)))))
  have hPsize : P.size = L.proofLen := by
    dsimp only [P]
    rw [encodeContractProof_size c hc ms, hshape, eipWidthSum_slots_eq_repackedLen, hlen]
  have hcptr : L.proofCptr = 100 := by rw [hL]; decide
  have hpend : L.proofEnd = 100 + P.size := by rw [hend, hcptr, hPsize]
  have hPlt : P.size < 2 ^ 256 := by
    rw [hPsize]
    omega
  have hNlt : numInstances < 2 ^ 256 := by omega
  have hS : S.length = 4 := by decide
  have hW0 : W0.length = 32 := toU256BeBytes_length _
  have hW1 : W1.length = 32 := toU256BeBytes_length _
  have hW2 : W2.length = 32 := toU256BeBytes_length _
  have hPN : PN.length = P.size := bytesToNats_length _
  have hWn : Wn.length = 32 := toU256BeBytes_length _
  have hIN : IN.length = 32 * inst.length := flatMap_toU256_length _
  have hLnlen : Ln.length = 100 + P.size + 32 + 32 * inst.length := by
    rw [show Ln = S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) from rfl]
    simp only [List.length_append, hS, hW0, hW1, hW2, hPN, hWn, hIN]
    omega
  have hcd : calldataOf c ms inst = bytesFromNats Ln := by
    rw [calldataOf_eq]
    apply congrArg bytesFromNats
    dsimp only [Ln, P, S, W0, W1, W2, PN, Wn, IN]
    exact (assoc7 _ _ _ _ _ _ _).symm
  -- (2) the slice of `Ln` under each head word
  have htake0 : (Ln.drop 0).take 4 = S := by
    show (Ln.take 4) = S
    rw [show Ln = S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) from rfl,
      List.take_append_of_le_length (by rw [hS]), List.take_of_length_le (by rw [hS])]
  have htake4 : (Ln.drop 4).take 32 = W0 := by
    have h : Ln = S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) := rfl
    rw [h, show 4 = S.length from hS.symm, list_drop_append_left]
    rw [List.take_append_of_le_length (by rw [hW0]), List.take_of_length_le (by rw [hW0])]
  have htake24 : (Ln.drop 0x24).take 32 = W1 := by
    rw [show Ln = S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) from rfl]
    rw [show 0x24 = S.length + W0.length by rw [hS, hW0]]
    rw [← List.drop_drop (i := W0.length) (j := S.length)]
    rw [list_drop_append_left, list_drop_append_left]
    rw [List.take_append_of_le_length (by rw [hW1]), List.take_of_length_le (by rw [hW1])]
  have htake44 : (Ln.drop 0x44).take 32 = W2 := by
    rw [show Ln = S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) from rfl]
    rw [show 0x44 = S.length + W0.length + W1.length by rw [hS, hW0, hW1]]
    rw [show S.length + W0.length + W1.length = (S.length + W0.length) + W1.length by omega]
    rw [← List.drop_drop (i := W1.length) (j := S.length + W0.length)]
    rw [show S.length + W0.length = S.length + W0.length by rfl]
    rw [← List.drop_drop (i := W0.length) (j := S.length)]
    rw [list_drop_append_left, list_drop_append_left, list_drop_append_left]
    rw [List.take_append_of_le_length (by rw [hW2]), List.take_of_length_le (by rw [hW2])]
  have htakePen : (Ln.drop L.proofEnd).take 32 = Wn := by
    rw [show Ln = S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) from rfl]
    have hprelen : S.length + W0.length + W1.length + W2.length + PN.length = L.proofEnd := by
      rw [hS, hW0, hW1, hW2, hPN, hpend]
    rw [show L.proofEnd = S.length + W0.length + W1.length + W2.length + PN.length from hprelen.symm]
    rw [show S.length + W0.length + W1.length + W2.length + PN.length =
      (((S.length + W0.length) + W1.length) + W2.length) + PN.length by omega]
    rw [← List.drop_drop (i := PN.length) (j := ((S.length + W0.length) + W1.length) + W2.length)]
    rw [← List.drop_drop (i := W2.length) (j := (S.length + W0.length) + W1.length)]
    rw [← List.drop_drop (i := W1.length) (j := S.length + W0.length)]
    rw [← List.drop_drop (i := W0.length) (j := S.length)]
    rw [list_drop_append_left, list_drop_append_left, list_drop_append_left, list_drop_append_left,
      list_drop_append_left]
    rw [List.take_append_of_le_length (by rw [hWn]), List.take_of_length_le (by rw [hWn])]
  -- (3) the selector
  have hsel : bytesTake (calldataOf c ms inst) 0 4 = some Midfall.Generator.fnSigVerifyProof := by
    rw [hcd, bytesTake_bytesFromNats (by rw [hLnlen]; omega)]
    simp only [htake0]
    simp [S, bytesFromNats_bytesToNats]
  -- (4) the head words (offset, proof pointer, proof length, instance count) and the size
  have hw4 : (cdWord (calldataOf c ms inst) 4).toNat = 0x40 := by
    rw [hcd, cdWord_bytesFromNats htake4 (by rw [hLnlen]; omega)]
    norm_num
  have hw24 : (cdWord (calldataOf c ms inst) 0x24).toNat = L.proofEnd - 4 := by
    rw [hcd, cdWord_bytesFromNats htake24 (by rw [hLnlen]; omega)]
    rw [Nat.mod_eq_of_lt (by omega : 0x40 + 0x20 + P.size < 2 ^ 256)]
    rw [hpend]
    omega
  have hw44 : (cdWord (calldataOf c ms inst) 0x44).toNat = L.proofLen := by
    rw [hcd, cdWord_bytesFromNats htake44 (by rw [hLnlen]; omega)]
    rw [Nat.mod_eq_of_lt hPlt]
    exact hPsize
  have hwPen : (cdWord (calldataOf c ms inst) L.proofEnd).toNat = numInstances := by
    rw [hcd, cdWord_bytesFromNats htakePen (by rw [hLnlen]; omega)]
    rw [hn, Nat.mod_eq_of_lt hNlt]
  have hsize : (calldataOf c ms inst).size = L.proofEnd + 32 + 32 * numInstances := by
    rw [hcd, bytesFromNats_size, hLnlen, hpend, hn]
  -- (5) the proof walk: split the calldata as `pre ++ P ++ post` and use `decodeSlots_encode_from`
  have hwalk : decodeSlots c (calldataOf c ms inst)
      (RepackedProofLayoutPlan.fromProofLayout L).slots L.proofCptr = some (ms, L.proofEnd) := by
    let pre := bytesFromNats (S ++ (W0 ++ (W1 ++ W2)))
    let post := bytesFromNats (Wn ++ IN)
    have hpre : pre.size = L.proofCptr := by
      rw [show pre = bytesFromNats (S ++ (W0 ++ (W1 ++ W2))) from rfl, bytesFromNats_size]
      simp [hS, hW0, hW1, hW2, hcptr]
    have hsplit : calldataOf c ms inst = pre ++ P ++ post := by
      rw [hcd]
      have hLn : Ln = (S ++ (W0 ++ (W1 ++ W2))) ++ (PN ++ (Wn ++ IN)) :=
        assoc7_split2 _ _ _ _ _ _ _
      rw [hLn, bytesFromNats_append (S ++ (W0 ++ (W1 ++ W2))) (PN ++ (Wn ++ IN)),
        bytesFromNats_append PN (Wn ++ IN), bytesFromNats_bytesToNats]
      simp only [P, pre, post]
      exact (ByteArray.append_assoc (a := pre) (b := P) (c := post)).symm
    have hw := decodeSlots_encode_from c hc hp ms pre post
    rw [hsplit, ← hshape]
    rw [show L.proofCptr = pre.size from hpre.symm]
    rw [hw]
    have hcur : pre.size + eipWidthSum (ms.map Msg.slot) = L.proofEnd := by
      rw [hpre, hcptr, show eipWidthSum (ms.map Msg.slot) = P.size from
        (encodeContractProof_size c hc ms).symm, hpend]
    rw [hcur]
  -- (6) the instance words read back as `inst`
  have hrange : (List.range numInstances).map
      (fun i => cdWord (calldataOf c ms inst) (L.proofEnd + 32 + 32 * i)) = inst := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range]
      apply BitVec.eq_of_toNat_eq
      have htakei : (Ln.drop (L.proofEnd + 32 + 32 * i)).take 32 =
          toU256BeBytes (inst[i].toNat) := by
        have hLn : Ln = (S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ Wn))))) ++ IN :=
          assoc7_split _ _ _ _ _ _ _
        rw [hLn]
        have hprelen : (S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ Wn))))).length =
            L.proofEnd + 32 := by
          simp only [List.length_append, hS, hW0, hW1, hW2, hPN, hWn]
          rw [hpend]
          omega
        rw [show L.proofEnd + 32 + 32 * i =
            (S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ Wn))))).length + 32 * i from by
          rw [hprelen]]
        rw [list_drop_offset_append]
        exact flatMap_toU256_getElem inst i h2
      have hcw : (cdWord (calldataOf c ms inst) (L.proofEnd + 32 + 32 * i)).toNat =
          inst[i].toNat := by
        rw [hcd, cdWord_bytesFromNats htakei (by rw [hLnlen]; omega)]
        rw [Nat.mod_eq_of_lt (BitVec.isLt inst[i])]
      rw [hcw]
  -- (7) close: discharge `decodeCalldata`'s guards in order
  unfold decodeCalldata
  simp only [guard]
  rw [ite_eq_left (by rw [hsel]; rfl)]
  rw [ite_eq_left (by rw [hL]; simp)]
  rw [ite_eq_left (by rw [hend]; simp)]
  rw [ite_eq_left (by rw [hw4, hw24]; simp)]
  rw [ite_eq_left (by rw [hw44]; simp)]
  rw [ite_eq_left (by rw [hwPen]; simp)]
  rw [ite_eq_left (by rw [hsize]; simp)]
  rw [hwalk]
  rw [hrange]
  have hall : inst.all (fun w => decide (w.toNat < p)) = true :=
    List.all_eq_true.mpr (fun w hw => decide_eq_true (hinst w hw))
  rw [hall]
  simp





/-- Extracting `n + m` elements is extracting `n` and then the next `m`. -/
theorem Array.extract_add {α : Type} (as : Array α) (i n m : Nat) :
    as.extract i (i + n + m) = as.extract i (i + n) ++ as.extract (i + n) (i + n + m) := by
  apply Array.toList_inj.mp
  rw [Array.toList_extract, Array.toList_append, Array.toList_extract, Array.toList_extract,
    List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop]
  rw [show i + n - i = n by omega, show i + n + m - i = n + m by omega,
    show i + n + m - (i + n) = m by omega]
  rw [List.take_add, List.drop_drop]

/-- Two adjacent successful slices combine into one slice of the summed length. -/
theorem bytesTake_add {cd : Bytes} {i n m : Nat} {b1 b2 : Bytes}
    (h1 : bytesTake cd i n = some b1) (h2 : bytesTake cd (i + n) m = some b2) :
    bytesTake cd i (n + m) = some (b1 ++ b2) := by
  -- Both slices succeed, so both are extracts of `cd` (`hb1`, `hb2`), and the combined slice is in
  -- bounds. `Array.extract_add` splits the combined extract at `i + n` into the two.
  have hn : i + n ≤ cd.size := bytesTake_bound h1
  have hm : i + n + m ≤ cd.size := by
    have := bytesTake_bound h2
    omega
  have hb1 : b1 = ByteArray.mk (cd.data.extract i (i + n)) := by
    unfold bytesTake at h1
    rw [ite_eq_left hn] at h1
    cases h1
    rfl
  have hb2 : b2 = ByteArray.mk (cd.data.extract (i + n) (i + n + m)) := by
    unfold bytesTake at h2
    rw [ite_eq_left (by omega)] at h2
    cases h2
    rfl
  unfold bytesTake
  rw [ite_eq_left (by omega)]
  congr 1
  rw [hb1, hb2]
  apply ByteArray.ext
  rw [ByteArray.data_append]
  rw [show i + (n + m) = i + n + m by omega]
  exact Array.extract_add cd.data i n m

/-- A zero-length slice at an in-bounds offset is the empty array. -/
theorem bytesTake_zero_of_le {cd : Bytes} {i : Nat} (h : i ≤ cd.size) :
    bytesTake cd i 0 = some Bytes.empty := by
  unfold bytesTake
  rw [ite_eq_left (by omega : i + 0 ≤ cd.size)]
  congr 1
  apply ByteArray.ext
  rw [Array.extract_eq_empty_of_le (by simp : min (i + 0) cd.data.size ≤ i)]
  rfl

/-- One G1 step of the slot walk: when the guard, the slice and the point decoding succeed, the
    walk returns the point followed by what the rest of the walk returns. -/
theorem decodeSlots_g1_step {G : Type} (c : G1Codec G) (cd : Bytes) (rest : List WireSlot)
    (cur : Nat) (b : Bytes) (Q : G) (ms : List (Msg (Fr p) G)) (cur' : Nat)
    (hg : g1WordsOk cd cur = true) (hb : bytesTake cd cur g1EipWidth = some b)
    (hq : c.ofEip? b = some Q)
    (hrec : decodeSlots (p := p) c cd rest (cur + g1EipWidth) = some (ms, cur')) :
    decodeSlots (p := p) c cd (WireSlot.g1 :: rest) cur = some (Msg.g1 Q :: ms, cur') := by
  unfold decodeSlots
  simp [guard, hg, hb, hq, hrec]

/-- A G1 slot whose words fail `g1WordsOk` stops the walk. -/
theorem decodeSlots_g1_none {G : Type} (c : G1Codec G) (cd : Bytes) (rest : List WireSlot)
    (cur : Nat) (hg : ¬ g1WordsOk cd cur = true) :
    decodeSlots (p := p) c cd (WireSlot.g1 :: rest) cur = none := by
  unfold decodeSlots
  simp [guard, hg]

/-- A G1 slot whose 128-byte slice is out of bounds stops the walk. -/
theorem decodeSlots_g1_none_take {G : Type} (c : G1Codec G) (cd : Bytes) (rest : List WireSlot)
    (cur : Nat) (hg : g1WordsOk cd cur = true) (hb : bytesTake cd cur g1EipWidth = none) :
    decodeSlots (p := p) c cd (WireSlot.g1 :: rest) cur = none := by
  unfold decodeSlots
  simp [guard, hg, hb]

/-- A G1 slot whose bytes the codec does not decode stops the walk. -/
theorem decodeSlots_g1_none_ofEip {G : Type} (c : G1Codec G) (cd : Bytes) (rest : List WireSlot)
    (cur : Nat) (b : Bytes) (hg : g1WordsOk cd cur = true)
    (hb : bytesTake cd cur g1EipWidth = some b) (hq : c.ofEip? b = none) :
    decodeSlots (p := p) c cd (WireSlot.g1 :: rest) cur = none := by
  unfold decodeSlots
  simp [guard, hg, hb, hq]

/-- One scalar step of the slot walk: a word below `p` becomes a scalar message, followed by what
    the rest of the walk returns. -/
theorem decodeSlots_fr_step {G : Type} (c : G1Codec G) (cd : Bytes) (rest : List WireSlot)
    (cur : Nat) (ms : List (Msg (Fr p) G)) (cur' : Nat)
    (hlt : (cdWord cd cur).toNat < p)
    (hrec : decodeSlots (p := p) c cd rest (cur + 32) = some (ms, cur')) :
    decodeSlots (p := p) c cd (WireSlot.fr :: rest) cur =
      some (Msg.fr (Nat.cast (cdWord cd cur).toNat) :: ms, cur') := by
  unfold decodeSlots
  simp [guard, hlt, hrec]

/-- A scalar slot holding a word at or above `p` stops the walk. -/
theorem decodeSlots_fr_none {G : Type} (c : G1Codec G) (cd : Bytes) (rest : List WireSlot)
    (cur : Nat) (hlt : ¬ (cdWord cd cur).toNat < p) :
    decodeSlots (p := p) c cd (WireSlot.fr :: rest) cur = none := by
  unfold decodeSlots
  simp [guard, hlt]

set_option maxHeartbeats 800000 in
/-- Under the decoder-first codec law, whatever the slot walk accepts within the buffer is, byte
    for byte, the encoder's output for the messages it returns, read at the starting cursor, and
    the walk ends right after it. -/
theorem decodeSlots_encode {G : Type} (c : G1Codec G) (hc : c.eipRoundtrip) (cd : Bytes) :
    ∀ (slots : List WireSlot) (cur : Nat) (ms : List (Msg (Fr p) G)) (cur' : Nat),
      decodeSlots c cd slots cur = some (ms, cur') →
      cur' ≤ cd.size →
      bytesTake cd cur (encodeContractProof c ms).size = some (encodeContractProof c ms) ∧
        cur' = cur + (encodeContractProof c ms).size := by
  -- Induction on the slot list, generalising the cursor, the messages and the end cursor. For each
  -- slot, case on every way the step can fail (each contradicts `h`), and in the success case: the
  -- head's bytes are the encoder's (G1: `hc` turns the accepted block `b` into `toEip Q`; scalar:
  -- the 32-byte slice is `natToBytesBE v 32`), the induction hypothesis covers the rest, and
  -- `bytesTake_add` glues the head's slice to the rest's.
  intro slots
  induction slots with
  -- (1) no slots: the encoding is empty and the cursor does not move
  | nil =>
      intro cur ms cur' h hbound
      simp only [decodeSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, rfl⟩
      refine bytesTake_zero_of_le ?_
      simpa using hbound
  | cons sl rest ih =>
      intro cur ms cur' h hbound
      cases sl with
      -- (2) a G1 slot: the accepted 128 bytes are `toEip Q` by `hc`
      | g1 =>
          by_cases hg : g1WordsOk cd cur = true
          · cases hb : bytesTake cd cur g1EipWidth with
            | none =>
                rw [decodeSlots_g1_none_take (p := p) c cd rest cur hg hb] at h
                cases h
            | some b =>
                cases hq : c.ofEip? b with
                | none =>
                    rw [decodeSlots_g1_none_ofEip (p := p) c cd rest cur b hg hb hq] at h
                    cases h
                | some Q =>
                    cases hrec : decodeSlots (p := p) c cd rest (cur + g1EipWidth) with
                    | none =>
                        have hnone : decodeSlots (p := p) c cd (WireSlot.g1 :: rest) cur = none := by
                          unfold decodeSlots
                          simp [guard, hg, hb, hrec]
                        rw [hnone] at h
                        cases h
                    | some p =>
                        obtain ⟨ms0, cur0⟩ := p
                        rw [decodeSlots_g1_step (p := p) c cd rest cur b Q ms0 cur0 hg hb hq hrec] at h
                        obtain ⟨hms, hcurp⟩ := Prod.mk.inj (Option.some.inj h)
                        subst hms
                        subst hcurp
                        have hbsize : b.size = g1EipWidth := bytesTake_size hb
                        have hQ : c.toEip Q = b := hc b Q hq
                        have hsize : (encodeContractProof c (Msg.g1 Q :: ms0)).size =
                            g1EipWidth + (encodeContractProof c ms0).size := by
                          rw [encodeContractProof_cons, ByteArray.size_append]
                          rw [show (msgContractBytes c (Msg.g1 Q)).size = g1EipWidth from by
                            show (c.toEip Q).size = g1EipWidth
                            rw [hQ]; exact hbsize]
                        obtain ⟨hrecTake, hrecCur⟩ := ih (cur + g1EipWidth) ms0 cur0 hrec hbound
                        have hcurHead : cur + g1EipWidth ≤ cd.size := by
                          rw [hrecCur] at hbound
                          omega
                        have hhead : bytesTake cd cur g1EipWidth = some (c.toEip Q) := by
                          rw [hQ]; exact hb
                        have hcomb := bytesTake_add hhead hrecTake
                        refine ⟨?_, ?_⟩
                        · rw [encodeContractProof_cons, ByteArray.size_append,
                            show (msgContractBytes c (Msg.g1 Q)).size = g1EipWidth from by
                              show (c.toEip Q).size = g1EipWidth
                              rw [hQ]; exact hbsize,
                            show msgContractBytes c (Msg.g1 Q) = c.toEip Q from rfl]
                          exact hcomb
                        · rw [hrecCur, hsize]
                          omega
          · rw [decodeSlots_g1_none (p := p) c cd rest cur hg] at h
            cases h
      -- (3) a scalar slot: the accepted 32 bytes are the encoding of the word's value
      | fr =>
          by_cases hlt : (cdWord cd cur).toNat < p
          · cases hrec : decodeSlots (p := p) c cd rest (cur + 32) with
            | none =>
                have hnone : decodeSlots (p := p) c cd (WireSlot.fr :: rest) cur = none := by
                  unfold decodeSlots
                  simp [guard, hlt, hrec]
                rw [hnone] at h
                cases h
            | some p =>
                obtain ⟨ms0, cur0⟩ := p
                rw [decodeSlots_fr_step (p := p) c cd rest cur ms0 cur0 hlt hrec] at h
                obtain ⟨hms, hcurp⟩ := Prod.mk.inj (Option.some.inj h)
                subst hms
                subst hcurp
                let v := (cdWord cd cur).toNat
                have hv : ((Nat.cast v : Fr p)).val = v := by
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
                have hsize : (encodeContractProof c (Msg.fr (Nat.cast v) :: ms0)).size =
                    32 + (encodeContractProof c ms0).size := by
                  rw [encodeContractProof_cons, ByteArray.size_append]
                  rw [show (msgContractBytes c (Msg.fr (Nat.cast v))).size = 32 from by
                    show (frToInputBE (Nat.cast v)).size = 32
                    unfold frToInputBE
                    exact natToBytesBE_size _ 32]
                obtain ⟨hrecTake, hrecCur⟩ := ih (cur + 32) ms0 cur0 hrec hbound
                have hcur32 : cur + 32 ≤ cd.size := by
                  rw [hrecCur] at hbound
                  omega
                have hd : cd.data.size = cd.size := rfl
                have hdata_size : (ByteArray.mk (cd.data.extract cur (cur + 32))).size = 32 := by
                  rw [ByteArray.size, Array.size_extract]
                  omega
                have hval : bytesToNatBE (ByteArray.mk (cd.data.extract cur (cur + 32))) = v := by
                  have hcw := cdWord_eq_bytesToNatBE_of_take (cd := cd) (i := cur) hcur32
                  rw [bytesTake_some_of_le (cd := cd) (i := cur) (n := 32) hcur32] at hcw
                  simp only [Option.getD_some] at hcw
                  have := congrArg BitVec.toNat hcw
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at this
                  · exact this.symm
                  · have := bytesToNatBE_lt_pow (ByteArray.mk (cd.data.extract cur (cur + 32)))
                    rwa [hdata_size, Midfall.pow_256_32] at this
                have hslice : ByteArray.mk (cd.data.extract cur (cur + 32)) =
                    natToBytesBE v 32 := by
                  rw [← hval]
                  exact (natToBytesBE_bytesToNatBE_of_size hdata_size).symm
                have hb := bytesTake_some_of_le (cd := cd) (i := cur) (n := 32) hcur32
                rw [hslice] at hb
                have hhead : bytesTake cd cur 32 = some (natToBytesBE v 32) := hb
                have hcomb := bytesTake_add hhead hrecTake
                refine ⟨?_, ?_⟩
                · rw [encodeContractProof_cons, ByteArray.size_append,
                    show (msgContractBytes c (Msg.fr (Nat.cast v))).size = 32 from by
                      show (frToInputBE (Nat.cast v)).size = 32
                      unfold frToInputBE
                      exact natToBytesBE_size _ 32,
                    show msgContractBytes c (Msg.fr (Nat.cast v)) = natToBytesBE v 32 from by
                      change natToBytesBE (ZMod.val (Nat.cast v)) 32 = natToBytesBE v 32
                      rw [hv]]
                  exact hcomb
                · rw [hrecCur, hsize]
                  omega
          · rw [decodeSlots_fr_none (p := p) c cd rest cur hlt] at h
            cases h

/-- Boolean equality of byte arrays implies equality. -/
theorem bytes_beq_eq {a b : Bytes} (h : (a == b) = true) : a = b := by
  have h' : (a.data == b.data) = true := h
  exact ByteArray.ext (beq_iff_eq.mp h')

/-- Boolean equality of optional byte arrays implies equality. -/
theorem option_bytes_beq_eq {a b : Option Bytes} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b <;> simp_all
  | some x => cases b with
    | none => simp at h
    | some y =>
        have hxy : x = y := bytes_beq_eq (by simpa using h)
        rw [hxy]

/-- Inversion of `decodeCalldata`: a successful decode passed every guard, and returns the slot
    walk's messages and the instance words read at their offsets. -/
theorem decodeCalldata_facts {G : Type} (L : ProofCalldataLayout) (n : Nat)
    (c : G1Codec G) (cd : Bytes) (ms : List (Msg (Fr p) G)) (inst : Array Word256)
    (h : decodeCalldata (p := p) L n c cd = some (ms, inst)) :
    bytesTake cd 0 4 = some Midfall.Generator.fnSigVerifyProof ∧
    L.proofCptr = Midfall.Generator.abiVerifyProofProofCptr ∧
    L.proofEnd = L.proofCptr + L.proofLen ∧
    (cdWord cd 4).toNat = 0x40 ∧
    (cdWord cd 0x24).toNat = L.proofEnd - 4 ∧
    (cdWord cd 0x44).toNat = L.proofLen ∧
    (cdWord cd L.proofEnd).toNat = n ∧
    cd.size = L.proofEnd + 32 + 32 * n ∧
    decodeSlots c cd (RepackedProofLayoutPlan.fromProofLayout L).slots L.proofCptr =
      some (ms, L.proofEnd) ∧
    inst = ((List.range n).map (fun i => cdWord cd (L.proofEnd + 32 + 32 * i))).toArray := by
  -- Unfold `decodeCalldata` and split on each of its seven envelope guards in order; a failing
  -- guard makes the decode `none` (closed by `simp`). With all seven passing, each fact is read off
  -- its `==` test, and the remaining do-block is reduced to the slot walk: case on it, then on the
  -- end-cursor guard and the instance guard, whose `none` branches contradict `h`.
  unfold decodeCalldata at h
  -- (1) one case split per envelope guard, in the decoder's order
  by_cases h1 : (bytesTake cd 0 4 == some Midfall.Generator.fnSigVerifyProof) = true
  · by_cases h2 : (L.proofCptr == Midfall.Generator.abiVerifyProofProofCptr) = true
    · by_cases h3 : (L.proofEnd == L.proofCptr + L.proofLen) = true
      · by_cases h4 : ((cdWord cd 4).toNat == 0x40 &&
            (cdWord cd 0x24).toNat == L.proofEnd - 4) = true
        · by_cases h5 : ((cdWord cd 0x44).toNat == L.proofLen) = true
          · by_cases h6 : ((cdWord cd L.proofEnd).toNat == n) = true
            · by_cases h7 : (cd.size == L.proofEnd + 32 + 32 * n) = true
              -- (2) all seven guards hold: read each fact off its `==` test
              · have hsel : bytesTake cd 0 4 = some Midfall.Generator.fnSigVerifyProof :=
                  option_bytes_beq_eq h1
                have hptr : L.proofCptr = Midfall.Generator.abiVerifyProofProofCptr :=
                  Nat.beq_eq.mp h2
                have hend : L.proofEnd = L.proofCptr + L.proofLen := Nat.beq_eq.mp h3
                obtain ⟨h40, h424⟩ := Bool.and_eq_true_iff.mp h4
                have hw4 : (cdWord cd 4).toNat = 0x40 := Nat.beq_eq.mp h40
                have hw24 : (cdWord cd 0x24).toNat = L.proofEnd - 4 := Nat.beq_eq.mp h424
                have hw44 : (cdWord cd 0x44).toNat = L.proofLen := Nat.beq_eq.mp h5
                have hwcnt : (cdWord cd L.proofEnd).toNat = n := Nat.beq_eq.mp h6
                have hsz : cd.size = L.proofEnd + 32 + 32 * n := Nat.beq_eq.mp h7
                -- (3) the slot walk, then the end-cursor and instance guards
                simp only [h1, h2, h3, h4, h5, h6, h7, guard] at h
                cases hds : decodeSlots (p := p) c cd
                    (RepackedProofLayoutPlan.fromProofLayout L).slots L.proofCptr with
                | none => rw [hds] at h; simp at h
                | some p =>
                    obtain ⟨ms0, cur0⟩ := p
                    rw [hds] at h
                    simp at h
                    by_cases hcur : cur0 = L.proofEnd
                    · subst hcur
                      simp only at h
                      by_cases hall : ∀ x < n,
                          (cdWord cd (L.proofEnd + 32 + 32 * x)).toNat < p
                      · simp only [ite_eq_left hall, Option.bind_some] at h
                        obtain ⟨hms, hinst⟩ := Prod.mk.inj (Option.some.inj h)
                        subst hms
                        subst hinst
                        exact ⟨hsel, hptr, hend, hw4, hw24, hw44, hwcnt, hsz, rfl, rfl⟩
                      · simp only [ite_eq_right hall] at h
                        cases h
                    · simp only [ite_eq_right hcur] at h
                      cases h
              -- (4) a failing guard makes the decode `none`
              · simp [h1, h2, h3, h4, h5, h6, h7] at h
            · simp [h1, h2, h3, h4, h5, h6] at h
          · simp [h1, h2, h3, h4, h5] at h
        · simp [h1, h2, h3, h4] at h
      · simp [h1, h2, h3] at h
    · simp [h1, h2] at h
  · simp [h1] at h


/-- In a tiling, each segment's stated width is the length of its contents. -/
theorem blocksOk_widths {α : Type} {l : List α} {o : Nat} {segs : List (Nat × List α)}
    (h : BlocksOk l o segs) :
    segs.map Prod.fst = segs.map (fun s => s.2.length) := by
  induction segs generalizing o with
  | nil => rfl
  | cons s rest ih =>
      obtain ⟨hb, hlen, hrest⟩ := h
      obtain ⟨w, b⟩ := s
      simp only [List.map_cons] at hlen ⊢
      rw [hlen, ih hrest]


/-- A list of 32-element blocks tiles `l` from `o` when the `i`-th block is the slice of `l` at
    `o + 32 * i`. -/
theorem blocksOk_map_width32 {α : Type} (l : List α) (o : Nat) (bs : List (List α))
    (hlen : ∀ b ∈ bs, b.length = 32)
    (hread : ∀ (i : Nat) (hi : i < bs.length),
      (l.drop (o + 32 * i)).take 32 = bs.get ⟨i, hi⟩) :
    BlocksOk l o (bs.map (fun b => (32, b))) := by
  -- Induction on the block list, generalising the offset. The head is the slice at `o + 32 * 0`;
  -- for the rest, the offset moves to `o + 32`, and the `i`-th remaining block is read at `o + 32 *
  -- (i + 1)`.
  induction bs generalizing o with
  | nil => trivial
  | cons b rest ih =>
      constructor
      · simpa using hread 0 (by simp)
      · constructor
        · exact hlen b (by simp)
        · apply ih (o + 32)
          · intro x hx; exact hlen x (List.mem_cons_of_mem _ hx)
          · intro i hi
            have h := hread (i + 1) (by simpa using hi)
            rw [show o + 32 + 32 * i = o + 32 * (i + 1) by ring]
            simpa using h

/-- Summing a constant over a list gives the constant times the length. -/
theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    ((l.map (fun _ => c)).sum) = c * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Nat.mul_succ, Nat.add_comm, Nat.mul_comm]

set_option maxHeartbeats 3000000 in
/-- The contents of the calldata's segment list, flattened, are the seven pieces concatenated. -/
theorem flatten_blocks_generic (w : Nat) (a b c d e f : List Nat) (L : List (List Nat)) :
    (([(4, a), (32, b), (32, c), (32, d), (w, e), (32, f)] ++
      L.map (fun x => (32, x))).map Prod.snd).flatten =
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ L.flatten))))) := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil]
  simp only [List.append_nil, List.map_map, Function.comp_def, List.append_assoc]
  rw [show (fun x : List Nat => x) = id from rfl, List.map_id]

/-- **Whatever the decoder accepts is canonical.** If `decodeCalldata` returns messages and
    instance words for `cd`, then `cd` is byte for byte `calldataOf` of them. Trailing bytes
    are rejected, non-canonical words are rejected, and an accepted G1 block is the canonical
    encoding of its point. The accumulator words are public-input words like any other here
    (their reading is `Reference/AccumulatorVerdict.lean`), so accumulator mode needs no
    exception.

    Hypothesis: `hc : eipRoundtrip`, the decoder-first codec law that turns "the decoder
    accepted these bytes" into "these are the encoder's bytes for that point". There is no
    hypothesis `L.proofEnd = L.proofCptr + L.proofLen`: the decoder guards on that equation
    (`decodeCalldata_hend_of_some`).

    Proof: `decodeCalldata_facts` gives the envelope, `decodeSlots_encode` gives the proof
    region byte for byte, `word_take_eq` gives every length and instance word, and
    `eq_flatten_of_blocks` glues the pieces back to
    `bytesToNats cd = S ++ W0 ++ W1 ++ W2 ++ PN ++ Wn ++ IN`, which is the `calldataOf` list.
    Nothing else in the tree uses this theorem at present. -/
theorem calldata_canonical {G₁ : Type} (L : ProofCalldataLayout) (numInstances : Nat)
    (c : G1Codec G₁) (hc : c.eipRoundtrip)
    (cd : Bytes) (ms : List (Msg (Fr p) G₁)) (inst : Array Word256)
    (h : decodeCalldata (p := p) L numInstances c cd = some (ms, inst)) :
    cd = calldataOf c ms inst.toList := by
  -- Rebuild `cd` piece by piece. `decodeCalldata_facts` gives every guard and `decodeSlots_encode`
  -- gives the proof region as the encoding of `ms`. Each piece of `calldataOf` is the slice of
  -- `bytesToNats cd` at its offset (`word_take_eq` for words); the slices tile the whole list
  -- (`BlocksOk`, widths summing to its length), so `eq_flatten_of_blocks` makes `cd` `calldataOf`.
  -- (1) the guards from `decodeCalldata_facts`, and the proof region from `decodeSlots_encode`
  obtain ⟨hsel, hptr, hend, hw4, hw24, hw44, hwcnt, hsz, hslots, hinst⟩ :=
    decodeCalldata_facts L numInstances c cd ms inst h
  have hcptr : L.proofCptr = 100 := by rw [hptr]; decide
  have hpend : L.proofEnd = 100 + L.proofLen := by rw [hend, hcptr]
  let P := encodeContractProof c ms
  obtain ⟨hPtake, hPcur⟩ := decodeSlots_encode c hc cd
    (RepackedProofLayoutPlan.fromProofLayout L).slots L.proofCptr ms L.proofEnd hslots
    (by rw [hsz]; omega)
  have hPsize : P.size = L.proofLen := by
    have hPsize' : (encodeContractProof c ms).size = L.proofLen := by
      rw [hcptr] at hPcur
      omega
    exact hPsize'
  let instL := (List.range numInstances).map (fun i => cdWord cd (L.proofEnd + 32 + 32 * i))
  have hinstL : inst.toList = instL := by
    rw [hinst]
  have hninst : instL.length = numInstances := by simp [instL]
  have hidx24 : L.proofEnd - 4 = 0x40 + 0x20 + P.size := by omega
  -- (2) name the seven pieces of `calldataOf` as byte lists
  let S := bytesToNats Midfall.Generator.fnSigVerifyProof
  let W0 := toU256BeBytes 0x40
  let W1 := toU256BeBytes (0x40 + 0x20 + P.size)
  let W2 := toU256BeBytes P.size
  let PN := bytesToNats P
  let Wn := toU256BeBytes instL.length
  let IN := instL.flatMap (fun w => toU256BeBytes w.toNat)
  have hS : S.length = 4 := by
    dsimp [S]; rw [bytesToNats_length]; decide
  have hW0 : W0.length = 32 := toU256BeBytes_length _
  have hW1 : W1.length = 32 := toU256BeBytes_length _
  have hW2 : W2.length = 32 := toU256BeBytes_length _
  have hPN : PN.length = P.size := bytesToNats_length _
  have hWn : Wn.length = 32 := toU256BeBytes_length _
  -- (3) each piece is the slice of `bytesToNats cd` at its offset
  have hselT : ((bytesToNats cd).drop 0).take 4 = S := by
    rw [← bytesToNats_bytesTake (by rw [hsz]; omega), hsel]
    simp [S, Option.getD_some]
  have h4T : ((bytesToNats cd).drop 4).take 32 = W0 := by
    rw [word_take_eq (by rw [hsz]; omega), hw4]
  have h24T : ((bytesToNats cd).drop 0x24).take 32 = W1 := by
    rw [word_take_eq (by rw [hsz]; omega), hw24, hidx24]
  have h44T : ((bytesToNats cd).drop 0x44).take 32 = W2 := by
    rw [word_take_eq (by rw [hsz]; omega), hw44,
      show L.proofLen = P.size from hPsize.symm]
  have hwalkBound : L.proofCptr + P.size ≤ cd.size := by
    rw [← hPcur]; rw [hsz]; omega
  have hwalkT : ((bytesToNats cd).drop L.proofCptr).take P.size = PN := by
    rw [← bytesToNats_bytesTake hwalkBound, hPtake]
    rfl
  have hcntT : ((bytesToNats cd).drop L.proofEnd).take 32 = Wn := by
    rw [word_take_eq (by rw [hsz]; omega), hwcnt,
      show numInstances = instL.length from hninst.symm]
  have hinstT : ∀ (i : Nat) (hi : i < instL.length),
      ((bytesToNats cd).drop (L.proofEnd + 32 + 32 * i)).take 32 =
        toU256BeBytes (instL.get ⟨i, hi⟩).toNat := by
    intro i hi
    rw [word_take_eq (by rw [hsz]; omega)]
    simp [instL, List.getElem_map, List.getElem_range]
  -- (4) the slices tile `bytesToNats cd` from offset 0 (`BlocksOk`)
  let instBytes : List (List Nat) := instL.map (fun w => toU256BeBytes w.toNat)
  let instBlocks : List (Nat × List Nat) := instBytes.map (fun b => (32, b))
  let blocks : List (Nat × List Nat) :=
    [(4, S), (32, W0), (32, W1), (32, W2), (P.size, PN), (32, Wn)] ++ instBlocks
  have hb1 : BlocksOk (bytesToNats cd) 0 [(4, S)] :=
    blocksOk_single _ 0 4 S hselT hS
  have hb2 : BlocksOk (bytesToNats cd) 4 [(32, W0)] :=
    blocksOk_single _ 4 32 W0 h4T hW0
  have hb3 : BlocksOk (bytesToNats cd) 36 [(32, W1)] :=
    blocksOk_single _ 36 32 W1 h24T hW1
  have hb4 : BlocksOk (bytesToNats cd) 68 [(32, W2)] :=
    blocksOk_single _ 68 32 W2 h44T hW2
  have hb5 : BlocksOk (bytesToNats cd) 100 [(P.size, PN)] := by
    have h := blocksOk_single (bytesToNats cd) L.proofCptr P.size PN hwalkT hPN
    simpa [hcptr] using h
  have hb6 : BlocksOk (bytesToNats cd) L.proofEnd [(32, Wn)] :=
    blocksOk_single _ L.proofEnd 32 Wn hcntT hWn
  have hbI : BlocksOk (bytesToNats cd) (L.proofEnd + 32) instBlocks := by
    dsimp [instBlocks]
    apply blocksOk_map_width32
    · intro b hb
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
      exact toU256BeBytes_length _
    · intro i hi
      have hi' : i < instL.length := by simpa [instBytes] using hi
      have h := hinstT i hi'
      simpa [instBytes, List.getElem_map] using h
  have hb12 := blocksOk_append (bytesToNats cd) [(4, S)] [(32, W0)] 0 hb1
    (by simpa using hb2)
  have hb123 := blocksOk_append (bytesToNats cd) ([(4, S)] ++ [(32, W0)]) [(32, W1)] 0 hb12
    (by simpa using hb3)
  have hb1234 := blocksOk_append (bytesToNats cd) ([(4, S)] ++ [(32, W0)] ++ [(32, W1)])
    [(32, W2)] 0 hb123 (by simpa using hb4)
  have hb12345 := blocksOk_append (bytesToNats cd)
    ([(4, S)] ++ [(32, W0)] ++ [(32, W1)] ++ [(32, W2)]) [(P.size, PN)] 0 hb1234
    (by simpa using hb5)
  have hb123456 := blocksOk_append (bytesToNats cd)
    ([(4, S)] ++ [(32, W0)] ++ [(32, W1)] ++ [(32, W2)] ++ [(P.size, PN)]) [(32, Wn)] 0
    hb12345
    (by
      have hp : (0 + (([(4, S)] ++ [(32, W0)] ++ [(32, W1)] ++ [(32, W2)] ++
          [(P.size, PN)]).map Prod.fst).sum) = L.proofEnd := by
        simp
        omega
      rw [hp]; exact hb6)
  have hbAll : BlocksOk (bytesToNats cd) 0 blocks := by
    have hb7 := blocksOk_append (bytesToNats cd)
      ([(4, S), (32, W0), (32, W1), (32, W2), (P.size, PN), (32, Wn)]) instBlocks 0
      hb123456
      (by
        have hp : (0 + (([(4, S), (32, W0), (32, W1), (32, W2), (P.size, PN),
            (32, Wn)]).map Prod.fst).sum) = L.proofEnd + 32 := by
          simp
          omega
        rw [hp]; exact hbI)
    simpa [blocks, List.append_assoc] using hb7
  -- (5) the tiles add up to the length of the whole list
  have hsum : (blocks.map Prod.fst).sum = (bytesToNats cd).length := by
    have hinstSum :
        (instL.map (Prod.fst ∘ (fun b => (32, b)) ∘
          fun w => toU256BeBytes w.toNat)).sum = 32 * instL.length := by
      have hmap : (instL.map (Prod.fst ∘ (fun b => (32, b)) ∘
          fun w => toU256BeBytes w.toNat)) = instL.map (fun _ => 32) := by
        apply List.map_congr_left
        intro w _
        rfl
      rw [hmap, sum_map_const]
    have h1 : (blocks.map Prod.fst).sum =
        4 + (32 + (32 + (32 + (P.size + (32 + 32 * instL.length))))) := by
      simp only [blocks, instBlocks, instBytes, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, 
        List.map_map]
      rw [hinstSum]
      omega
    rw [h1, bytesToNats_length, hsz, hninst, hpend, hPsize]
    omega
  -- (6) glue the tiles (`eq_flatten_of_blocks`) and recognise `calldataOf`
  have hnat : bytesToNats cd =
      S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) := by
    have hflat := eq_flatten_of_blocks (bytesToNats cd) blocks hbAll hsum
    have hfl : (blocks.map Prod.snd).flatten =
        S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN))))) := by
      change (([(4, S), (32, W0), (32, W1), (32, W2), (P.size, PN), (32, Wn)] ++
        instBytes.map (fun x => (32, x))).map Prod.snd).flatten =
        S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ instBytes.flatten)))))
      exact flatten_blocks_generic P.size S W0 W1 W2 PN Wn instBytes
    rw [hflat, hfl]

  have hcalldata : calldataOf c ms instL =
      bytesFromNats (S ++ (W0 ++ (W1 ++ (W2 ++ (PN ++ (Wn ++ IN)))))) := by
    rw [calldataOf_eq]
    apply congrArg bytesFromNats
    dsimp only [S, W0, W1, W2, PN, Wn, IN, P]
    exact (assoc7 _ _ _ _ _ _ _).symm
  rw [← bytesFromNats_bytesToNats cd, hnat, ← hcalldata, hinstL]

end CalldataByteLemmas

end

/-! Three small symmetry facts (`except_ok_inj`, `beqSwap`, `andSwap`). They served lemmas
    about the old generator's pointer equality, which are not in this tree (see the cut note
    below); nothing uses them now. -/



/-- `Except.ok` is injective. -/
theorem except_ok_inj {ε α : Type} {x y : α} (h : @Except.ok ε α x = @Except.ok ε α y) : x = y := by
  cases h; rfl

/-- Boolean equality is symmetric for a lawful `BEq`. -/
theorem beqSwap {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h
    rfl
  · rw [show (a == b) = false by simpa using h,
        show (b == a) = false by simpa using (Ne.symm h)]

/-- Boolean conjunction is commutative. -/
theorem andSwap (x y : Bool) : (x && y) = (y && x) := by
  rcases x <;> rcases y <;> rfl

-- [reference-port cut] Removed: `locationBeq_comm`, `valueBeq_comm`, `ptrBeq_comm`, `ecPointBeq_comm`, `points_subgroup_checked_generator`.
-- Reason: statements over the old generator's `Location`/`Value`/`Ptr`/`EcPoint`/`ConstraintSystemMeta`/`VerifierMemoryLayout` and its precompile-coverage validator, which are not copied.
-- See docs/reference-port-inventory.md, section 3, "Cuts and additions".


/-! ### 7. Known-answer checks

    Everything below runs: the codec is a two-point stand-in, the layout is
    hand-built from `proofCalldataLayoutDefault`, and the scalars are small enough that
    canonicity is decidable at p = 17. The checks show that each guard of the decoder
    matters: each negative case is a value the contract rejects, and the layout check
    has its own case. The `#guard` lines at the end of the file check them. -/

namespace CdKats

/-- A two-point stand-in for G1, with a codec whose padded form has in-field
    coordinates so g1WordsOk passes, and whose compressed form is a distinct
    48-byte block per point. -/
inductive ToyG | one | other deriving BEq

def toyZeros : Bytes := Midfall.Generator.bytesFromNats (List.replicate 128 0)

/-- 16 zeros || x(48) || 16 zeros || y(48), with x = 3 and y = 4: the exact frame
    shape eipShape asserts, at numbers small enough to keep the check cheap. -/
def toyPadded : Bytes :=
  Midfall.Generator.bytesFromNats (List.replicate 16 0 ++ [3] ++ List.replicate 47 0 ++
    List.replicate 16 0 ++ [4] ++ List.replicate 47 0)

def toyComp (n : Nat) : Bytes := Midfall.Generator.bytesFromNats (List.replicate 48 n)

def toyCodec : G1Codec ToyG where
  toEip := fun Q => if Q == ToyG.one then toyZeros else toyPadded
  ofEip? := fun b =>
    if b == toyZeros then some ToyG.one
    else if b == toyPadded then some ToyG.other
    else none
  toCompressed := fun Q => if Q == ToyG.one then toyComp 1 else toyComp 2
  ofCompressed? := fun b =>
    if b == toyComp 1 then some ToyG.one
    else if b == toyComp 2 then some ToyG.other
    else none

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Msg carries no BEq (it is a structure over abstract groups), so the checks
    compare a code: (0, point tag) for a G1 slot and (1, scalar value) for a
    scalar slot. Two message lists are equal exactly when their codes are. -/
def msgCode (m : Msg (Midfall.Fr 17) ToyG) : Nat × Nat :=
  match m with
  | .g1 Q => (0, if Q == ToyG.one then 1 else 2)
  | .fr s => (1, s.val)

/-- One of each slot type, so a dropped or duplicated slot changes the count. -/
def katPlan : RepackedProofLayoutPlan :=
  { g1Groups := [1], numEvals := 1, numPointSets := 0 }

/-- The message list the same plan decodes to. -/
def katMsgs : List (Msg (Midfall.Fr 17) ToyG) :=
  [Msg.g1 ToyG.one, Msg.fr 5, Msg.g1 ToyG.other, Msg.g1 ToyG.one]

/-- A hand-built layout whose fromProofLayout plan is exactly katPlan: one prefix G1
    (from the quotient limb section), one eval, no q_evals, and a proof region of
    repackedLen bytes so the layout check passes. -/
def katLayout : ProofCalldataLayout :=
  { Midfall.Generator.proofCalldataLayoutDefault with
    proofCptr := Midfall.Generator.abiVerifyProofProofCptr,
    quotientLimbs := Midfall.Generator.ProofSection.new Midfall.Generator.abiVerifyProofProofCptr 1 128,
    evals := Midfall.Generator.ProofSection.new 0 1 32,
    proofEnd := Midfall.Generator.abiVerifyProofProofCptr + 416,
    proofLen := 416 }

/-- Check 1 (the slots walk). The shape is prefix g1s, evals, one g1, q_evals, one
    g1 - and the counts are pairwise distinct so a swapped term changes the list.
    The lengths pin compressedLen / repackedLen against the two G1 widths: 48 in,
    128 out, which is the whole point of the repacker. -/
def slotsKats_ok : Bool :=
  katPlan.slots ==
    [WireSlot.g1, WireSlot.fr, WireSlot.g1, WireSlot.g1] ∧
  true &&
  katPlan.prefixG1Count == 1 &&
  katPlan.compressedLen == 48 + 32 + 48 + 48 &&
  katPlan.repackedLen == 128 + 32 + 128 + 128 &&
  katPlan.repackedLen - katPlan.compressedLen == 240 &&
  katPlan.repackedLen % 32 == 0 &&
  -- a plan with no g1 groups still ends in the two trailing singletons
  ({ g1Groups := [], numEvals := 0, numPointSets := 0 } : RepackedProofLayoutPlan).slots ==
    [WireSlot.g1, WireSlot.g1] &&
  -- Msg.slot reads the same shape back off the message list
  (katMsgs.map Msg.slot == katPlan.slots)

/-- Check 2 (encodeContractProof). Each message contributes its own width, so the
    total is the sum and the blocks are in order - a slot reorder is visible. -/
def encodeContractProofKats_ok : Bool :=
  (encodeContractProof (p := 17) toyCodec katMsgs).size == 416 &&
  (bytesTake (encodeContractProof (p := 17) toyCodec katMsgs) 0 128 == some toyZeros) &&
  (bytesTake (encodeContractProof (p := 17) toyCodec katMsgs) 128 32 ==
      some (Midfall.natToBytesBE 5 32)) &&
  (bytesTake (encodeContractProof (p := 17) toyCodec katMsgs) 160 128 == some toyPadded) &&
  (msgContractBytes (p := 17) toyCodec (Msg.fr 5) == Midfall.natToBytesBE 5 32) &&
  (msgContractBytes (p := 17) toyCodec (Msg.g1 ToyG.one) == toyZeros)

/-- Check 3 (calldata_roundtrip, computed). The full envelope round-trips through the
    contract-shaped decoder at p = 17: selector, both head words, the proof length
    word, the instance count, the instance word. Every guard in decodeCalldata is
    exercised by a positive and a negative case in check 4 below. -/
def decodeCalldataRoundTrip_ok : Bool :=
  let cd := calldataOf (p := 17) toyCodec katMsgs [BitVec.ofNat 256 7]
  cd.size == 580 &&
  (match decodeCalldata (p := 17) katLayout 1 toyCodec cd with
   | some (ms, inst) =>
       (ms.map msgCode == katMsgs.map msgCode) &&
       inst.size == 1 && inst.getD 0 0 == 7
   | none => false) &&
  -- the head words are what the guards read
  (cdWord cd 4).toNat == 0x40 &&
  (cdWord cd 0x24).toNat == 512 &&
  (cdWord cd 0x44).toNat == 416 &&
  (cdWord cd 516).toNat == 1 &&
  -- calldataload pads with zeros past the end, which is what makes the size guard
  -- the only defence against a short buffer
  (cdWord cd 580).toNat == 0 && (cdWord cd 579).toNat != 0

/-- Check 4 (every decoder guard, one refutation each). Each conjunct removes exactly
    one acceptance condition and must turn the decode into none: the selector, the
    proof-length word, the instance count, the trailing bytes, a non-canonical
    instance word, a non-canonical proof scalar, and (the layout check) a hand-built
    layout whose proofEnd does not match proofCptr + proofLen. -/
def decodeCalldataGuards_ok : Bool :=
  let cd := calldataOf (p := 17) toyCodec katMsgs [BitVec.ofNat 256 7]
  let nats := Midfall.Generator.bytesToNats cd
  let replace (pos : Nat) (v : List Nat) : Bytes :=
    Midfall.Generator.bytesFromNats
      ((List.take pos nats) ++ v ++ (List.drop (pos + v.length) nats))
  -- trailing bytes: VkLoading.yul:107-110
  ((decodeCalldata (p := 17) katLayout 1 toyCodec (cd ++ Midfall.natToBytesBE 0 32)).isNone) &&
  -- wrong selector: the solc dispatcher would never reach the body
  ((decodeCalldata (p := 17) katLayout 1 toyCodec (replace 0 [0xde, 0xad, 0xbe, 0xef])).isNone) &&
  -- proof-length word disagrees with the layout: VkLoading.yul:102
  ((decodeCalldata (p := 17) katLayout 1 toyCodec
      (replace 0x44 (Midfall.Generator.bytesToNats (Midfall.natToBytesBE 415 32)))).isNone) &&
  -- instance count: VkLoading.yul:103
  ((decodeCalldata (p := 17) katLayout 2 toyCodec cd).isNone) &&
  -- a non-canonical instance word (17 at p = 17): TranscriptProofParser.yul:63-68
  (let bad := calldataOf (p := 17) toyCodec katMsgs [BitVec.ofNat 256 17]
   (decodeCalldata (p := 17) katLayout 1 toyCodec bad).isNone) &&
  -- a non-canonical proof scalar: TranscriptProofParser.yul:319
  ((decodeCalldata (p := 17) katLayout 1 toyCodec
      (replace (100 + 128) (Midfall.Generator.bytesToNats (Midfall.natToBytesBE 17 32)))).isNone) &&
  -- The layout check, isolated. A layout whose length word is 7 while its proof region
  -- is 416 bytes, paired with a calldata that carries 7 at 0x44: every other guard
  -- passes (the walk is driven by proofEnd, and the size guard is proofEnd-based too),
  -- so without guard three this decodes, and calldataOf of what it decoded to writes
  -- BE32(416) at 0x44, which would refute calldata_canonical.
  (let skewed := { katLayout with proofLen := 7 }
   let cd7 := replace 0x44 (Midfall.Generator.bytesToNats (Midfall.natToBytesBE 7 32))
   (decodeCalldata (p := 17) skewed 1 toyCodec cd7).isNone) &&
  -- the same layout made consistent (proofEnd = 100 + 7) is also rejected on this
  -- calldata, which was built for a 416-byte proof: here the head word at 0x24 (512)
  -- is not proofEnd - 4
  (let consistent := { katLayout with proofLen := 7, proofEnd := 100 + 7 }
   (decodeCalldata (p := 17) consistent 1 toyCodec
      (replace 0x44 (Midfall.Generator.bytesToNats (Midfall.natToBytesBE 7 32)))).isNone) &&
  -- and the same layout with the guard satisfied by construction decodes
  (let ok := { katLayout with proofLen := 416 }
   match decodeCalldata (p := 17) ok 1 toyCodec cd with
   | some (_, inst) => inst.getD 0 0 == 7
   | none => false) &&
  -- the proof pointer must be the ABI one: 0x64
  ((decodeCalldata (p := 17) { katLayout with proofCptr := 0x84 } 1 toyCodec cd).isNone)

/-- An EIP-2537 frame from two coordinates: 16 zeros || x(48) || 16 zeros || y(48),
    exactly the shape eipShape and AssemblyHelpers.yul:75-90 describe. -/
def frame (x y : Nat) : Bytes :=
  Midfall.natToBytesBE 0 16 ++ Midfall.natToBytesBE x 48 ++
    Midfall.natToBytesBE 0 16 ++ Midfall.natToBytesBE y 48

/-- Check 5 (g1WordsOk). The padded frame passes; a high word at or above 2^128 fails
    (the shr(128, ..) test of AssemblyHelpers.yul:80-81), and so does a coordinate at or
    above pBase, including the case where the high word is small and only the pBase
    comparison can catch it. Without these guards the decoder would accept
    non-canonical point bytes and calldata_canonical would be false. -/
def g1WordsOkKats_ok : Bool :=
  let buf := toyPadded
  (g1WordsOk buf 0) &&
  (g1WordsOk toyZeros 0) &&
  -- x_hi >= 2^128
  (! g1WordsOk (Midfall.natToBytesBE (2 ^ 128) 32 ++
      Midfall.Generator.bytesFromNats (List.drop 32 (Midfall.Generator.bytesToNats buf))) 0) &&
  -- a 128-byte block of all ff: both coordinates above pBase
  (! g1WordsOk (Midfall.Generator.bytesFromNats (List.replicate 128 0xff)) 0) &&
  -- the case only the pBase comparison catches: x = pBase exactly, whose high word is
  -- 0x1a0111ea397fe69a4b1ba7b6434bacd7 - well below 2^128 - so the shr(128) tests pass
  -- and only lt(x, pBase) rejects; dropping the pBase term from g1WordsOk makes this
  -- conjunct false.
  (! g1WordsOk (frame (Midfall.Assumptions.pBase) 0) 0) &&
  (g1WordsOk (frame (Midfall.Assumptions.pBase - 1) 0) 0) &&
  -- and the y half is checked the same way
  (! g1WordsOk (frame 0 (Midfall.Assumptions.pBase)) 0) &&
  (g1WordsOk (frame 0 (Midfall.Assumptions.pBase - 1)) 0) &&
  -- and the padded frame's own coordinates really are below pBase
    (Midfall.Assumptions.pBase > 4)

/-! ### 8. Witnesses and refutations

    A hypothesis of a proved statement should be shown satisfiable, and a guard shown to
    bite, as theorems. The Boolean checks above are the per-guard refutations; what follows
    are the `Prop` forms that the kernel can check without evaluating byte strings. Proving
    that some calldata decodes needs the toy buffers reduced, which only `native_decide`
    does in reasonable time; that is left to the `#guard` checks above. -/

/-- The skew check 4 builds really does break the guard, so the refutation above is
    not standing on an uninhabited hypothesis. -/
theorem katLayout_skew_breaks_the_guard :
    ({ katLayout with proofLen := 7 } : ProofCalldataLayout).proofEnd ≠
      ({ katLayout with proofLen := 7 } : ProofCalldataLayout).proofCptr +
        ({ katLayout with proofLen := 7 } : ProofCalldataLayout).proofLen := by
  decide

/-- Witness for 'sum_commitmentReadGroups' at a layout whose group list is not the
    trivial one. -/
theorem sum_groups_witness :
    (RepackedProofLayoutPlan.fromProofLayout katLayout).prefixG1Count =
      katLayout.commitmentG1Count := sum_commitmentReadGroups katLayout

/-- Refutation for 'sum_commitmentReadGroups': the filter is not decoration. A
    layout with a zero advice phase reports a group list that is not the list of
    every phase count, so the lemma is a real statement about a filter and not
    'List.sum_map_id' in disguise. -/
theorem sum_groups_filter_bites :
    ({ Midfall.Generator.proofCalldataLayoutDefault with
       advicePhases := [Midfall.Generator.ProofSection.new 0 0 128,
         Midfall.Generator.ProofSection.new 0 3 128] }).commitmentReadGroups ≠
    [0, 3] := by
  intro hh
  exact absurd hh (by decide)

/-- Witness for the hypotheses `hlen` and `hend` of `calldata_roundtrip`: the toy layout
    satisfies both, so they are met by something. -/
theorem proofLen_witness :
    katLayout.proofLen = (RepackedProofLayoutPlan.fromProofLayout katLayout).repackedLen ∧
      katLayout.proofEnd = katLayout.proofCptr + katLayout.proofLen := ⟨rfl, rfl⟩

/-- The hypothesis `hend` is not vacuous either: a hand-built layout with a length word that
    disagrees with its proof region fails it, which is what the decoder's guard defends
    against. (The same statement as `katLayout_skew_breaks_the_guard`.) -/
theorem proofLen_skew_falsifies :
    ({ katLayout with proofLen := 7 } : ProofCalldataLayout).proofEnd ≠
      ({ katLayout with proofLen := 7 } : ProofCalldataLayout).proofCptr +
        ({ katLayout with proofLen := 7 } : ProofCalldataLayout).proofLen := by
  decide

-- [reference-port cut] Removed: `psc_hypothesis_is_a_real_constraint`.
-- Reason: uses `points_subgroup_checked_generator`, which is cut further up in this file.
-- See docs/reference-port-inventory.md, section 3, "Cuts and additions".

end CdKats

#guard Midfall.Lowering.CdKats.slotsKats_ok
#guard Midfall.Lowering.CdKats.encodeContractProofKats_ok
#guard Midfall.Lowering.CdKats.decodeCalldataRoundTrip_ok
#guard Midfall.Lowering.CdKats.decodeCalldataGuards_ok
#guard Midfall.Lowering.CdKats.g1WordsOkKats_ok
end Midfall.Lowering