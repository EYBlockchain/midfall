import Midfall.Spec.Input

/-!
# Midfall.Gen.MemoryMap: the verifier's memory map, computed from the circuit's sizes

## Purpose
The addresses the generated verifier uses, computed from the counts that describe a circuit, as the
Rust generator computes them. The Solidity constants of the verifier print these values
(`Midfall.Gen.Constants`), and the plan records of the block builders (`TranscriptPlan`,
`VkLoadPlan`, …) take them as numbers. Everything is in bytes; a word is 32 bytes. Layer 3 (`Gen`)
of SPEC §5.3, but this file imports nothing, so any layer can use it.

The map, from low to high addresses: Solidity's reserved memory up to `0x80`; scratch for the
transcript, the pairing and the returned word, all starting at `0x80`; the key's payload at
`VK_MPTR`; the challenges at `CHALLENGE_MPTR`; the fixed slots and windows counted from
`THETA_MPTR`; the evaluations of the proof; its commitments; the selector sums and all the scratch
that comes after the transcript; one word for trace logs.

## Main definitions
* `LayoutPlan`: the counts the map depends on.
* `LayoutPlan.commitmentG1s`, `LayoutPlan.proofLen`: the proof's size.
* `LayoutPlan.transcriptWords`, `LayoutPlan.vkMptr`: the transcript buffer and the first address
  above all the low scratch.
* `VkSlot`, `ThetaSlot`, `Window`: the fixed positions in the key's header, after `THETA_MPTR`, and
  of the opening's tables.
* `LayoutPlan.evalsMptr`, `LayoutPlan.commsBase`, …, `LayoutPlan.selectorAccMptr`: the evaluations,
  the commitments by kind, and the word after them.
* `LayoutPlan.smokeBytes`: the longest multi-scalar multiplication the contract makes.
* `LayoutPlan.traceMptr`: the first word above everything.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. That the map is the generator's is tested: `test/nightfall/ShellPieces.lean` on the deployed
contract, `test/nightfall/ShellCorpus.lean` on the outputs for other circuits.

**Not covered.** The Rust code also validates the map (that no two regions alive at once overlap,
`memory.rs:942-1028`); nothing in this file does. The last stage of the generator tests the order of
the regions (`MainMap.ok`, `Midfall.Gen.Assemble`), and the check of the code (`checkL`) excludes a
harmful overlap of the scratch regions.

## References
SPEC §6, §9.1. Rust, in `proofs/solidity-verifier/src/lowering`: `layout/memory.rs:581-939` (the
map), `layout/mod.rs:17-92` (sizes and low addresses), `:218-259` (key header), `:489-591` (slots
after `THETA_MPTR`), `vk.rs:395-425` (`VK_MPTR`), `abi/proof.rs:122-342` (proof and transcript
sizes).
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall

/-! ### The circuit's sizes -/

/-- **What the memory map depends on.** Counts of the circuit and of its opening plan; no address.
    Rust reads the counts from `ConstraintSystemMeta` (`meta`) and `VerifierMemoryLayoutConfig`
    (`config`, `memory.rs:555-573`). -/
structure LayoutPlan where
  /-- Which of the two layouts: where the low scratch starts (`Midfall.Spec.lowBase`). Rust has the
      first only, `pin`. Every address below that is not calldata comes from this one. -/
  mode : Spec.LayoutMode
  /-- The number of advice commitments of each user phase, in phase order
      (`meta.num_user_advices`, `memory.rs:686`). -/
  userAdvices : List Nat
  /-- The number of challenges of the circuit's own phases, squeezed before `theta`
      (`meta.challenge_indices.len()`, `memory.rs:671`). -/
  userChallenges : Nat
  /-- For each lookup, the number of helper commitments (`meta.lookup_chunks`, `memory.rs:687`). -/
  lookupHelpers : List Nat
  /-- The number of permutation product commitments (`meta.num_permutation_zs`,
      `memory.rs:693`). -/
  numPermutationZs : Nat
  /-- The number of trash argument commitments (`meta.num_trashcans`, `memory.rs:696`). -/
  numTrashcans : Nat
  /-- The number of quotient limb commitments (`meta.num_quotients`, `memory.rs:697`). -/
  numQuotients : Nat
  /-- The number of simple selectors, one accumulator each (`meta.num_simple_selectors`,
      `memory.rs:588`). -/
  numSimpleSelectors : Nat
  /-- The number of evaluations in the proof, the dummy ones of the fewer-point-sets plan included
      (`meta.num_evals`, `memory.rs:737`; `vk.rs:337-343`). -/
  numEvals : Nat
  /-- The number of point sets of the opening, one evaluation `q_eval` each
      (`meta.num_point_sets`, `vk.rs:351`). -/
  numPointSets : Nat
  /-- The number of public inputs (`config.num_instances`, `memory.rs:560`). -/
  numInstances : Nat
  /-- The absolute value of the last usable row's rotation: the number of blinding rows plus one
      (`meta.rotation_last`, `memory.rs:1055`). -/
  rotationLast : Nat
  /-- The length of the key's payload in words (`vk.len() / 32`, `memory.rs:658`). -/
  payloadWords : Nat
  /-- The words the quotient interpreter keeps besides its stack: two, plus the powers of `y` for
      the selector sums (`config.quotient_state_words`, `quotient.rs:261-272`). -/
  quotientStateWords : Nat
  /-- The words of the quotient interpreter's stack and of the native identities' scratch, the
      larger of the two (`config.quotient_stack_words`, `quotient.rs:249-257`). -/
  quotientStackWords : Nat
  /-- The words at the start of this scratch that the gates of the direct quotient use (Rust
      `gate_scratch_words`); 0 with the interpreter. -/
  quotientGateWords : Nat := 0
  /-- The words of the longest table of evaluation addresses the opening stages
      (`config.pcs.q_eval_source_table_words`, `kzg/mod.rs:759-765`). -/
  qEvalSourceWords : Nat
  /-- The number of points of the multiplication that recomputes the opening's set commitments,
      made in trace builds only but always given room (`config.pcs.q_com_trace_msm`,
      `kzg/mod.rs:777`). -/
  qComTraceTerms : Nat
  /-- The number of points of the opening's final multi-scalar multiplication
      (`config.pcs.final_msm`, `kzg/mod.rs:778`). -/
  finalMsmTerms : Nat
  /-- The number of points of the accumulator's multi-scalar multiplication, 0 without an
      accumulator (`config.acc_msm_terms`, `plan.rs:391-401`). -/
  accMsmTerms : Nat
  deriving Repr

/-! ### Fixed sizes and low addresses (`layout/mod.rs:17-92`) -/

/-- The first byte after Solidity's reserved memory (`LOW_MEMORY_SCRATCH_START`, `mod.rs:29`). The
    constructor of the key contract builds the payload here (`mod.rs:39`), in both layouts: its
    assembly is not marked memory-safe, so solc moves no variable there. In the `pin` layout it is
    also `LayoutPlan.low`. -/
def lowStart : Nat := 0x80
/-- The bytes of a G1 point in the precompiles' padded form (`G1_BYTES`, `mod.rs:49`). -/
def g1Bytes : Nat := 4 * 32
/-- The bytes of a point and its scalar, one term of a multi-scalar multiplication
    (`G1_MSM_PAIR_BYTES`, `mod.rs:60`). -/
def msmPairBytes : Nat := g1Bytes + 32
/-- The bytes of the input of a two-pair pairing check (`PAIRING_TWO_PAIR_BYTES`, `mod.rs:77`). -/
def pairingBytes : Nat := 2 * (g1Bytes + 8 * 32)
/-- The bytes of the frame of a modular exponentiation (`MODEXP_FRAME_BYTES`, `mod.rs:67`). -/
def modexpBytes : Nat := 6 * 32
/-- `PROOF_CPTR`: the calldata position of the proof's first byte, after the 4-byte selector, the
    two head words and the length word (`VERIFY_PROOF_PROOF_CPTR`, `mod.rs:200`). -/
def proofCptr : Nat := 4 + 2 * 32 + 32

namespace LayoutPlan

/-! ### The proof -/

/-- The number of advice commitments of all phases (`memory.rs:686`). -/
def totalAdvices (p : LayoutPlan) : Nat := p.userAdvices.sum
/-- The number of lookups. -/
def numLookups (p : LayoutPlan) : Nat := p.lookupHelpers.length
/-- The number of lookup helper commitments (`memory.rs:687`). -/
def totalHelpers (p : LayoutPlan) : Nat := p.lookupHelpers.sum

/-- The number of commitments of the proof before the opening's two
    (`commitment_g1_count`, `memory.rs:1030-1038`). -/
def commitmentG1s (p : LayoutPlan) : Nat :=
  p.totalAdvices + p.numLookups + p.numPermutationZs + p.totalHelpers + p.numLookups +
    p.numTrashcans + p.numQuotients

/-- **The proof's length** in bytes: the commitments, the evaluations, `f_com`, the evaluations
    `q_eval`, and `pi` (`abi/proof.rs:210-243`). -/
def proofLen (p : LayoutPlan) : Nat :=
  g1Bytes * (p.commitmentG1s + 2) + 32 * (p.numEvals + p.numPointSets)

/-- `NUM_INSTANCE_CPTR`: the calldata position of the number of public inputs, right after the proof
    (`artifacts.rs:255`). -/
def numInstanceCptr (p : LayoutPlan) : Nat := proofCptr + p.proofLen

/-- `INSTANCE_CPTR`: the calldata position of the first public input (`artifacts.rs:256`). -/
def instanceCptr (p : LayoutPlan) : Nat := p.numInstanceCptr + 32

/-! ### The low scratch and `VK_MPTR` -/

/-- **The words of the transcript buffer**: the largest of three bounds on what is absorbed between
    two challenges, each with 32 words to spare (`TranscriptBufferLayout::from_proof_layout`,
    `abi/proof.rs:310-342`): before the first challenge; the evaluations; and the whole proof at
    once. The last is the largest unless there are very many public inputs. -/
def transcriptWords (p : LayoutPlan) : Nat :=
  let cushion := 32 * 32
  let initial := 32 + g1Bytes + 32 + 32 * p.numInstances + g1Bytes * p.userAdvices.headD 0 + cushion
  let evals := g1Bytes * p.numQuotients + 32 * p.numEvals + 32 * p.numPointSets + cushion
  let total := 32 + g1Bytes * (p.commitmentG1s + 2) + 32 * (p.numEvals + p.numPointSets) + cushion +
    cushion
  (max initial (max evals total) + 31) / 32

/-- The bytes the interpreter's evaluator returns when it is a contract of its own: two words and
    one for each simple selector (`memory.rs:607`). -/
def quotientReturnBytes (p : LayoutPlan) : Nat := 32 * (2 + p.numSimpleSelectors)

/-- **Where generated scratch starts**: `0x80` in the `pin` layout, `0x1000` in the raised one. The
    transcript buffer (`mod.rs:31`), the pairing scratch, the returned word (`mod.rs:35`), the
    interpreter's returned frame (`mod.rs:37`) and the constructor's probe all start here. -/
def low (p : LayoutPlan) : Nat := Spec.lowBase p.mode

/-- The end of the transcript buffer. -/
def transcriptEnd (p : LayoutPlan) : Nat := p.low + 32 * p.transcriptWords
/-- The end of the opening's low scratch, 32 words (`PCS_STATIC_WORKING_WORDS`, `mod.rs:88`). -/
def pcsLowEnd (p : LayoutPlan) : Nat := p.low + 32 * 32
/-- Where the frame that batches the accumulator's pairing with the last one starts: `0x100` in the
    `pin` layout (`PAIRING_BATCH_PTR`, `mod.rs:147`), as far above the base in the raised one. -/
def pairingBatchStart (p : LayoutPlan) : Nat := p.low + 0x80
/-- Where the final pairing's frame starts: `0x300` in the `pin` layout
    (`FINAL_PAIRING_SCRATCH_START`, `mod.rs:90`), as far above the base in the raised one. -/
def finalPairingStart (p : LayoutPlan) : Nat := p.low + 0x280
/-- The end of the final pairing's frame: it holds the pairing's input and one word
    (`mod.rs:91-92`). -/
def finalPairingEnd (p : LayoutPlan) : Nat := p.finalPairingStart + (pairingBytes + 32)

/-- **`VK_MPTR`**: the first address above all the low scratch
    (`static_working_memory_size_for_meta`, `vk.rs:395-425`). -/
def vkMptr (p : LayoutPlan) : Nat :=
  [p.transcriptEnd, p.pcsLowEnd, p.finalPairingEnd, p.low + 32,
    p.low + p.quotientReturnBytes].foldl max 0

end LayoutPlan

/-! ### Fixed positions -/

/-- **The fields of the key's header**, with their first word in the payload
    (`VkHeaderSlot`, `mod.rs:218-250`). -/
inductive VkSlot
  /-- The digest of the verifying key, the transcript's first word. -/ | digest
  /-- The number of public inputs. -/ | numInstances
  /-- The logarithm of the domain size. -/ | k
  /-- The inverse of the domain size. -/ | nInv
  /-- The root of unity of the domain. -/ | omega
  /-- Its inverse. -/ | omegaInv
  /-- Its inverse to the number of blinding rows plus one. -/ | omegaInvToL
  /-- 1 if the public inputs carry an accumulator. -/ | hasAccumulator
  /-- The accumulator's position in the public inputs. -/ | accOffset
  /-- The number of limbs of an accumulator coordinate. -/ | numAccLimbs
  /-- The number of bits of a limb. -/ | numAccLimbBits
  /-- The hash of the quotient certificate. -/ | certHash
  /-- The generator of G1, 4 words. -/ | g1
  /-- The generator of G2, 8 words. -/ | g2
  /-- Minus the secret's G2 point, 8 words. -/ | negSG2
  deriving DecidableEq, Repr

/-- The first word of a header field (`mod.rs:207-259`). -/
def VkSlot.word : VkSlot → Nat
  | .digest => 0 | .numInstances => 1 | .k => 2 | .nInv => 3 | .omega => 4 | .omegaInv => 5
  | .omegaInvToL => 6 | .hasAccumulator => 7 | .accOffset => 8 | .numAccLimbs => 9
  | .numAccLimbBits => 10 | .certHash => 11 | .g1 => 12 | .g2 => 16 | .negSG2 => 24

/-- The words of the key's header (`VK_HEADER_WORDS`, `mod.rs:259`). -/
def vkHeaderWords : Nat := 32

/-- **The slots counted from `THETA_MPTR`** (`ThetaSlot`, `mod.rs:489-544`): challenges, points of
    the proof, and the scalars and points the blocks pass to each other. -/
inductive ThetaSlot
  /-- The challenge `theta`. -/ | theta
  /-- The challenge `beta`. -/ | beta
  /-- The challenge `gamma`. -/ | gamma
  /-- The trash argument's challenge. -/ | trash
  /-- The challenge `y`. -/ | y
  /-- The evaluation point `x`. -/ | x
  /-- The opening's challenge `x1`. -/ | x1
  /-- The opening's challenge `x2`. -/ | x2
  /-- The opening's challenge `x3`. -/ | x3
  /-- The opening's challenge `x4`. -/ | x4
  /-- The commitment `f_com`, 4 words. -/ | fCom
  /-- The opening proof `pi`, 4 words. -/ | pi
  /-- The accumulator's left point, 4 words. -/ | accLhs
  /-- The accumulator's right point, 4 words. -/ | accRhs
  /-- `x^n`. -/ | xN
  /-- `(x^n - 1)^-1`. -/ | xNMinus1Inv
  /-- The Lagrange value of the last usable row. -/ | lLast
  /-- The sum of the blinding rows' Lagrange values. -/ | lBlind
  /-- The Lagrange value of the first row. -/ | l0
  /-- The evaluation of the public inputs' polynomial. -/ | instanceEval
  /-- The expected opening of the linearized commitment. -/ | quotientEval
  /-- Scratch the size of a point, used by trace builds. -/ | quotient
  /-- The opening's `f_eval`. -/ | fEval
  /-- The opening's `v`. -/ | v
  /-- The final commitment, 4 words. -/ | finalCom
  /-- The pairing's left point, 4 words. -/ | pairingLhs
  /-- The pairing's right point, 4 words. -/ | pairingRhs
  deriving DecidableEq, Repr

/-- The word of a slot, counted from `THETA_MPTR` (`mod.rs:489-544`). -/
def ThetaSlot.word : ThetaSlot → Nat
  | .theta => 0 | .beta => 1 | .gamma => 2 | .trash => 3 | .y => 4 | .x => 5 | .x1 => 6 | .x2 => 7
  | .x3 => 8 | .x4 => 9 | .fCom => 10 | .pi => 14 | .accLhs => 18 | .accRhs => 22 | .xN => 26
  | .xNMinus1Inv => 27 | .lLast => 28 | .lBlind => 29 | .l0 => 30 | .instanceEval => 31
  | .quotientEval => 32 | .quotient => 33 | .fEval => 38 | .v => 39 | .finalCom => 40
  | .pairingLhs => 44 | .pairingRhs => 48

/-- **The windows after the slots** (`theta_window`, `mod.rs:553-591`): the opening's tables, each
    with a fixed room whatever the circuit needs, and the start of the evaluations. -/
inductive Window
  /-- The rotated points, room for 28. -/ | rotPoints
  /-- The powers of `x1`, room for 65. -/ | x1Powers
  /-- The set commitments: no room, because they go to the final multiplication instead. -/ | qCom
  /-- The set evaluations, room for 56. -/ | qEvalSet
  /-- The calldata position of the `q_eval`s, one word and 7 unused. -/ | qEvalCptr
  /-- The point at infinity, 4 words and 7 unused. -/ | g1Identity
  /-- The evaluations of the proof. -/ | evals
  deriving DecidableEq, Repr

/-- The first word of a window, counted from `THETA_MPTR` (`mod.rs:575-590`): each is the one before
    it plus that one's room. -/
def Window.word : Window → Nat
  | .rotPoints => 48 + 4        -- after the last slot, `pairingRhs`
  | .x1Powers => 52 + 28
  | .qCom => 80 + 65
  | .qEvalSet => 145            -- the same as `qCom`, which has no room
  | .qEvalCptr => 145 + 56
  | .g1Identity => 201 + 1 + 7
  | .evals => 209 + 4 + 7

namespace LayoutPlan

/-! ### After the key's payload -/

/-- The address of a field of the key's header (`Constants.sol:73-88`). -/
def vkSlot (p : LayoutPlan) (s : VkSlot) : Nat := p.vkMptr + 32 * s.word
/-- `CHALLENGE_MPTR`: the end of the payload; the user phases' challenges (`memory.rs:667-673`). -/
def challengeMptr (p : LayoutPlan) : Nat := p.vkMptr + 32 * p.payloadWords
/-- `THETA_MPTR`: after the user phases' challenges (`memory.rs:674-680`). -/
def thetaMptr (p : LayoutPlan) : Nat := p.challengeMptr + 32 * p.userChallenges
/-- The address of a slot counted from `THETA_MPTR` (`memory.rs:682-683`). -/
def slot (p : LayoutPlan) (s : ThetaSlot) : Nat := p.thetaMptr + 32 * s.word
/-- The address of a window (`memory.rs:698-739`). -/
def window (p : LayoutPlan) (w : Window) : Nat := p.thetaMptr + 32 * w.word

/-- `REVERSED_EVALS_MPTR`: the evaluations of the proof (`memory.rs:734-739`). -/
def evalsMptr (p : LayoutPlan) : Nat := p.window .evals

/-! ### The commitments, by kind (`memory.rs:740-756`) -/

/-- `ADVICE_COMMS_MPTR_BASE`: the commitments start after the evaluations. -/
def commsBase (p : LayoutPlan) : Nat := p.evalsMptr + 32 * p.numEvals
/-- `LOOKUP_M_COMMS_MPTR_BASE`: the multiplicity commitments, one for each lookup. -/
def lookupMBase (p : LayoutPlan) : Nat := p.commsBase + g1Bytes * p.totalAdvices
/-- `PERM_Z_COMMS_MPTR_BASE`: the permutation products. -/
def permZBase (p : LayoutPlan) : Nat := p.lookupMBase + g1Bytes * p.numLookups
/-- `LOOKUP_HELPER_COMMS_MPTR_BASE`: the helpers of all lookups. -/
def lookupHelperBase (p : LayoutPlan) : Nat := p.permZBase + g1Bytes * p.numPermutationZs
/-- `LOOKUP_Z_COMMS_MPTR_BASE`: the lookups' running sums. -/
def lookupZBase (p : LayoutPlan) : Nat := p.lookupHelperBase + g1Bytes * p.totalHelpers
/-- `TRASHCAN_COMMS_MPTR_BASE`: the trash commitments. -/
def trashcanBase (p : LayoutPlan) : Nat := p.lookupZBase + g1Bytes * p.numLookups
/-- `QUOTIENT_LIMB_COMMS_MPTR_BASE`: the quotient's limbs. -/
def quotientLimbBase (p : LayoutPlan) : Nat := p.trashcanBase + g1Bytes * p.numTrashcans

/-! ### The scratch after the commitments (`memory.rs:758-863`) -/

/-- **`SELECTOR_ACC_MPTR`**: the word after the commitments (`memory.rs:767-773`). The batch
    inversion's scratch (`BATCH_INV_SCRATCH_MPTR`, `:774-781`) and the constructor's longest probe
    (`:761-766`) start there too: the three are never alive together. -/
def selectorAccMptr (p : LayoutPlan) : Nat := p.commsBase + g1Bytes * p.commitmentG1s

/-- The word after the selector sums: the interpreter's state and the opening's scratch start there
    (`quotient_tmp_base`, `memory.rs:782`). -/
def quotientTmp (p : LayoutPlan) : Nat := p.selectorAccMptr + 32 * p.numSimpleSelectors

/-- **The length of the longest multi-scalar multiplication the contract may make**, in bytes, the
    one the constructor's probe makes (`constructor_g1msm_smoke_len`, `memory.rs:595-605`). At least
    one term: the check that a point is in the subgroup is a multiplication of one term. -/
def smokeBytes (p : LayoutPlan) : Nat :=
  msmPairBytes * [1, p.qComTraceTerms, p.finalMsmTerms, p.accMsmTerms,
    p.numQuotients + p.numSimpleSelectors].foldl max 0

/-- The bytes of the batch inversion's scratch: the products of all inputs but two, and a frame
    (`batch_invert_scratch_bytes`, `memory.rs:1041-1061`). The inputs are the public inputs'
    denominators (one if there are none), those of the blinding rows, and `x^n - 1`. -/
def batchInvertBytes (p : LayoutPlan) : Nat :=
  let inputs := (if p.numInstances = 0 then 1 else p.numInstances) + p.rotationLast + 1
  modexpBytes + 32 * (inputs - 2)

/-- **`TRACE_U256_MPTR`**: the first word above every region (`memory.rs:836-863`). Only trace
    builds write there; for the others it is the end of generated memory. The regions, in the order
    of the Rust list: the constructor's probe, the transcript, the low scratch (four entries), the
    frame of a single inversion, the payload, the challenges, the slots, the point at infinity, the
    evaluations, the commitments, the selector sums, the batch inversion, the interpreter, the
    opening's three uses, the constructor's longest probe, the accumulator's multiplication (never
    below `0x7000`, `mod.rs:82`), and the frame that batches the accumulator's pairing. -/
def traceMptr (p : LayoutPlan) : Nat :=
  let ends :=
    [p.low + pairingBytes, p.transcriptEnd, p.pcsLowEnd, p.low + 32,
     p.low + p.quotientReturnBytes, p.finalPairingEnd, p.vkMptr - 8 * 32 + modexpBytes,
     p.challengeMptr, p.thetaMptr, p.window .rotPoints, p.window .g1Identity + g1Bytes,
     p.commsBase, p.selectorAccMptr, p.quotientTmp, p.selectorAccMptr + p.batchInvertBytes,
     p.quotientTmp + 32 * p.quotientStateWords + max (32 * p.quotientStackWords) modexpBytes,
     p.quotientTmp + 32 * p.qEvalSourceWords, p.quotientTmp + msmPairBytes * p.qComTraceTerms,
     p.quotientTmp + msmPairBytes * p.finalMsmTerms, p.selectorAccMptr + p.smokeBytes,
     max p.selectorAccMptr 0x7000 + msmPairBytes * p.accMsmTerms,
     p.pairingBatchStart + (pairingBytes - 2 * g1Bytes + 32)]
  (ends.foldl max 0 + 31) / 32 * 32

end LayoutPlan

end Midfall.Gen
