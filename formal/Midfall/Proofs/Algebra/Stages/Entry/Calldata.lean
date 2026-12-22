import Midfall.Proofs.Algebra.Stages.EarlyCode
import Midfall.Proofs.Algebra.Stages.Transcript.Encoding

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Calldata: the calldata of an encoding

## Purpose
The generated contract reads its calldata by position. This file says what is at each position when
the calldata is the encoding of public inputs and messages: the head words and the sizes that the
contract checks before its sections (`ShapeOk`), the public inputs (`InstCd`), and each message of
the proof. It also shows that no address in the calldata overflows. Layer: algebra (SPEC §10),
part 1, group WE of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `calldata_bound`, `lagrange_bound`: **the last public input and the Lagrange table end below
  `2^256`**.
* `calldata_head`: **the calldata of an encoding selects `verifyProof` and has the shape that the
  contract checks**.
* `instCd_of_calldataOf`: **the public inputs are where the sections read them**.
* `cd_msg`: **the messages are where the transcript reads them**.

## Proof strategy
The calldata is seven pieces in a row (`calldataOf_words`), all of them words but the selector and
the proof. A word that starts where a piece starts is read back from its 32 bytes
(`wordFrom_piece`). For message `i` the proof is cut before and after it. The two bounds are
read off the memory layout: the assembled contract has every region below `2^32`, and its memory
holds a word for each word of the calldata.

## Assumptions
The laws of the point codec (`G1CodecLaws`), a hypothesis: the 128-byte form has 128 bytes.

## Not covered
Calldata that is not an encoding: `calldata_of_facts` (`Stages/Garbage/Decode.lean`) and `garbage`.

## References
`Midfall/Reference/Calldata/Codec.lean` (`calldataOf`), `Midfall/Gen/MemoryMap.lean` (positions);
template `Halo2Verifier.sol:75-77`, `VkLoading.yul:102-112`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Ir.Bytes (wordBytes)
open Midfall.Proofs.Yul.Bytes (wordBytes_length words_length)
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientSection)

/-! ### No address overflows -/

section Bounds
variable {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
  {Q : QuotientSection} {codehash : ℕ} {A : Artifacts}

/-- **No address in the calldata overflows.**

    In words: in an assembled contract the last public input ends below `2^256`. The memory layout
    of the meaning has every region below `2^32`; the region of the key starts after the
    transcript's buffer, and that buffer has a word for each public input and for each word of the
    proof. No check of the planner is used. -/
theorem calldata_bound (hA : Assembled H I z p c Q codehash A) :
    p.layout.instanceCptr + 32 * p.ni < 2 ^ 256 := by
  have hb := A.ctx.L.bounded "vk"
  rw [hA.vk] at hb
  have hm : p.layout.low + 32 * p.layout.transcriptWords ≤ p.layout.vkMptr := by
    show p.layout.transcriptEnd ≤ _
    unfold Midfall.Gen.LayoutPlan.vkMptr
    simp only [List.foldl_cons, List.foldl_nil]
    omega
  have h1 : p.ni ≤ p.layout.transcriptWords := by
    have : p.layout.numInstances = p.ni := rfl
    unfold Midfall.Gen.LayoutPlan.transcriptWords
    dsimp only
    omega
  have h2 : p.layout.proofLen ≤ 32 * p.layout.transcriptWords := by
    unfold Midfall.Gen.LayoutPlan.transcriptWords Midfall.Gen.LayoutPlan.proofLen
    dsimp only
    omega
  have h3 : p.layout.instanceCptr = 100 + p.layout.proofLen + 32 := rfl
  change p.layout.vkMptr + 32 * p.layout.payloadWords < 2 ^ 32 at hb
  have h4 : (2 : ℕ) ^ 32 < 2 ^ 34 := by decide
  have h5 : (2 : ℕ) ^ 34 < 2 ^ 256 := by decide
  omega

/-- **No address of the Lagrange table overflows.** It is the hypothesis `ha` of
    `lagrange_refines` (`Stages/Lagrange/Refines.lean`).

    In words: the memory of an assembled contract, below `2^32`, holds the scratch of the batch
    inversion, which has a word for each input but two; and the table starts below that scratch. -/
theorem lagrange_bound (hA : Assembled H I z p c Q codehash A) :
    p.lagrange.xN + 32 * (p.lagrange.den + 1) < 2 ^ 256 := by
  have hb := A.ctx.L.bounded "inv"
  rw [hA.inv] at hb
  have h1 : p.lagrange.xN = p.layout.thetaMptr + 32 * 26 := rfl
  have h2 : p.layout.thetaMptr + 32 * 26 ≤ p.layout.selectorAccMptr + 32 * 26 := by
    unfold Midfall.Gen.LayoutPlan.selectorAccMptr Midfall.Gen.LayoutPlan.commsBase
      Midfall.Gen.LayoutPlan.evalsMptr Midfall.Gen.LayoutPlan.window
    omega
  have h3 : p.layout.selectorAccMptr + p.layout.batchInvertBytes ≤ p.layout.traceMptr := by
    have key : ∀ (l : List ℕ) (a m : ℕ), a ∈ l ∨ a ≤ m → a ≤ l.foldl max m := by
      intro l
      induction l with
      | nil => intro a m h; exact h.elim (fun h => nomatch h) id
      | cons b l ih =>
          intro a m h
          refine ih a _ (h.elim (fun h => ?_) fun h => .inr (h.trans (le_max_left _ _)))
          rcases List.mem_cons.mp h with rfl | h
          · exact .inr (le_max_right _ _)
          · exact .inl h
    unfold Midfall.Gen.LayoutPlan.traceMptr
    dsimp only
    have up : ∀ a m : ℕ, a ≤ m → a ≤ (m + 31) / 32 * 32 := fun a m h => by omega
    refine up _ _ (key _ _ 0 (.inl ?_))
    simp only [List.mem_cons, true_or, or_true]
  have h4 : 32 * (p.lagrange.den + 1) ≤ p.layout.batchInvertBytes + 64 := by
    show 32 * (p.ni + p.protocol.rotationLast + (if p.ni = 0 then 1 else 0) + 1) ≤
      6 * 32 +
        32 * ((if p.ni = 0 then 1 else p.ni) + p.protocol.rotationLast + 1 - 2) + 64
    split <;> omega
  change p.layout.selectorAccMptr + 32 * ((p.layout.traceMptr - p.layout.selectorAccMptr) / 32) <
    2 ^ 32 at hb
  have h5 : (2 : ℕ) ^ 32 < 2 ^ 34 := by decide
  have h6 : (2 : ℕ) ^ 34 < 2 ^ 256 := by decide
  omega

end Bounds

/-! ### Words at the start of a piece -/

/-- **A word that is a piece of a list of bytes** is read back at the piece's position. -/
theorem wordFrom_piece {l A B : List UInt8} {w : U256} {n : ℕ} (h : l = A ++ (wordBytes w ++ B))
    (hn : A.length = n) : wordFrom l n = w := by
  subst h hn
  refine wordFrom_of_take ?_
  rw [List.drop_left, ← wordBytes_length w, List.take_left]

variable {G : Type}

open Midfall.Generator in
/-- **The calldata of an encoding, word by word**: the selector's four bytes, then the words `0x40`,
    the position of the public inputs, and the proof's length, the proof, the number of public
    inputs, and the public inputs `ws`. -/
theorem calldataOf_words (g1 : G1Codec G) (ms : List (Msg (Fr r) G)) (ws : List U256)
    (hp : (encodeContractProof g1 ms).size + 0x60 < 2 ^ 256) (hw : ws.length < 2 ^ 256) :
    (calldataOf g1 ms ws).data.toList = fnSigVerifyProof.data.toList ++
      (wordBytes 0x40 ++ (wordBytes (BitVec.ofNat 256 (0x60 + (encodeContractProof g1 ms).size)) ++
        (wordBytes (BitVec.ofNat 256 (encodeContractProof g1 ms).size) ++
          ((encodeContractProof g1 ms).data.toList ++
            (wordBytes (BitVec.ofNat 256 ws.length) ++ ws.flatMap wordBytes))))) := by
  rw [calldataOf_eq]
  simp only [bytesFromNats_append, append_toList, words_bytes, bytesFromNats_bytesToNats,
    bytesFromNats_toU256BeBytes, List.append_assoc]
  rw [wordBytes_ofNat (by omega), wordBytes_ofNat (by omega), wordBytes_ofNat hw,
    show (0x40 : U256) = BitVec.ofNat 256 0x40 from rfl, wordBytes_ofNat (by decide)]

/-- The first word of a calldata that starts with the selector, shifted right, is the selector. -/
theorem selector_word (B : List UInt8) :
    wordFrom (Midfall.Generator.fnSigVerifyProof.data.toList ++ B) 0 >>> 224 =
      BitVec.ofNat 256 selectorVerifyProof := by
  apply BitVec.eq_of_toNat_eq
  have h := Midfall.Proofs.Yul.Bytes.wordFrom_shr
    (Midfall.Generator.fnSigVerifyProof.data.toList ++ B) 0 4 (by omega)
  rw [show 8 * (32 - 4) = 224 from rfl] at h
  rw [h, show Midfall.Generator.fnSigVerifyProof.data.toList = [0x1e, 0x8e, 0x1e, 0x13] from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  simp [List.range_succ, YulSemantics.EVM.byteFrom, selectorVerifyProof]

variable {p : Plan} {g1 : G1Codec G}

/-- The numbers of an encoding with the plan's kinds: the size of the proof, and that it is small if
    no address overflows. -/
theorem proof_size [Group G] (hc : G1CodecLaws g1) {ms : List (Msg (Fr r) G)}
    (hk : ms.map Msg.slot = planKinds p) :
    (encodeContractProof g1 ms).size = p.layout.proofLen := by
  rw [encodeContractProof_size g1 hc, hk, planKinds_size]

/-- **The head of an encoding.**

    In words: the calldata made from `ni` public inputs and messages of the plan's kinds selects
    `verifyProof` and has the shape that the contract checks.

    Hypotheses: `hb`, no address overflows (`calldata_bound`); `hn`, as many public inputs as the
    plan says; `hk`, messages of the plan's kinds, in the plan's order.

    It does not say that a calldata of this shape is an encoding. -/
theorem calldata_head [Group G] (hc : G1CodecLaws g1)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) G)) (hn : inst.size = p.ni) (hk : ms.map Msg.slot = planKinds p) :
    Shell.Selects (calldataOf g1 ms (inst.toList.map frWord)) ∧
      ShapeOk (calldataOf g1 ms (inst.toList.map frWord)).data.toList p := by
  have hs := proof_size hc hk
  have hi : p.layout.instanceCptr = 100 + p.layout.proofLen + 32 := rfl
  have hc' : p.layout.numInstanceCptr = 100 + p.layout.proofLen := rfl
  have hl : (inst.toList.map frWord).length = p.ni := by simp [hn]
  have h := calldataOf_words g1 ms (inst.toList.map frWord) (by omega) (by omega)
  have hlen : (encodeContractProof g1 ms).data.toList.length = p.layout.proofLen := by
    rw [toList_length, hs]
  have h4 : Midfall.Generator.fnSigVerifyProof.data.toList.length = 4 := rfl
  rw [hs, hl] at h
  rw [Shell.Selects, h]
  refine ⟨⟨?_, selector_word _⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [List.length_append, h4]; omega
  · simp only [List.length_append, words_length, wordBytes_length, h4, hlen, hl, hi]; omega
  · exact wordFrom_piece rfl h4
  · refine (wordFrom_piece (A := Midfall.Generator.fnSigVerifyProof.data.toList ++
      wordBytes 0x40) (by rw [List.append_assoc]) ?_).trans ?_
    · simp only [List.length_append, wordBytes_length, h4]
    · rw [hc']; congr 1; omega
  · refine wordFrom_piece (A := Midfall.Generator.fnSigVerifyProof.data.toList ++
      (wordBytes 0x40 ++ wordBytes (BitVec.ofNat 256 (0x60 + p.layout.proofLen))))
      (by simp only [List.append_assoc]; rfl) ?_
    simp only [List.length_append, wordBytes_length, h4]
  · refine wordFrom_piece (A := Midfall.Generator.fnSigVerifyProof.data.toList ++
      (wordBytes 0x40 ++ (wordBytes (BitVec.ofNat 256 (0x60 + p.layout.proofLen)) ++
        (wordBytes (BitVec.ofNat 256 p.layout.proofLen) ++
          (encodeContractProof g1 ms).data.toList)))) (by simp only [List.append_assoc]; rfl) ?_
    simp only [List.length_append, wordBytes_length, h4, hlen, hc']; omega

/-- **The public inputs of an encoding are where the sections read them.**

    In words: word `j` of the array of public inputs is the canonical word of input `j`.
    Used by the accumulator, the transcript and the Lagrange block. -/
theorem instCd_of_calldataOf [Group G] (hc : G1CodecLaws g1) {env : ExecEnv} (inst : Array (Fr r))
    (ms : List (Msg (Fr r) G)) (hn : inst.size = p.ni) (hk : ms.map Msg.slot = planKinds p)
    (hcd : env.calldata = (calldataOf g1 ms (inst.toList.map frWord)).data.toList) :
    InstCd env p inst :=
  ⟨hn, (calldata_parts hc p inst ms hn hk hcd).2.2.2⟩

/-! ### The messages -/

/-- The offset of a message is the size of the encoding of the messages before it. -/
theorem slotOffset_eq [Group G] (hc : G1CodecLaws g1) (ms : List (Msg (Fr r) G)) (i : ℕ) :
    slotOffset (ms.map Msg.slot) i =
      Midfall.Gen.proofCptr + (encodeContractProof g1 (ms.take i)).size := by
  have h : ∀ K : List WireSlot, eipWidthSum K = (K.map widthOf).sum := by
    intro K
    induction K with
    | nil => rfl
    | cons k K ih => rw [eipWidthSum_cons, ih, List.map_cons, List.sum_cons]; cases k <;> rfl
  rw [slotOffset, encodeContractProof_size g1 hc, h, ← List.map_take]

/-- **The bytes of message `i`** are at its offset in the calldata. -/
theorem msg_bytes [Group G] (hc : G1CodecLaws g1) (ws : List U256) (ms : List (Msg (Fr r) G))
    (i : ℕ) (m : Msg (Fr r) G) (hm : ms[i]? = some m) :
    ((calldataOf g1 ms ws).data.toList.drop (slotOffset (ms.map Msg.slot) i)).take
      (msgContractBytes g1 m).size = (msgContractBytes g1 m).data.toList := by
  obtain ⟨A, B, hA, -, he⟩ := calldataOf_split g1 ms ws
  have hi : i < ms.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hm; cases hm
  have hcut : ms = ms.take i ++ m :: ms.drop (i + 1) := by
    have h1 := (List.take_append_drop i ms).symm
    rwa [List.drop_eq_getElem_cons hi, show ms[i] = m by
      rw [List.getElem?_eq_getElem hi] at hm; exact Option.some.inj hm] at h1
  have hE : (encodeContractProof g1 ms).data.toList =
      (encodeContractProof g1 (ms.take i)).data.toList ++ ((msgContractBytes g1 m).data.toList ++
        (encodeContractProof g1 (ms.drop (i + 1))).data.toList) := by
    conv_lhs => rw [hcut]
    rw [encodeContractProof_append, encodeContractProof_cons, append_toList, append_toList]
  rw [slotOffset_eq hc, he, hE, ← hA, list_drop_offset_append, ← toList_length, ← toList_length,
    List.append_assoc, List.append_assoc, List.drop_left, List.take_left]

/-- **The messages of an encoding are where the transcript reads them.**

    In words: message `i` starts at `slotOffset` of the kinds before it; a point is there as its 128
    bytes, in four words, a scalar as its canonical word.

    It needs no plan. The offsets of the plan (`evalsCptr`, `fComCptr`, …) are `slotOffset` at the
    positions of `planKinds`: arithmetic, by the section that uses them. -/
theorem cd_msg [Group G] (hc : G1CodecLaws g1) {env : ExecEnv} (insts : List Word256)
    (ms : List (Msg (Fr r) G)) (hcd : env.calldata = (calldataOf g1 ms insts).data.toList) (i : ℕ)
    (m : Msg (Fr r) G) (hm : ms[i]? = some m) :
    match m with
    | .g1 Q => ∀ j < 4, wordFrom env.calldata (slotOffset (ms.map Msg.slot) i + 32 * j) =
        ptWord g1 Q j
    | .fr a => wordFrom env.calldata (slotOffset (ms.map Msg.slot) i) = wd a := by
  have h := msg_bytes hc insts ms i m hm
  rw [← hcd] at h
  cases m with
  | g1 Q =>
    intro j hj
    have hs : (msgContractBytes g1 (.g1 Q : Msg (Fr r) G)).size = 128 := hc.eipWidth Q
    rw [hs] at h
    rw [wordFrom_slice _ _ 128 _ (by omega), h]
    rfl
  | fr a =>
    refine wordFrom_of_take ?_
    have hs : (msgContractBytes g1 (.fr a : Msg (Fr r) G)).size = 32 := natToBytesBE_size a.val 32
    rw [hs] at h
    exact h.trans (wordBytes_wd a).symm

end Midfall.Proofs.Algebra.Stages
