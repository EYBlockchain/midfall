import Midfall.Proofs.Algebra.Stages.Opening.CallsMsm
import Midfall.Proofs.Algebra.Stages.Transcript.Encoding
import Midfall.Spec.Precompiles

/-!
# Midfall.Proofs.Algebra.Stages.Opening.CallsWords: the calls of the curve precompiles on words

## Purpose
The code gives a precompile the bytes of some words of the store, and reads the answer as words.
This file says what the honest precompiles answer when the words hold typed points and scalars, and
what the statement `if success { success := staticcall(…) … }` then does to the store. Layer:
algebra (SPEC §10), part 1. Needed by the sub-blocks 5 and 6 of the opening section, by the batching
and by the accumulator's check.

## Main definitions
None.

## Main statements
* `wordsBytes_of_words`: **words read from a byte string, written back, are the string.**
* `honest_output`: an honest precompile answers what the model computes.
* `sent_msm`: the shape that the assumption asks for, for a multiplication.
* `msm_answer`: **the call of `G1MSM`.**
* `add_answer`: **the call of `G1ADD`.**
* `flagCall_point`: **the guarded call whose answer is a point.**

## Proof strategy
Bytes: byte `j` of the words is byte `j % 32` of the word `j / 32`, on both sides. The two answers:
the input is the model's frame (`g1MsmFrame`, `g1AddFrame`), whose answer is `g1MsmOutput_pairs` or
the clause `g1Add`. The guarded call: the answer is as long as the output, so it replaces the four
words, and `success` is set to the value 1 that it has.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds` and `G1CodecLaws`, as hypotheses.

## Not covered
Calls that fail: they do not occur on typed points.

## References
`Midfall/Spec/Precompiles.lean`; `Midfall/Ir/Sem.lean` (`callFlag`); `Word/Modexp.lean` (the same
steps for `scalar_inv`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom byteFrom loadWord byteAt)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars semL look)
open Midfall.Ir.Bytes (wordBytes wordsBytes overlay)
open Midfall.Proofs.Yul.Bytes
open Midfall.Lowering (natToBytesBE_size)

/-! ### Words and bytes -/

/-- **Words read from a byte string, written back, are the string**: if `l` has `32 n` bytes and the
    word `j < n` is the word of `l` at `32 j`, then the bytes of the `n` words are `l`. -/
theorem wordsBytes_of_words (l : List UInt8) (n : ℕ) (f : ℕ → U256) (hl : l.length = 32 * n)
    (hf : ∀ j < n, f j = wordFrom l (32 * j)) : wordsBytes f n = l := by
  have hlen := wordsBytes_length f n
  refine List.ext_getElem (hlen.trans hl.symm) fun j h1 h2 => ?_
  have hj : j < 32 * n := by omega
  have h := wordsBytes_getD f n j hj
  have hw : byteAt (wordFrom l (32 * (j / 32))) (31 - j % 32) =
      byteFrom l (32 * (j / 32) + j % 32) :=
    byteAt_loadWord (fun a => byteFrom l a) (32 * (j / 32)) (j % 32) (by omega)
  rw [hf (j / 32) (by omega), hw, show 32 * (j / 32) + j % 32 = j by omega] at h
  simpa [List.getD_eq_getElem?_getD, byteFrom, h1, h2] using h

/-- The bytes of the four words of a point are its encoding. -/
theorem wordsBytes_pt {G : Type} [Group G] {g1 : G1Codec G} (hc : G1CodecLaws g1) (Q : G)
    (f : ℕ → U256) (hf : ∀ j < 4, f j = ptWord g1 Q j) :
    wordsBytes f 4 = (g1.toEip Q).data.toList :=
  wordsBytes_of_words _ 4 f (hc.eipWidth Q) hf

/-! ### The answers -/

/-- **An honest precompile answers what the model computes**, on an input that the model accepts and
    that has the shape of the contract's calls (`hs`, `Midfall.Spec.SentByContract`: the caller
    gives the length). -/
theorem honest_output {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) {rel : Midfall.Yul.ExternalCallRelation}
    (hr : rel ∈ Midfall.Yul.honestRelations product) (b : Bytes) {o : Bytes}
    (hs : SentByContract rel.address b.data.toList)
    (hv : rel.validInput b = true) (ho : rel.output b = some o) :
    Pc rel.address b.data.toList = some o.data.toList := by
  rw [hP rel hr _ hs]
  simp [Midfall.Yul.ExternalCallRelation.respond, hv, ho]

/-- **`k ≥ 1` pairs of five words are a multiplication that the contract can send**: 160 bytes for
    each pair. Used by `msm_answer`, `msm_points`. -/
theorem sent_msm (k : ℕ) (hk : 0 < k) (f : ℕ → U256) :
    SentByContract (BitVec.ofNat 256 0x0c) (wordsBytes f (5 * k)) := by
  have hl : (wordsBytes f (5 * k)).length = 160 * k := by rw [wordsBytes_length]; omega
  exact .inr (.inr (.inl ⟨rfl, by omega, k, hl⟩))

section Answers
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

omit [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
/-- The words of a list of pairs, four for each point and one for each scalar, are the bytes of the
    model's frame. -/
theorem msmFrame_words (hc : G1CodecLaws g1) : ∀ (ps : List (G₁ × Fr r)) (f : ℕ → U256),
    (∀ i q, ps[i]? = some q → (∀ j < 4, f (5 * i + j) = ptWord g1 q.1 j) ∧
      f (5 * i + 4) = wd q.2) →
    wordsBytes f (5 * ps.length) =
      (Midfall.Yul.g1MsmFrame (ps.map fun q => (g1.toEip q.1, frToInputBE q.2))).data.toList
  | [], f, _ => rfl
  | q :: ps, f, h => by
      have h0 := h 0 q rfl
      have h1 : wordsBytes f 5 =
          (g1.toEip q.1).data.toList ++ (frToInputBE q.2).data.toList := by
        rw [show 5 = 4 + 1 from rfl, wordsBytes_succ, wordsBytes_pt hc q.1 f fun j hj => by
          simpa using h0.1 j hj, show f 4 = wd q.2 by simpa using h0.2, wordBytes_wd]
      have h2 := msmFrame_words hc ps (fun j => f (5 + j)) fun i p hp => by
        have := h (i + 1) p hp
        rw [show 5 * (i + 1) = 5 + 5 * i by omega] at this
        exact ⟨fun j hj => by rw [← this.1 j hj, Nat.add_assoc], by
          rw [← this.2, Nat.add_assoc]⟩
      rw [List.length_cons, show 5 * (ps.length + 1) = 5 + 5 * ps.length by omega,
        wordsBytes_add, h1, h2, List.map_cons, frame_cons, ByteArray.toList_data_append,
        ByteArray.toList_data_append, List.append_assoc]

/-- **The call of `G1MSM` on words.** If the words `f 0, …, f (5k-1)` hold `k ≥ 1` pairs, four words
    of a point and one scalar each, the precompile at `0x0c` answers with the 128 bytes of
    `Σ s·Q`. -/
theorem msm_answer (hP : HonestPrecompiles Pc product) (h : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (ps : List (G₁ × Fr r)) (hne : ps ≠ []) (f : ℕ → U256)
    (hf : ∀ i q, ps[i]? = some q →
      (∀ j < 4, f (5 * i + j) = ptWord g1 q.1 j) ∧ f (5 * i + 4) = wd q.2) :
    Pc (BitVec.ofNat 256 0x0c) (Midfall.Ir.Bytes.wordsBytes f (5 * ps.length)) =
      some (g1.toEip (ps.map fun q => gsmul q.2 q.1).prod).data.toList := by
  -- `k ≥ 1` pairs of five words are a positive multiple of 160 bytes
  have hs := sent_msm ps.length (List.length_pos_iff.2 hne) f
  rw [msmFrame_words hc ps f hf] at hs ⊢
  have ho := g1MsmOutput_pairs h hc ps hne
  refine honest_output hP (rel := Midfall.Yul.g1MsmRelation)
    (by simp [Midfall.Yul.honestRelations]) _ hs ?_ ho
  show Midfall.Yul.g1MsmValidInput _ = true
  rw [Midfall.Yul.g1MsmValidInput, g1MsmPairs_frame hc ps hne]
  exact msmPairs_valid h ps

/-- **The call of `G1ADD` on words**: eight words that hold the points `P`, `Q`; the answer is the
    128 bytes of `P + Q`. -/
theorem add_answer (hP : HonestPrecompiles Pc product) (h : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (Q R : G₁) (f : ℕ → U256)
    (hQ : ∀ j < 4, f j = ptWord g1 Q j) (hR : ∀ j < 4, f (4 + j) = ptWord g1 R j) :
    Pc (BitVec.ofNat 256 0x0b) (Midfall.Ir.Bytes.wordsBytes f 8) =
      some (g1.toEip (Q * R)).data.toList := by
  have ho := h.g1Add Q R
  have hw : wordsBytes f 8 =
      (Midfall.Yul.g1AddFrame (g1.toEip Q) (g1.toEip R)).data.toList := by
    rw [show 8 = 4 + 4 from rfl, wordsBytes_add, wordsBytes_pt hc Q f hQ,
      wordsBytes_pt hc R _ hR, Midfall.Yul.g1AddFrame, bytesAppend_eq_append,
      ByteArray.toList_data_append]
  -- the model's answer exists, so its input was accepted
  have hv : ∀ b o : Bytes, Midfall.Yul.g1AddOutput b = some o →
      Midfall.Yul.g1AddValidInput b = true := by
    intro b o
    unfold Midfall.Yul.g1AddOutput
    split
    · split
      · exact fun _ => ‹_›
      · intro h; cases h
    · intro h; cases h
  have e1 : Midfall.Yul.g1AddRelation.output = Midfall.Yul.g1AddOutput := rfl
  have e2 : Midfall.Yul.g1AddRelation.validInput = Midfall.Yul.g1AddValidInput := rfl
  have hs : SentByContract (BitVec.ofNat 256 0x0b) (wordsBytes f 8) :=
    .inr (.inl ⟨rfl, wordsBytes_length f 8⟩)
  rw [hw] at hs ⊢
  exact honest_output hP (rel := Midfall.Yul.g1AddRelation)
    (by simp [Midfall.Yul.honestRelations]) (Midfall.Yul.g1AddFrame (g1.toEip Q) (g1.toEip R)) hs
    (by rw [e2]; exact hv _ _ ho) (by rw [e1]; exact ho)

/-! ### The guarded call -/

omit [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
/-- **The statement `if success { success := staticcall(…) … }` on the good path.**

    Reading: `success` is 1 and the precompile answers the call's input with the 128 bytes of the
    point `Q`. Then the statement ends with the same variables, the four output words hold `Q`, and
    every other slot is unchanged. -/
theorem flagCall_point (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store)
    (site : ℕ) (io : Midfall.Ir.PCallIO) (hw : io.outW = 4) (Q : G₁)
    (hV : look V "success" = some 1)
    (ha : Pc (BitVec.ofNat 256 io.addr)
      (Midfall.Ir.Bytes.wordsBytes (fun j => σ (.mem io.inR (io.inI + j))) io.inW) =
        some (g1.toEip Q).data.toList) :
    ∃ σ', semL C env (Oracle.ordinary Pc)
        [(Midfall.Ir.flagCallIfPC "success" site io).toACode] V σ = .next V σ' ∧
      RepPt g1 io.outR io.outI Q σ' ∧ ∀ k, ¬ regionW io.outR io.outI 4 k → σ' k = σ k := by
  have hlen : (g1.toEip Q).data.toList.length = 128 := hc.eipWidth Q
  have hok : io.toCallIO.lenOk (g1.toEip Q).data.toList = true := by
    rw [Midfall.Ir.CallIO.lenOk, hlen]
    simp [Midfall.Ir.PCallIO.toCallIO, hw]
  refine ⟨Store.setOut σ io.toCallIO (g1.toEip Q).data.toList, ?_, ?_, ?_⟩
  · have hin : io.toCallIO.input σ =
        wordsBytes (fun j => σ (.mem io.inR (io.inI + j))) io.inW := rfl
    have hv : Midfall.Ir.vset V "success" (YulSemantics.EVM.b2w true) = V :=
      vset_self V "success" _ hV
    have hne : (1 : U256) ≠ 0 := by decide
    rw [semL_single, Midfall.Ir.flagCallIfPC, Midfall.Ir.PCode.toACode, Midfall.Ir.ACode.sem]
    simp only [Midfall.Ir.PExpr.toAExpr, Midfall.Ir.AExpr.eval, hV, Option.getD_some, ne_eq, hne,
      not_false_iff, ite_true, Midfall.Ir.toACodeL, Midfall.Ir.PCode.toACode, semL_single,
      Midfall.Ir.ACode.sem, Oracle.ordinary]
    rw [hin, show io.toCallIO.addr = io.addr from rfl, ha]
    simp only [hok, hv, blockRes_next, restoreV_same V V rfl]
  · intro j hj
    have hj' : io.outI ≤ io.outI + j ∧ io.outI + j < io.outI + io.outW := by omega
    show (if io.outR = io.outR ∧ io.outI ≤ io.outI + j ∧ io.outI + j < io.outI + io.outW then _
      else _) = _
    rw [ite_eq_left ⟨rfl, hj'⟩, Midfall.Ir.CallIO.answer, overlay_same_len,
      show io.toCallIO.outI = io.outI from rfl, Nat.add_sub_cancel_left]
    · rfl
    · rw [wordsBytes_length, hlen]
      show 128 = 32 * io.outW
      rw [hw]
  · intro k hk
    cases k with
    | var x => rfl
    | mem q j =>
        refine ite_eq_right fun h => hk ⟨j - io.outI, ?_, ?_⟩
        · have h3 : j < io.outI + io.outW := h.2.2
          omega
        · have h2 : io.outI ≤ j := h.2.1
          rw [show io.outI + (j - io.outI) = j by omega, show q = io.outR from h.1]

end Answers

end Midfall.Proofs.Algebra.Stages
