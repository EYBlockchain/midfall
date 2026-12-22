import Midfall.Proofs.Algebra.Meaning.Transcript
import Midfall.Proofs.Algebra.Stages.TranscriptCode
import Midfall.Spec.Assumptions.Eip2537

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Encoding: words and bytes of an encoding

## Purpose
The transcript section reads words of the calldata and hashes words of memory; the typed walk
absorbs bytes. This file relates the two: which bytes the words of a stretch of calldata are, that
the encoding of a point passes the contract's range checks, and where the proof and the public
inputs are in an encoding. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `wordBytes_wd`, `wordBytes_ofNat`, `wordBytes_word`: the bytes of a word that the code absorbs are
  the bytes that the typed walk absorbs.
* `wordsBytes_wordFrom`: the bytes of a run of calldata words are that stretch of the calldata.
* `wordFrom_slice`, `wordFrom_of_take`: a calldata word, from the bytes around it.
* `g1Ok_of_toEip`: **the encoding of a point passes the range checks**.
* `calldata_parts`: **where the proof and the public inputs are**.

## Proof strategy
`g1Ok_of_toEip`: the Reference's decoder makes the same checks on numbers (`g1WordsOk_toEip`), and
`cdWord_eq` says that it reads the same words. `calldata_parts`: `calldataOf_eq`, as five lists of
bytes, then `list_drop_offset_append` for each piece.

## Assumptions
The laws of the point codec (`G1CodecLaws`), a hypothesis.

## Not covered
The converse, what a calldata that is not an encoding contains: `Stages/Garbage/Decode.lean`.

## References
`Midfall/Reference/Calldata/Codec.lean`; `Midfall/Proofs/Yul/Bytes.lean`; template
`AssemblyHelpers.yul:80-90` (the range checks).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w byteFrom loadWord byteAt)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes
open Midfall.Gen (Plan)

/-! ### The bytes of a word -/

/-- The bytes of a number that fits in a word. -/
theorem wordBytes_ofNat {v : ℕ} (hv : v < 2 ^ 256) :
    wordBytes (BitVec.ofNat 256 v) = (natToBytesBE v 32).data.toList := by
  rw [wordBytes_eq, bytesNatBE_eq_natToBytesBE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- The bytes of a digest are those that the typed squeeze leaves. -/
theorem wordBytes_word (w : U256) : wordBytes w = (wordToBytesBE w).data.toList := by
  rw [wordBytes_eq, bytesNatBE_eq_natToBytesBE]; rfl

/-- The bytes of a field element's word are those that the typed walk absorbs. -/
theorem wordBytes_wd (a : Fr r) : wordBytes (wd a) = (frToInputBE a).data.toList :=
  wordBytes_ofNat (Nat.lt_trans (ZMod.val_lt a) (by decide))

/-- Runs of equal words have equal bytes. -/
theorem wordsBytes_congr {f g : ℕ → U256} {n : ℕ} (h : ∀ j < n, f j = g j) :
    wordsBytes f n = wordsBytes g n := by
  induction n with
  | zero => simp [wordsBytes]
  | succ n ih =>
      rw [wordsBytes_succ, wordsBytes_succ, ih fun j hj => h j (by omega), h n (by omega)]

/-- The bytes of `n + m` words. -/
theorem wordsBytes_add (f : ℕ → U256) (n m : ℕ) :
    wordsBytes f (n + m) = wordsBytes f n ++ wordsBytes (fun j => f (n + j)) m := by
  induction m with
  | zero => simp [wordsBytes]
  | succ m ih => rw [← Nat.add_assoc, wordsBytes_succ, ih, wordsBytes_succ, List.append_assoc]

/-! ### Words of a list of bytes -/

/-- A word inside a stretch of `n` bytes is a word of that stretch. -/
theorem wordFrom_slice (cd : List UInt8) (o n q : ℕ) (h : q + 32 ≤ n) :
    wordFrom cd (o + q) = wordFrom ((cd.drop o).take n) q := by
  unfold wordFrom
  refine Yul.Word.foldl_congr _ _ _ (fun k hk acc => ?_) _
  have hk := List.mem_range.mp hk
  simp only [byteFrom, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]

/-- A word is known when its 32 bytes are. -/
theorem wordFrom_of_take {cd : List UInt8} {q : ℕ} {w : U256}
    (h : (cd.drop q).take 32 = wordBytes w) : wordFrom cd q = w := by
  rw [show q = q + 0 from rfl, wordFrom_slice cd q 32 0 (by omega), h, wordFrom_wordBytes]

/-- The bytes of a word read inside a list are the list's. -/
theorem wordBytes_wordFrom (cd : List UInt8) (q : ℕ) (h : q + 32 ≤ cd.length) :
    wordBytes (wordFrom cd q) = (cd.drop q).take 32 := by
  apply List.ext_getElem (by simp [wordBytes]; omega)
  intro i h1 h2
  have hi : i < 32 := by simpa [wordBytes] using h1
  have hb := byteAt_loadWord (fun a => byteFrom cd a) q i hi
  have hw : wordFrom cd q = loadWord (fun a => byteFrom cd a) q := rfl
  simp only [wordBytes, List.getElem_map, List.getElem_range]
  rw [hw, hb]
  simp [byteFrom, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show q + i < cd.length by omega)]

/-- **The bytes of a run of words read from the list are that stretch of it.** -/
theorem wordsBytes_wordFrom (cd : List UInt8) (q n : ℕ) (h : q + 32 * n ≤ cd.length) :
    wordsBytes (fun j => wordFrom cd (q + 32 * j)) n = (cd.drop q).take (32 * n) := by
  induction n with
  | zero => simp [wordsBytes]
  | succ n ih =>
    rw [wordsBytes_succ, ih (by omega), wordBytes_wordFrom _ _ (by omega), ← List.drop_drop,
      Nat.mul_succ, List.take_add]

/-- The bytes of an append. -/
theorem append_toList (a b : Bytes) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

/-- The number of bytes. -/
theorem toList_length (b : Bytes) : b.data.toList.length = b.size := Array.length_toList

/-! ### The encoding of a point -/

/-- The word that the Reference's decoder reads is the machine's. -/
theorem cdWord_eq (cd : List UInt8) (i : ℕ) : cdWord ⟨cd.toArray⟩ i = wordFrom cd i := by
  have h := wordFrom_shr cd i 32 (by omega)
  have h0 : wordFrom cd i >>> (8 * (32 - 32)) = wordFrom cd i := BitVec.ushiftRight_zero _
  rw [h0] at h
  apply BitVec.eq_of_toNat_eq
  rw [h]
  have hl : ∀ j, ((cd.drop (i + j)).head?.map UInt8.toNat).getD 0 =
      (byteFrom cd (i + j)).toNat := by
    intro j
    rw [List.head?_drop, byteFrom, List.getD_eq_getElem?_getD]
    cases cd[i + j]? <;> rfl
  simp only [cdWord, hl]
  rw [BitVec.toNat_ofNat, ← h]
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

/-- One coordinate below the base field's modulus passes the range check: the check compares the
    high word with that of the modulus, and the low word if they are equal. -/
theorem rangeOk_of {hi lo : U256} (h1 : hi.toNat < 2 ^ 128)
    (h2 : hi.toNat * 2 ^ 256 + lo.toNat < pBase) :
    rangeOk (hi &&& BitVec.ofNat 256 mask128) lo := by
  have hm : hi &&& BitVec.ofNat 256 mask128 = hi := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show mask128 % 2 ^ 256 = 2 ^ 128 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h1]
  have hp : pBase = bPHi * 2 ^ 256 + bPLo + 1 := by decide
  have hH : (BitVec.ofNat 256 bPHi).toNat = bPHi := by decide
  have hL : (BitVec.ofNat 256 bPLo).toNat = bPLo := by decide
  have hb : bPLo < 2 ^ 256 := by decide
  have hlo := lo.isLt
  rw [hp] at h2
  rw [hm, rangeOk]
  by_cases h : hi.toNat < bPHi
  · have h3 : hi.ult (BitVec.ofNat 256 bPHi) = true := by
      rw [BitVec.ult, hH]; exact decide_eq_true h
    simp [h3, b2w]
  · have he : hi.toNat = bPHi := by
      generalize (2 : ℕ) ^ 256 = M at *
      by_contra hne
      have h4 : (bPHi + 1) * M ≤ hi.toNat * M := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at h4
      omega
    have he' : hi = BitVec.ofNat 256 bPHi := BitVec.eq_of_toNat_eq (he.trans hH.symm)
    have h5 : (BitVec.ofNat 256 bPLo).ult lo = false := by
      rw [BitVec.ult, hL]
      rw [he] at h2
      exact decide_eq_false (by omega)
    rw [he', h5]
    decide

/-- **The encoding of a point passes the contract's range checks.**

    In words: if the calldata has the 128-byte form of a point at byte `o`, the four checks of
    `common_uncompressed_g1` hold there. This is why no section rejects a point on the good path.

    What it does not say: anything about bytes that are not the form of a point; those that pass
    the checks and are not on the curve are rejected later, by the precompiles. -/
theorem g1Ok_of_toEip {G : Type} [Group G] {g1 : G1Codec G} (hc : G1CodecLaws g1) (Q : G)
    (cd : List UInt8) (o : ℕ) (h : (cd.drop o).take 128 = (g1.toEip Q).data.toList) :
    g1Ok cd o := by
  have hw := g1WordsOk_toEip g1 hc Q
  have hs : ∀ q, q + 32 ≤ 128 → cdWord (g1.toEip Q) q = wordFrom cd (o + q) := fun q hq => by
    rw [wordFrom_slice cd o 128 q hq, h, ← cdWord_eq]
  unfold g1WordsOk at hw
  simp only [Nat.zero_add, hs 0 (by omega), hs 32 (by omega), hs 64 (by omega), hs 96 (by omega),
    Bool.and_eq_true, decide_eq_true_eq, Nat.add_zero] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
  have hz : ∀ w : U256, w.toNat < 2 ^ 128 → w >>> 128 = 0#256 := fun w hw => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hw]
    rfl
  exact ⟨hz _ h1, hz _ h2, rangeOk_of h1 h3, rangeOk_of h2 h4⟩

/-! ### The pieces of an encoding -/

/-- The words `ws`, as bytes: word `j` is 32 bytes from byte `32 j` on. -/
theorem words_at (ws : List U256) : ∀ j < ws.length,
    ((ws.flatMap wordBytes).drop (32 * j)).take 32 = wordBytes (ws.getD j 0) := by
  induction ws with
  | nil => intro j h; simp at h
  | cons w ws ih =>
    intro j h
    cases j with
    | zero => simp [wordBytes_length]
    | succ j =>
      have h := ih j (by simpa using h)
      rw [List.flatMap_cons, show 32 * (j + 1) = (wordBytes w).length + 32 * j by
        rw [wordBytes_length]; omega, list_drop_offset_append, h]
      rfl

open Midfall.Generator in
/-- The encoder writes each public input as the bytes of its word. -/
theorem words_bytes (ws : List U256) :
    (bytesFromNats (ws.flatMap fun w => toU256BeBytes w.toNat)).data.toList =
      ws.flatMap wordBytes := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, bytesFromNats_append, append_toList, ih, List.flatMap_cons,
      bytesFromNats_toU256BeBytes, wordBytes_word]
    rfl

/-- **The calldata of an encoding, in pieces**: `PROOF_CPTR` bytes (the selector, two head words,
    the proof's length), the proof, 32 bytes (the number of public inputs), the public inputs. -/
theorem calldataOf_split {G : Type} (g1 : G1Codec G) (ms : List (Msg (Fr r) G))
    (ws : List U256) : ∃ A B : List UInt8, A.length = Midfall.Gen.proofCptr ∧ B.length = 32 ∧
      (calldataOf g1 ms ws).data.toList =
        A ++ ((encodeContractProof g1 ms).data.toList ++ (B ++ ws.flatMap wordBytes)) := by
  rw [calldataOf_eq]
  simp only [bytesFromNats_append, append_toList, words_bytes, bytesFromNats_bytesToNats]
  refine ⟨_, _, ?_, ?_, (List.append_assoc _ _ _).trans (List.append_assoc _ _ _)⟩
  · simp only [List.length_append, toList_length, bytesFromNats_size, toU256BeBytes_length]
    rfl
  · simp only [toList_length, bytesFromNats_size, toU256BeBytes_length]

/-- The width of `n` messages of one kind. -/
theorem eipWidthSum_replicate (k : WireSlot) (n : ℕ) :
    eipWidthSum (List.replicate n k) = n * slotEipWidth k := by
  induction n with
  | zero => simp [eipWidthSum]
  | succ n ih => rw [List.replicate_succ, eipWidthSum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- The messages of the plan's kinds have the plan's proof length. -/
theorem planKinds_size (p : Plan) : eipWidthSum (planKinds p) = p.layout.proofLen := by
  have h1 : slotEipWidth .g1 = 128 := rfl
  have h2 : slotEipWidth .fr = 32 := rfl
  have h3 : ∀ k, eipWidthSum [k] = slotEipWidth k := fun k => by
    have := eipWidthSum_replicate k 1; simpa using this
  simp only [planKinds, eipWidthSum_append, eipWidthSum_replicate, h1, h2, h3,
    Midfall.Gen.LayoutPlan.proofLen, Midfall.Gen.g1Bytes]
  ring

/-- **Where the proof and the public inputs are in an encoding.**

    In words: the calldata made from messages and public inputs has the messages' bytes from
    `PROOF_CPTR` on, and each public input at its place; and its length is the end of the last
    public input, so it is below `2^256` bytes exactly when no address of the section overflows.

    Hypotheses: `hs`, as many public inputs as the plan says; `hk`, messages of the plan's kinds.

    Used by `transcript_refines`. The part on the public inputs is also `instCd_of_calldataOf`
    (`Stages/Entry/Calldata.lean`). -/
theorem calldata_parts {G : Type} [Group G] {g1 : G1Codec G} {env : ExecEnv}
    (hc : G1CodecLaws g1) (p : Plan) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) G)) (hs : inst.size = p.ni) (hk : ms.map Msg.slot = planKinds p)
    (hcd : env.calldata = (calldataOf g1 ms (inst.toList.map frWord)).data.toList) :
    env.calldata.length = p.layout.instanceCptr + 32 * p.ni ∧
    (encodeContractProof g1 ms).size = p.layout.proofLen ∧
    (env.calldata.drop Midfall.Gen.proofCptr).take p.layout.proofLen =
      (encodeContractProof g1 ms).data.toList ∧
    ∀ j < p.ni, wordFrom env.calldata (p.layout.instanceCptr + 32 * j) = wd (inst.getD j 0) := by
  have hsz : (encodeContractProof g1 ms).size = p.layout.proofLen := by
    rw [encodeContractProof_size g1 hc, hk, planKinds_size]
  obtain ⟨A, B, hA, hB, he⟩ := calldataOf_split g1 ms (inst.toList.map frWord)
  have hE : (encodeContractProof g1 ms).data.toList.length = p.layout.proofLen := by
    rw [toList_length, hsz]
  have hi : p.layout.instanceCptr = Midfall.Gen.proofCptr + p.layout.proofLen + 32 := rfl
  have hn : (inst.toList.map frWord).length = p.ni := by simp [hs]
  rw [hcd, he]
  refine ⟨?_, hsz, ?_, fun j hj => wordFrom_of_take ?_⟩
  · simp only [List.length_append, words_length, hA, hB, hE, hn, hi]; omega
  · rw [← hA, List.drop_left, ← hE, List.take_left]
  · rw [show p.layout.instanceCptr + 32 * j =
        A.length + ((encodeContractProof g1 ms).data.toList.length + (B.length + 32 * j)) by
          rw [hA, hE, hB, hi]; omega,
      list_drop_offset_append, list_drop_offset_append, list_drop_offset_append,
      words_at _ j (by omega)]
    congr 1
    have hj' : j < inst.size := by omega
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hj']
    rfl

end Midfall.Proofs.Algebra.Stages
