import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Proofs.Algebra.Stages.Opening.CallsWords
import Midfall.Proofs.Algebra.Stages.Transcript.Names

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Decode: a calldata with the right facts is an encoding

## Purpose
The other files of this folder end in facts about the words of an accepted calldata: its head, its
public inputs and scalars below `r`, its points. This file builds from them the typed public
inputs and messages whose encoding the calldata is. Layer: algebra (SPEC §10), part 1, group W0 of
docs/STAGES.md.

## Main definitions
* `width K`: the number of bytes of messages of the kinds `K`.

## Main statements
* `messages_of_words`: **a stretch of bytes whose words are canonical and whose points are points is
  the encoding of messages.**
* `inputs_of_words`: words below `r` are the words of field elements.
* `selector_bytes`: a calldata that selects the function starts with the selector's four bytes.
* `point_index`: each message of kind `.g1` is a point of `ProtocolPlan.points`.
* `calldata_of_facts`: **a calldata with these facts is an encoding.**

## Proof strategy
Induction on the kinds: a message takes its bytes from the front of the stretch. A word below `r`
is the word of its class in the field; a point's four words are given with the point. The calldata
is then cut at the positions where the contract reads (`ShapeOk`), and the pieces are those of
`calldataOf_words`. No byte is left over, by the length.

## Assumptions
`G1CodecLaws`, for the width of a point's encoding.

## Not covered
That the messages are the only ones: `calldata_canonical` (`Reference/Calldata/Codec.lean`).

## References
`Entry/Calldata.lean` (`calldataOf_words`); `Midfall/Reference/Calldata/Codec.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom byteFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Lowering
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Gen (Plan QuotientSizes ProofPoint)

/-! ### The messages -/

/-- The number of bytes of messages of the kinds `K`. -/
def width (K : List WireSlot) : ℕ := (K.map widthOf).sum

/-- A word below `r` is the word of its class in the field. -/
theorem wd_cast {w : U256} (h : w.toNat < r) : wd ((w.toNat : ℕ) : Fr r) = w :=
  (eq_wd (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h])).symm

section Decode
variable {G : Type} [Group G] {g1 : G1Codec G}

/-- **A stretch of bytes is the encoding of messages of the kinds `K`** when it is long enough, the
    word at the place of each scalar is below `r`, and the four words at the place of each point
    are those of a group element. Used by `calldata_of_facts`, for the proof. -/
theorem messages_of_words (hc : G1CodecLaws g1) (l : List UInt8) : ∀ (K : List WireSlot) (o : ℕ),
    o + width K ≤ l.length →
    (∀ i, K[i]? = some .fr → (wordFrom l (o + width (K.take i))).toNat < r) →
    (∀ i, K[i]? = some .g1 → ∃ Q : G, ∀ j < 4,
      wordFrom l (o + width (K.take i) + 32 * j) = ptWord g1 Q j) →
    ∃ ms : List (Msg (Fr r) G), ms.map Msg.slot = K ∧
      (encodeContractProof g1 ms).data.toList = (l.drop o).take (width K)
  | [], o, _, _, _ => ⟨[], rfl, by simp [width]; rfl⟩
  | k :: K, o, hl, hf, hq => by
      have hw : width (k :: K) = widthOf k + width K := by simp [width]
      have ht : ∀ i, width ((k :: K).take (i + 1)) = widthOf k + width (K.take i) := fun i => by
        simp [width]
      obtain ⟨ms, hk, he⟩ := messages_of_words hc l K (o + widthOf k) (by omega)
        (fun i hi => by
          have := hf (i + 1) (by simpa using hi)
          rwa [ht, ← Nat.add_assoc] at this)
        (fun i hi => by
          have := hq (i + 1) (by simpa using hi)
          simpa only [ht, ← Nat.add_assoc] using this)
      -- the first message, and its bytes
      obtain ⟨m, hm, hb⟩ : ∃ m : Msg (Fr r) G, Msg.slot m = k ∧
          (msgContractBytes g1 m).data.toList = (l.drop o).take (widthOf k) := by
        cases k with
        | g1 =>
            obtain ⟨Q, hQ⟩ := hq 0 rfl
            refine ⟨.g1 Q, rfl, ?_⟩
            have h128 : widthOf .g1 = 128 := rfl
            rw [h128, show 128 = 32 * 4 from rfl, ← wordsBytes_wordFrom l o 4 (by omega)]
            exact (wordsBytes_pt hc Q _ fun j hj => by simpa [width] using hQ j hj).symm
        | fr =>
            have h0 := hf 0 rfl
            simp only [List.take_zero, width, List.map_nil, List.sum_nil, Nat.add_zero] at h0
            refine ⟨.fr ((wordFrom l o).toNat : ℕ), rfl, ?_⟩
            have h32 : widthOf .fr = 32 := rfl
            rw [h32, ← wordBytes_wordFrom l o (by omega)]
            conv_rhs => rw [← wd_cast h0, wordBytes_wd]
            rfl
      refine ⟨m :: ms, by simp [hm, hk], ?_⟩
      rw [encodeContractProof_cons, append_toList, hb, he, hw, List.take_add, List.drop_drop]

end Decode

/-- **Words below `r` are the words of field elements**: the public inputs, read off the calldata,
    and their bytes. -/
theorem inputs_of_words (l : List UInt8) (o n : ℕ) (hl : o + 32 * n ≤ l.length)
    (h : ∀ j < n, (wordFrom l (o + 32 * j)).toNat < r) :
    ∃ inst : Array (Fr r), inst.size = n ∧
      (inst.toList.map frWord).flatMap wordBytes = (l.drop o).take (32 * n) := by
  refine ⟨((List.range n).map fun j =>
    (((wordFrom l (o + 32 * j)).toNat : ℕ) : Fr r)).toArray, by simp, ?_⟩
  rw [← wordsBytes_wordFrom l o n hl, wordsBytes, List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun j hj => ?_
  exact congrArg wordBytes (wd_cast (h j (List.mem_range.1 hj)))

/-! ### The head -/

/-- **A calldata that selects the function starts with the selector's four bytes.** -/
theorem selector_bytes {cd : Bytes} (h : Shell.Selects cd) :
    cd.data.toList.take 4 = Midfall.Generator.fnSigVerifyProof.data.toList := by
  obtain ⟨hl, hs⟩ := h
  have hw := Midfall.Proofs.Yul.Bytes.wordFrom_shr cd.data.toList 0 4 (by omega)
  rw [show 8 * (32 - 4) = 224 from rfl, hs] at hw
  generalize cd.data.toList = l at hl hw ⊢
  obtain ⟨a, b, c, d, l, rfl⟩ : ∃ a b c d l', l = a :: b :: c :: d :: l' := by
    match l, hl with
    | a :: b :: c :: d :: l, _ => exact ⟨a, b, c, d, l, rfl⟩
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, byteFrom, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    selectorVerifyProof, BitVec.toNat_ofNat, Nat.zero_mul] at hw
  rw [Nat.mod_eq_of_lt (by decide)] at hw
  rw [show Midfall.Generator.fnSigVerifyProof.data.toList = [0x1e, 0x8e, 0x1e, 0x13] from rfl]
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1
  · change a.toNat = 30; omega
  · change b.toNat = 142; omega
  · change c.toNat = 30; omega
  · change d.toNat = 19; omega

/-- A word cut off the front. -/
theorem word_cut (l : List UInt8) (o : ℕ) (h : o + 32 ≤ l.length) :
    l.drop o = wordBytes (wordFrom l o) ++ l.drop (o + 32) := by
  rw [wordBytes_wordFrom l o h, ← List.drop_drop, List.take_append_drop]

/-! ### The points among the messages -/

variable {I : GenInput} {z : QuotientSizes} {p : Plan}

/-- The points of the plan are the commitments and limbs, `f_com` and `pi`. -/
theorem points_length (p : Plan) : p.protocol.points.length = p.layout.commitmentG1s + 2 := by
  have h : p.layout.commitmentG1s = (p.protocol.advicePhases.map List.length).sum +
    p.protocol.helpers.length + p.protocol.permSets + p.protocol.helpers.sum +
    p.protocol.helpers.length + p.protocol.trash + p.protocol.limbs := rfl
  rw [h, points_eq]
  simp only [List.length_append, List.length_map, List.length_range, lookupNames_length,
    List.length_flatten, List.length_cons, List.length_nil]
  omega

/-- **Each message of kind `.g1` is a point of the plan**, by its number. -/
theorem point_index (p : Plan) {i : ℕ} (h : (planKinds p)[i]? = some .g1) :
    ∃ k q, p.protocol.points[k]? = some q ∧ ptMsg p k = i := by
  have key : ∀ k, k < p.layout.commitmentG1s + 2 → ptMsg p k = i →
      ∃ k q, p.protocol.points[k]? = some q ∧ ptMsg p k = i := fun k hk he =>
    ⟨k, _, List.getElem?_eq_getElem (by rw [points_length]; exact hk), he⟩
  unfold planKinds at h
  unfold ptMsg at key
  by_cases h1 : i < p.layout.commitmentG1s
  · exact key i (by omega) (by rw [ite_eq_left h1])
  by_cases h2 : i = p.layout.commitmentG1s + p.layout.numEvals
  · exact key p.layout.commitmentG1s (by omega) (by simp [h2])
  by_cases h3 : i = p.layout.commitmentG1s + p.layout.numEvals + 1 + p.layout.numPointSets
  · refine key (p.layout.commitmentG1s + 1) (by omega) ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h3]
  -- every other message is a scalar
  exfalso
  simp only [List.getElem?_append, List.getElem?_replicate, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil] at h
  repeat' split at h
  all_goals first
    | omega
    | cases h
    | (have := List.getElem?_eq_some_iff.1 h
       obtain ⟨hl, -⟩ := this
       simp only [List.length_cons, List.length_nil] at hl
       omega)

/-- The kinds of the plan take as many bytes as the plan's proof. -/
theorem planKinds_width (p : Plan) : width (planKinds p) = p.layout.proofLen := by
  have h : ∀ K : List WireSlot, eipWidthSum K = width K := by
    intro K
    induction K with
    | nil => rfl
    | cons k K ih =>
        rw [eipWidthSum_cons, ih, width, width, List.map_cons, List.sum_cons]; cases k <;> rfl
  rw [← h, planKinds_size]

/-! ### The theorem -/

section Task
variable {G : Type} [Group G] {g1 : G1Codec G} {env : ExecEnv}

/-- **A calldata with these facts is an encoding.**

    In words: let `cd` select the function and have the plan's shape. Let its public inputs and
    scalars be below `r`, and the 128 bytes of each point be the form of a group element. Then `cd`
    is `calldataOf` of `ni` public inputs and of messages of the plan's kinds: the words and points
    read back. Used by `garbage`. -/
theorem calldata_of_facts (hc : G1CodecLaws g1) (cd : Bytes)
    (hsel : Shell.Selects cd) (hsh : ShapeOk cd.data.toList p)
    (henv : env.calldata = cd.data.toList)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256)
    (hi : ∀ j < p.ni, (wordFrom env.calldata (p.layout.instanceCptr + 32 * j)).toNat < r)
    (hf : ∀ i, (planKinds p)[i]? = some .fr →
      (wordFrom env.calldata (slotOffset (planKinds p) i)).toNat < r)
    (hq : ∀ i q, p.protocol.points[i]? = some q → CdPt g1 env (ptCptr p i)) :
    ∃ (inst : Array (Fr r)) (ms : List (Msg (Fr r) G)), inst.size = p.ni ∧
      ms.map Msg.slot = planKinds p ∧ cd = calldataOf g1 ms (inst.toList.map frWord) := by
  rw [henv] at hi hf
  have hI : p.layout.instanceCptr = 100 + p.layout.proofLen + 32 := rfl
  have hN : p.layout.numInstanceCptr = 100 + p.layout.proofLen := rfl
  have hlen := hsh.size
  -- the messages and the public inputs
  obtain ⟨ms, hk, hE⟩ := messages_of_words hc cd.data.toList (planKinds p) 100
    (by rw [planKinds_width]; omega) hf fun i h => by
      obtain ⟨k, q, hk, rfl⟩ := point_index p h
      obtain ⟨Q, hQ⟩ := hq k q hk
      rw [henv] at hQ
      exact ⟨Q, hQ⟩
  obtain ⟨inst, hn, hw⟩ := inputs_of_words cd.data.toList p.layout.instanceCptr p.ni
    (by omega) hi
  refine ⟨inst, ms, hn, hk, ?_⟩
  -- the calldata, cut at the positions where the contract reads
  have hs := proof_size hc hk
  have hl : (inst.toList.map frWord).length = p.ni := by simp [hn]
  have h := calldataOf_words g1 ms (inst.toList.map frWord) (by omega) (by omega)
  apply ByteArray.ext
  apply Array.toList_inj.1
  rw [h, hw, hE, hs, hl, planKinds_width, ← selector_bytes hsel, ← hsh.ni, ← hsh.proofLen,
    show 0x60 + p.layout.proofLen = p.layout.numInstanceCptr - 4 by omega, ← hsh.instHead,
    ← hsh.proofHead, List.take_of_length_le (l := cd.data.toList.drop p.layout.instanceCptr)
      (by rw [List.length_drop]; omega)]
  conv_lhs => rw [← List.take_append_drop 4 cd.data.toList]
  rw [word_cut _ 4 (by omega), word_cut _ (4 + 32) (by omega), word_cut _ (4 + 32 + 32) (by omega),
    show 4 + 32 + 32 + 32 = 100 from rfl]
  conv_lhs => rw [← List.take_append_drop p.layout.proofLen (cd.data.toList.drop 100)]
  rw [List.drop_drop, ← hN, word_cut _ p.layout.numInstanceCptr (by omega),
    show p.layout.numInstanceCptr + 32 = p.layout.instanceCptr by omega]

end Task

end Midfall.Proofs.Algebra.Stages
