import Midfall.Gen.Plan.Key
import Midfall.Proofs.Yul.Bytes

/-!
# Midfall.Proofs.Payload: the words of the key contract

## Purpose
The verifier copies the code of its key contract, from the second byte on, into its memory. This
file says what these bytes are: the words that the planner put together, 32 bytes each, as many as
the memory map has room for. `Coverage/` needs it for the check of the key section and for the
interpreter's program, `Algebra/` for the meaning of the words. Layer: all.

## Main definitions
None.

## Main statements
* `keyPlan_words`: a key contract that the planner made has the plan's words, all below `2^256`, and
  the constants and the program have the sizes that the memory map was made for.
* `runtime_payload`, `runtime_drop`: the contract's code after its first byte is its words, 32 bytes
  each: as a list, and by the number of the word. `runtime_wordAt`: word `i` read back.
* `payload_length`: **the payload fills the region of the key.**
* `payload_wordFrom`: **word `i` of the payload is word `i` of the plan's list.**

## Proof strategy
`Plan.keyPlan` is a chain of checks; one that succeeds has passed them. The generator writes byte
`i` of a word by a division, `Bytes.wordBytes` by a shift: both are the same digit of the word
(`runtime_bytes`). A word is read back from its 32 bytes (`wordFrom_wordBytes`).

## Assumptions
None.

## Not covered
Which value each word is: `Algebra/Stages/Entry/Key.lean`. That the words of the program are the
interpreter's: `Coverage/Sections/Quotient/PlanRom.lean`.

## References
`Midfall/Gen/KeyContract.lean` (`KeyPlan.of`, `KeyPlan.runtime`), `Midfall/Gen/Plan/Key.lean`; Rust
`proofs/solidity-verifier/src/lowering/vk.rs:249-253`.
-/

set_option autoImplicit false

namespace Midfall.Proofs

open YulSemantics.EVM (wordFrom byteFrom)
open Midfall.Ir Midfall.Gen

/-- **What the record of the key contract is**, when the planner makes it: its words are the plan's
    words, as many as the memory map has room for, each below `2^256`; and the quotient's constants
    and program have the sizes of the plan. `name` is the contract's name; nothing depends on
    it. -/
theorem keyPlan_words {p : Plan} {c : QuotientCode} {name : String} {K : KeyPlan}
    (h : p.keyPlan c name = .ok K) :
    K.words = (p.keyWords c).toArray ∧ (p.keyWords c).length = p.layout.payloadWords ∧
      (∀ w ∈ p.keyWords c, w < 2 ^ 256) ∧ c.consts.length = p.quotient.consts ∧
      c.program.size = p.quotient.len := by
  simp only [Plan.keyPlan] at h
  split at h
  · cases h
  · rename_i hq
    simp only [KeyPlan.of] at h
    split at h
    · cases h
    · rename_i hs
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hw
          cases h
          have hs := (not_not.mp hs).symm
          rw [List.size_toArray] at hs
          refine ⟨rfl, hs, fun w hm => ?_, by omega, by omega⟩
          simp only [List.any_toArray, List.any_eq_true, decide_eq_true_eq, not_exists, not_and,
            not_le] at hw
          exact hw w hm

/-- The bytes that the key contract's code has for a word are the word's bytes, big-endian. -/
theorem runtime_bytes (w : Nat) :
    ((List.range 32).map fun i => UInt8.ofNat (w / 256 ^ (31 - i))) =
      Bytes.wordBytes (BitVec.ofNat 256 w) := by
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  apply UInt8.toNat.inj
  rw [Yul.Bytes.byteAt_eq, BitVec.toNat_ofNat]
  have e : (2 : Nat) ^ 256 = 256 ^ (31 - i) * 256 ^ (i + 1) := by
    rw [← pow_add, show 31 - i + (i + 1) = 32 by omega]; norm_num
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (by omega))]
  simp [Nat.toUInt8]

/-- **The key contract's code after its first byte is its words**, 32 bytes each. -/
theorem runtime_payload (K : KeyPlan) : K.runtime.drop 1 =
    K.words.toList.flatMap fun w => Bytes.wordBytes (BitVec.ofNat 256 w) := by
  simp only [KeyPlan.runtime, List.drop_succ_cons, List.drop_zero, runtime_bytes]

/-- The same with the words by their numbers. -/
theorem runtime_drop (K : KeyPlan) : K.runtime.drop 1 =
    Bytes.wordsBytes (fun i => BitVec.ofNat 256 (K.words.getD i 0)) K.words.size := by
  have e : ∀ ws : List Nat, (ws.flatMap fun w => Bytes.wordBytes (BitVec.ofNat 256 w)) =
      (List.range ws.length).flatMap fun j => Bytes.wordBytes (BitVec.ofNat 256 (ws.getD j 0)) := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
        rw [List.flatMap_cons, ih, List.length_cons, List.range_succ_eq_map (n := ws.length),
          List.flatMap_cons, List.flatMap_map]
        rfl
  rw [runtime_payload, Bytes.wordsBytes, e, Array.length_toList]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **Word `i` of the key contract's payload is word `i` of the record.** -/
theorem runtime_wordAt (K : KeyPlan) {i : Nat} (hi : i < K.words.size) :
    wordFrom (K.runtime.drop 1) (32 * i) = BitVec.ofNat 256 (K.words.getD i 0) := by
  rw [runtime_drop, ← Yul.Bytes.wordFrom_wordBytes (BitVec.ofNat 256 (K.words.getD i 0))]
  unfold wordFrom
  refine Yul.Word.foldl_congr _ _ _ (fun k hk acc => ?_) _
  have hk' := List.mem_range.mp hk
  unfold byteFrom
  rw [Yul.Bytes.wordsBytes_getD _ _ _ (by omega), show (32 * i + k) / 32 = i by omega,
    show (32 * i + k) % 32 = k by omega]
  simp [Bytes.wordBytes, List.getD_eq_getElem?_getD, hk']

/-- **The payload fills the region of the key**: the key contract's code after its first byte has 32
    bytes for each word that the memory map reserves. So the length that the verifier pins is right,
    and the load writes every word of the region. -/
theorem payload_length {p : Plan} {c : QuotientCode} {name : String} {K : KeyPlan}
    (hK : p.keyPlan c name = .ok K) : K.runtime.tail.length = 32 * p.layout.payloadWords := by
  obtain ⟨h1, h2, -⟩ := keyPlan_words hK
  rw [← List.drop_one, runtime_drop, Yul.Bytes.wordsBytes_length, h1, List.size_toArray, h2]

/-- **Word `i` of the payload is word `i` of the plan's list.** This is how each value of the typed
    key is found in memory after the load. -/
theorem payload_wordFrom {p : Plan} {c : QuotientCode} {name : String} {K : KeyPlan}
    (hK : p.keyPlan c name = .ok K) {i w : Nat} (hi : (p.keyWords c)[i]? = some w) :
    wordFrom K.runtime.tail (32 * i) = BitVec.ofNat 256 w := by
  obtain ⟨h1, -⟩ := keyPlan_words hK
  have hl : i < (p.keyWords c).length := (List.getElem?_eq_some_iff.mp hi).1
  have h := runtime_wordAt K (i := i) (by rw [h1, List.size_toArray]; exact hl)
  rw [List.drop_one, h1] at h
  simpa [Array.getD_eq_getD_getElem?, hi] using h

end Midfall.Proofs
