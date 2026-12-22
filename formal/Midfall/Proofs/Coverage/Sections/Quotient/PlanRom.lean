import Midfall.Gen.Plan.Build
import Midfall.Proofs.Payload
import Midfall.Proofs.Quotient.Program
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Key

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.PlanRom: the key contract's payload is the interpreter's

## Purpose
The code around the interpreter reads constants and the program from the key's payload, at addresses
that the interpreter's configuration gives. The layout of the main block has the payload as the
bytes of the key contract. This file proves that the two are the same bytes. Layer: coverage (SPEC
§3).

## Main definitions
* `natBytes w`: the 32 bytes of a number, big-endian.

## Main statements
* `wordsOf_bytes`: **the words of a string of bytes are its bytes, filled up with zeros.**
* `rom_plan`: **the key contract's payload is `QCfg.romBytes`.**

## Proof strategy
Both sides are the same five parts in the same order: header, constants, program, commitments of the
fixed columns, commitments of the permutation columns. The planner writes the program and the
commitments as words made of bytes, the interpreter's side has the bytes. A word made by reading 32
bytes has these bytes (`readBytes_words`), so a string gives itself and the zeros that fill its last
word. A commitment has 128 bytes, so it gets no zeros.

## Assumptions
None beyond the hypotheses of `rom_plan`.

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Key.lean` (`wordsOf`, `keyWords`), `Midfall/Gen/KeyContract.lean` (`runtime`),
`Midfall/Ir/Qvm/Instr.lean` (`QCfg.romBytes`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics.EVM (loadWord readBytes byteFrom wordFrom)
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Proofs.Quotient Midfall.Assumptions

/-- The 32 bytes of a number, big-endian. -/
def natBytes (w : Nat) : List UInt8 := Bytes.wordBytes (BitVec.ofNat 256 w)

/-- The number that `wordAt` reads from a string is the word that memory with that string has. -/
theorem wordAt_load (b : Bytes) (i : Nat) :
    BitVec.ofNat 256 (wordAt b i) = loadWord (byteFrom b.data.toList) (0 + 32 * i) := by
  have h : ∀ q, byteFrom b.data.toList q = b.data.getD q 0 := fun q => by
    rw [byteFrom, List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  have h1 := Yul.Bytes.wordFrom_shr b.data.toList (0 + 32 * i) 32 le_rfl
  rw [Nat.sub_self, Nat.mul_zero, BitVec.ushiftRight_zero] at h1
  apply BitVec.eq_of_toNat_eq
  change _ = (wordFrom b.data.toList (0 + 32 * i)).toNat
  have h2 : wordAt b i = (wordFrom b.data.toList (0 + 32 * i)).toNat := by
    rw [h1, wordAt]
    exact Yul.Word.foldl_congr _ _ _ (fun j _ a => by rw [h, Nat.zero_add, Nat.mul_comm]) _
  rw [h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The words of a string of bytes are its bytes**, and zeros that fill the last word. -/
theorem wordsOf_bytes (b : Bytes) : (wordsOf b).flatMap natBytes =
    b.data.toList ++ List.replicate (32 * ((b.size + 31) / 32) - b.size) 0 := by
  have h1 : (wordsOf b).flatMap natBytes =
      Bytes.wordsBytes (fun i => BitVec.ofNat 256 (wordAt b i)) ((b.size + 31) / 32) := by
    rw [wordsOf, List.flatMap_map]; rfl
  rw [h1, ← Yul.Bytes.readBytes_words (byteFrom b.data.toList) 0 _ _
    fun j _ => (wordAt_load b j).symm]
  have hs : b.data.toList.length = b.size := Array.length_toList
  refine List.ext_getElem ?_ fun i h2 h3 => ?_
  · simp only [readBytes, List.length_map, List.length_range, List.length_append, hs,
      List.length_replicate]
    omega
  · simp only [readBytes, List.getElem_map, List.getElem_range, Nat.zero_add, byteFrom,
      List.getD_eq_getElem?_getD, List.getElem_append, hs, List.getElem_replicate]
    split
    · next h => rw [List.getElem?_eq_getElem (by omega)]; rfl
    · next h => rw [List.getElem?_eq_none (by omega)]; rfl

/-- The words of strings of 128 bytes are the bytes of the strings: nothing is filled up. -/
theorem wordsOf_points : ∀ l : List Bytes, (∀ c ∈ l, c.size = 128) →
    (l.flatMap wordsOf).flatMap natBytes = l.flatMap fun c => c.data.toList
  | [], _ => rfl
  | c :: l, h => by
      have h1 := h c List.mem_cons_self
      rw [List.flatMap_cons, List.flatMap_append, wordsOf_bytes, h1,
        wordsOf_points l fun d hd => h d (List.mem_cons_of_mem _ hd), List.flatMap_cons]
      simp

/-! ### The key contract -/

/-- **The key contract's payload is what the interpreter reads.** Hypotheses: `h`: the plan's facts.
    `hq`: the interpreter has every instruction of the program `P`. `hK`: `K` is the key contract
    with the constants and the bytes of `P`. -/
theorem rom_plan {I : GenInput} {s : QuotientSizes} {p : Plan} (h : Checked I s p)
    {P : Program r} {prog : List QInstr} (hq : toQL P.code = some prog) {certHash : Nat}
    {K : KeyPlan}
    (hK : p.keyPlan { consts := P.consts.map (·.toNat), program := ⟨P.bytes.toArray⟩,
                      certHash := certHash } = .ok K) :
    K.runtime.drop 1 = (interpCfg P p.quotientMap (p.keyRest certHash)).romBytes prog := by
  -- Strategy: split both sides into the five parts and compare part by part.
  have hb : encodeProg prog = P.bytes := toQL_encode hq
  have h1 : (P.consts.map (·.toNat)).flatMap natBytes = P.consts.flatMap Bytes.wordBytes := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun w _ => ?_
    rw [natBytes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h2 : (wordsOf ⟨P.bytes.toArray⟩).flatMap natBytes = P.bytes ++
      List.replicate (32 * ((P.bytes.length + 31) / 32) - P.bytes.length) 0 := by
    rw [wordsOf_bytes]
    have : (⟨P.bytes.toArray⟩ : Bytes).size = P.bytes.length := List.size_toArray
    rw [this]
  have h3 := wordsOf_points I.vk.fixedCommitments.toList fun c hc => h.key.fixedSize c
    (by simpa using hc)
  have h4 := wordsOf_points I.vk.permutation.commitments.toList
    fun c hc => h.key.permSize c (by simpa using hc)
  rw [runtime_payload, (keyPlan_words hK).1, QCfg.romBytes, hb]
  change (p.keyWords _).flatMap natBytes = _
  simp only [Plan.keyWords, List.flatMap_append, h.input, h1, h2, h3, h4]
  simp only [interpCfg, Plan.keyRest, h.input, List.flatMap_append, List.flatMap_map,
    Array.toList_flatMap, Array.toList_append, List.append_assoc]
  rfl

end Midfall.Proofs.Coverage.Qvm
