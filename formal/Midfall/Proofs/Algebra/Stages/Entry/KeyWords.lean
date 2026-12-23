import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Planned
import Midfall.Proofs.Yul.Bytes

/-!
# Midfall.Proofs.Algebra.Stages.Entry.KeyWords: positions in the key's list of words

## Purpose
The payload of the key contract is one long list of words: twelve numbers, three points, the
quotient's constants and program, and the commitments. This file finds a word of that list by its
position, and relates the words of a byte string to the bytes. It says nothing about the values.
Layer: algebra (SPEC §10), part 1, group WE of docs/STAGES.md.

## Main definitions
* `Entry.KeyLens`: the lengths of the pieces of the list.

## Main statements
* `Entry.word_wordAt`: **word `i` of a byte string, as the generator computes it, is the word that
  the contract reads** at byte `32 i`.
* `Entry.points_at`: word `4 i + j` of the commitments is word `j` of commitment `i`.
* `Entry.KeyLens.number`, `.g1`, `.g2_at`, `.neg_at`, `.consts_at`, `.program_at`, `.fixed_at`,
  `.perm_at`: **what stands at each position of the list**.

## Proof strategy
The list is a chain of appended pieces. The word at position `n + j` of `A ++ (B ++ C)` is word `j`
of `B` if `A` has `n` words (`at_mid`); the lengths of the pieces before `B` give `n`.

## Assumptions
`KeyLens`, a hypothesis here; `Entry/Key.lean` proves it for a plan.

## Not covered
The values of the words: `Entry/Key.lean`.

## References
`Midfall/Gen/Plan/Key.lean` (`Plan.headerWords`, `Plan.keyWords`, `wordsOf`); Rust
`proofs/solidity-verifier/src/lowering/vk.rs:36-160`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Entry

open YulSemantics.EVM (U256 wordFrom byteFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Gen (Plan QuotientCode wordAt wordsOf)

/-! ### Words of a byte string -/

/-- **Word `i` of a byte string**, as the generator computes it, is the word that a read at byte
    `32 i` gives. Both take bytes after the end as 0. -/
theorem word_wordAt (bs : Bytes) (i : ℕ) :
    BitVec.ofNat 256 (wordAt bs i) = wordFrom bs.data.toList (32 * i) := by
  have h := Midfall.Proofs.Yul.Bytes.wordFrom_shr bs.data.toList (32 * i) 32 le_rfl
  rw [show 8 * (32 - 32) = 0 from rfl, BitVec.ushiftRight_zero] at h
  have e : wordAt bs i = (wordFrom bs.data.toList (32 * i)).toNat := by
    rw [h]
    unfold wordAt
    refine Midfall.Proofs.Yul.Word.foldl_congr _ _ _ (fun j _ a => ?_) _
    rw [Nat.mul_comm]
    congr 2
    simp [byteFrom, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The list of the words of a byte string, at a position. -/
theorem wordsOf_get {bs : Bytes} {j : ℕ} (hj : j < (bs.size + 31) / 32) :
    (wordsOf bs)[j]? = some (wordAt bs j) := by
  simp [wordsOf, hj]

/-- Points of 128 bytes have four words each. -/
theorem points_length : ∀ l : List Bytes, (∀ b ∈ l, b.size = 128) →
    (l.flatMap wordsOf).length = 4 * l.length
  | [], _ => rfl
  | b :: l, h => by
      rw [List.flatMap_cons, List.length_append, wordsOf_length, h b List.mem_cons_self,
        points_length l fun x hx => h x (List.mem_cons_of_mem _ hx), List.length_cons]
      omega

/-- **A word of a list of points**: word `4 i + j` of the list is word `j` of point `i`. -/
theorem points_at : ∀ (l : List Bytes), (∀ b ∈ l, b.size = 128) → ∀ (i j : ℕ) (b : Bytes), j < 4 →
    l[i]? = some b → (l.flatMap wordsOf)[4 * i + j]? = some (wordAt b j)
  | [], _, _, _, _, _, h => by simp at h
  | a :: l, hs, 0, j, b, hj, h => by
      have ha := hs a List.mem_cons_self
      cases (Option.some.inj h : a = b)
      rw [List.flatMap_cons, List.getElem?_append_left (by rw [wordsOf_length, ha]; omega),
        Nat.mul_zero, Nat.zero_add, wordsOf_get (by rw [ha]; omega)]
  | a :: l, hs, i + 1, j, b, hj, h => by
      have ha := hs a List.mem_cons_self
      have hl : (wordsOf a).length = 4 := by rw [wordsOf_length, ha]
      rw [List.flatMap_cons, List.getElem?_append_right (by omega), hl,
        show 4 * (i + 1) + j - 4 = 4 * i + j by omega]
      exact points_at l (fun x hx => hs x (List.mem_cons_of_mem _ hx)) i j b hj h

/-! ### Positions -/

/-- **An element of the middle piece** of an appended list, by its position. -/
theorem at_mid {α : Type} {l A B C : List α} {n j : ℕ} {w : α} (h : l = A ++ (B ++ C))
    (hn : A.length = n) (hj : B[j]? = some w) : l[n + j]? = some w := by
  subst h hn
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]

/-- **The lengths of the pieces of the key's list**: the points of the header fill its last 20
    words, the quotient's part and the commitments have the sizes of the plan. -/
structure KeyLens (p : Plan) (c : QuotientCode) : Prop where
  /-- The generator of `G₂` has 8 words. -/
  g2 : p.input.srs.g2.size = 256
  /-- Minus the secret's point too. -/
  neg : (wordsOf (g2NegEip p.input.srs.sG2)).length = 8
  /-- The number of constants is the plan's. -/
  consts : c.consts.length = p.quotient.consts
  /-- The length of the program is the plan's. -/
  program : c.program.size = p.quotient.len
  /-- There is a commitment for each fixed column. -/
  fixed : p.input.vk.fixedCommitments.size = p.protocol.fixedColumns
  /-- Each has 128 bytes. -/
  fixedSize : ∀ b ∈ p.input.vk.fixedCommitments.toList, b.size = 128
  /-- There is a commitment for each column of the permutation. -/
  perm : p.input.vk.permutation.commitments.size = p.protocol.permColumns
  /-- Each has 128 bytes. -/
  permSize : ∀ b ∈ p.input.vk.permutation.commitments.toList, b.size = 128

/-- The first twelve words: the numbers of the header (`Plan.headerWords`). -/
def numbers (p : Plan) (certHash : ℕ) : List ℕ :=
  let vk := p.input.vk
  let acc := fun (f : AccumulatorEncoding → Nat) => (p.input.config.accumulator.map f).getD 0
  [ vk.transcriptRepr.val, p.ni, vk.domain.k,
    (((2 ^ vk.domain.k : Nat) : Fr r)⁻¹).val, vk.domain.omega.val, vk.domain.omegaInv.val,
    (powVartime vk.domain.omegaInv p.protocol.rotationLast).val,
    acc fun _ => 1, acc (·.offset), acc (·.numLimbs), acc (·.numLimbBits), certHash ]

/-- **The key's list, piece by piece.** -/
theorem keyWords_eq (p : Plan) (c : QuotientCode) : p.keyWords c =
    numbers p c.certHash ++ (g1GeneratorWords ++ (wordsOf p.input.srs.g2 ++
      (wordsOf (g2NegEip p.input.srs.sG2) ++ (c.consts ++ (wordsOf c.program ++
        (p.input.vk.fixedCommitments.toList.flatMap wordsOf ++
          p.input.vk.permutation.commitments.toList.flatMap wordsOf)))))) := by
  unfold Plan.keyWords
  rw [show p.headerWords c.certHash = numbers p c.certHash ++ g1GeneratorWords ++
    wordsOf p.input.srs.g2 ++ wordsOf (g2NegEip p.input.srs.sG2) from rfl]
  simp only [List.append_assoc]

namespace KeyLens
variable {p : Plan} {c : QuotientCode} (h : KeyLens p c)
include h

omit h in
/-- The twelve numbers are words 0 to 11. -/
theorem number {j w : ℕ} (hj : (numbers p c.certHash)[j]? = some w) :
    (p.keyWords c)[j]? = some w := by
  rw [keyWords_eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]

omit h in
/-- The generator of `G₁` is words 12 to 15. -/
theorem g1 {j w : ℕ} (hj : g1GeneratorWords[j]? = some w) : (p.keyWords c)[12 + j]? = some w :=
  at_mid (keyWords_eq p c) rfl hj

/-- The generator of `G₂` is words 16 to 23. -/
theorem g2_at {j : ℕ} (hj : j < 8) :
    (p.keyWords c)[16 + j]? = some (wordAt p.input.srs.g2 j) := by
  refine at_mid (A := numbers p c.certHash ++ g1GeneratorWords)
    (by rw [keyWords_eq, List.append_assoc]) rfl (wordsOf_get ?_)
  rw [h.g2]; omega

/-- Minus the secret's point is words 24 to 31. -/
theorem neg_at {j : ℕ} (hj : j < 8) :
    (p.keyWords c)[24 + j]? = some (wordAt (g2NegEip p.input.srs.sG2) j) := by
  have hg : (wordsOf p.input.srs.g2).length = 8 := by rw [wordsOf_length, h.g2]
  refine at_mid (A := numbers p c.certHash ++ (g1GeneratorWords ++ wordsOf p.input.srs.g2))
    (by simp only [keyWords_eq, List.append_assoc]; rfl) ?_ (wordsOf_get ?_)
  · rw [List.length_append, List.length_append, hg]; rfl
  · rw [← wordsOf_length, h.neg]; exact hj

/-- The constants of the quotient follow the 32 words of the header. -/
theorem consts_at {j w : ℕ} (hj : c.consts[j]? = some w) :
    (p.keyWords c)[32 + j]? = some w := by
  have hg : (wordsOf p.input.srs.g2).length = 8 := by rw [wordsOf_length, h.g2]
  refine at_mid (A := numbers p c.certHash ++ (g1GeneratorWords ++ (wordsOf p.input.srs.g2 ++
    wordsOf (g2NegEip p.input.srs.sG2)))) (by simp only [keyWords_eq, List.append_assoc]; rfl) ?_ hj
  simp only [List.length_append, hg, h.neg]
  rfl

/-- The words before the program. -/
theorem before_program : (numbers p c.certHash ++ (g1GeneratorWords ++ (wordsOf p.input.srs.g2 ++
    (wordsOf (g2NegEip p.input.srs.sG2) ++ c.consts)))).length = 32 + p.quotient.consts := by
  have hg : (wordsOf p.input.srs.g2).length = 8 := by rw [wordsOf_length, h.g2]
  have hn : (numbers p c.certHash).length = 12 := rfl
  have h1 : g1GeneratorWords.length = 4 := rfl
  simp only [List.length_append, hg, h.neg, hn, h1, h.consts]
  omega

/-- The program follows the constants. -/
theorem program_at {j : ℕ} (hj : j < p.quotient.programWords) :
    (p.keyWords c)[32 + p.quotient.consts + j]? = some (wordAt c.program j) := by
  refine at_mid (A := numbers p c.certHash ++ (g1GeneratorWords ++ (wordsOf p.input.srs.g2 ++
    (wordsOf (g2NegEip p.input.srs.sG2) ++ c.consts))))
    (by simp only [keyWords_eq, List.append_assoc]; rfl) h.before_program (wordsOf_get ?_)
  rw [h.program]; exact hj

/-- The commitments of the fixed columns follow the program. -/
theorem fixed_at {i j : ℕ} {b : Bytes} (hj : j < 4)
    (hi : p.input.vk.fixedCommitments.toList[i]? = some b) :
    (p.keyWords c)[32 + p.quotient.consts + p.quotient.programWords + (4 * i + j)]? =
      some (wordAt b j) := by
  refine at_mid (A := (numbers p c.certHash ++ (g1GeneratorWords ++ (wordsOf p.input.srs.g2 ++
    (wordsOf (g2NegEip p.input.srs.sG2) ++ c.consts)))) ++ wordsOf c.program)
    (by simp only [keyWords_eq, List.append_assoc]; rfl) ?_ (points_at _ h.fixedSize i j b hj hi)
  rw [List.length_append, h.before_program, wordsOf_length, h.program]
  rfl

/-- The commitments of the permutation's columns are the last piece. -/
theorem perm_at {i j : ℕ} {b : Bytes} (hj : j < 4)
    (hi : p.input.vk.permutation.commitments.toList[i]? = some b) :
    (p.keyWords c)[32 + p.quotient.consts + p.quotient.programWords +
      4 * p.protocol.fixedColumns + (4 * i + j)]? = some (wordAt b j) := by
  refine at_mid (C := []) (A := ((numbers p c.certHash ++ (g1GeneratorWords ++
    (wordsOf p.input.srs.g2 ++ (wordsOf (g2NegEip p.input.srs.sG2) ++ c.consts)))) ++
      wordsOf c.program) ++ p.input.vk.fixedCommitments.toList.flatMap wordsOf)
    (by simp only [keyWords_eq, List.append_assoc, List.append_nil]) ?_
    (points_at _ h.permSize i j b hj hi)
  rw [List.length_append, List.length_append, h.before_program, wordsOf_length, h.program,
    points_length _ h.fixedSize, Array.length_toList, h.fixed]
  rfl

end KeyLens

end Midfall.Proofs.Algebra.Stages.Entry
