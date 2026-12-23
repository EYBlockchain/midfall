import Midfall.Proofs.Algebra.Stages.Opening.CallsWords

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairCall: the pairing precompile on words

## Purpose
The contract's last external call sends two pairs (a point of `G₁`, a point of `G₂`), 24 words, to
the pairing precompile, which answers one word. This file proves that the word is 1 exactly when the
sum of the two pairings is zero in the target group. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `pairingFrame_valid`: the model accepts the frame of two pairs of encoded points.
* `pairing_answer`: **the answer is 1 exactly when the sum of the two pairings is zero.**

## Proof strategy
The 24 words are the frame (4 + 8 + 4 + 8 words, each group an encoding). The model's reader cuts
the frame at the same places; the clauses `g1Valid` and `g2Valid` say that each piece is a valid
point, so the precompile answers. What it answers is `product` of the frame, which the clause
`pairing2` relates to the abstract pairing.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds` and `G1CodecLaws`, as hypotheses; and that the two encoded
points of `G₂` have 256 bytes, which `Eip2537.Holds` does not say.

## Not covered
Frames of other lengths, and points that are not encodings: the contract makes no such call.

## References
EIP-2537, "Pairing check"; `Midfall/Spec/Externals.lean` (`pairingPairs?`, `pairingOutput`);
`templates/partials/verifier/AssemblyHelpers.yul:211-232`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Precompiles)
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Yul (g1Bytes g2Bytes pairingFrame pairingPairs? pairingValidInput)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- The frame of two pairs is the four encodings one after the other. -/
theorem pairingFrame_pair (a b c d : Bytes) :
    pairingFrame [(a, b), (c, d)] = a ++ (b ++ (c ++ d)) := by
  have h : pairingFrame [(a, b), (c, d)] = Midfall.Yul.g1MsmFrame [(a, b), (c, d)] := rfl
  have h0 : Midfall.Yul.g1MsmFrame [] = ByteArray.empty := rfl
  rw [h, frame_cons, frame_cons, h0, ByteArray.append_empty]

/-- **The model accepts the frame of two pairs of encoded points.** Hypotheses `h1`, `h2`: the
    encodings in `G₂` have 256 bytes, so the reader's cuts are at the four pieces. -/
theorem pairingFrame_valid (h : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (R1 R2 : G₁)
    (Q1 Q2 : G₂) (h1 : (c₂.toEip Q1).size = 256) (h2 : (c₂.toEip Q2).size = 256) :
    pairingValidInput (pairingFrame [(g1.toEip R1, c₂.toEip Q1), (g1.toEip R2, c₂.toEip Q2)]) =
      true := by
  obtain ⟨p1, r1, v1⟩ := h.g1Valid R1
  obtain ⟨p2, r2, v2⟩ := h.g1Valid R2
  obtain ⟨q1, s1, w1⟩ := h.g2Valid Q1
  obtain ⟨q2, s2, w2⟩ := h.g2Valid Q2
  have z1 : (g1.toEip R1).size = 128 := hc.eipWidth R1
  have z2 : (g1.toEip R2).size = 128 := hc.eipWidth R2
  rw [pairingFrame_pair]
  set A := g1.toEip R1 with hA
  set B := c₂.toEip Q1 with hB
  set A' := g1.toEip R2 with hA'
  set B' := c₂.toEip Q2 with hB'
  have hs : (A ++ (B ++ (A' ++ B'))).size = 768 := by
    simp only [ByteArray.size_append, z1, z2, h1, h2]
  -- the four cuts
  have t1 : bytesTake (A ++ (B ++ (A' ++ B'))) 0 128 = some A := by
    have := bytesTake_mid ByteArray.empty A (B ++ (A' ++ B')) 0 128 rfl z1.symm
    rwa [ByteArray.empty_append] at this
  have t2 : bytesTake (A ++ (B ++ (A' ++ B'))) 128 256 = some B :=
    bytesTake_mid A B (A' ++ B') 128 256 z1.symm h1.symm
  have t3 : bytesTake (A ++ (B ++ (A' ++ B'))) 384 128 = some A' := by
    have := bytesTake_mid (A ++ B) A' B' 384 128 (by rw [ByteArray.size_append, z1, h1]) z2.symm
    rwa [ByteArray.append_assoc] at this
  have t4 : bytesTake (A ++ (B ++ (A' ++ B'))) 512 256 = some B' := by
    have := bytesTake_mid (A ++ B ++ A') B' ByteArray.empty 512 256
      (by rw [ByteArray.size_append, ByteArray.size_append, z1, h1, z2]) h2.symm
    rwa [ByteArray.append_empty, ByteArray.append_assoc, ByteArray.append_assoc] at this
  set F := A ++ (B ++ (A' ++ B')) with hF
  have g : pairingPairs?.go F 0 2 [] = some [(p1, q1), (p2, q2)] := by
    simp only [pairingPairs?.go, g1Bytes, g2Bytes, Midfall.Yul.pairingPairBytes, Nat.zero_add,
      t1, t2, r1, s1, t3, t4, r2, s2, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, Nat.reduceAdd]
  have e : pairingPairs? F = some [(p1, q1), (p2, q2)] := by
    rw [pairingPairs?, hs]
    exact g
  rw [pairingValidInput, e]
  simp [v1, v2, w1, w2]

/-- **The pairing precompile on words.**

    Reading: 24 words that hold `R1`, a `G₂` point `Q1`, `R2`, a `G₂` point `Q2`: the precompile at
    `0x0f` answers one word, 1 when `e(R1, Q1) + e(R2, Q2) = 0` and 0 otherwise. It never fails,
    because encoded points are valid.

    `h1`, `h2`: the encodings of the two `G₂` points have 256 bytes. `Eip2537.Holds` does not say it
    (`g2Of?` reads coordinates and ignores what follows). For the two points used it follows from
    the check of the SRS points' size in `Plan.of` (`PlanError.keyShape "size of an SRS point"`) and
    from `Decodes.g2`, `.sG2`, `.negSG2`: `TypedFacts.g2Size`, `.sG2Size`
    (`Stages/Glue/Facts.lean`). -/
theorem pairing_answer (hP : HonestPrecompiles Pc product) (h : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (R1 R2 : G₁) (Q1 Q2 : G₂) (h1 : (c₂.toEip Q1).size = 256)
    (h2 : (c₂.toEip Q2).size = 256) (f : ℕ → U256)
    (e1 : ∀ j < 4, f j = ptWord g1 R1 j)
    (e2 : ∀ j < 8, f (4 + j) = wordFrom (c₂.toEip Q1).data.toList (32 * j))
    (e3 : ∀ j < 4, f (12 + j) = ptWord g1 R2 j)
    (e4 : ∀ j < 8, f (16 + j) = wordFrom (c₂.toEip Q2).data.toList (32 * j)) :
    ∃ w : U256, Pc (BitVec.ofNat 256 0x0f) (Midfall.Ir.Bytes.wordsBytes f 24) =
        some (Midfall.Ir.Bytes.wordBytes w) ∧ (w = 1 ∨ w = 0) ∧
      (w = 1 ↔ P.e (Additive.ofMul R1) (Additive.ofMul Q1) +
        P.e (Additive.ofMul R2) (Additive.ofMul Q2) = 0) := by
  set F := pairingFrame [(g1.toEip R1, c₂.toEip Q1), (g1.toEip R2, c₂.toEip Q2)] with hF
  have hw : wordsBytes f 24 = F.data.toList := by
    rw [hF, pairingFrame_pair, show 24 = 4 + (8 + (4 + 8)) from rfl, wordsBytes_add,
      wordsBytes_add, wordsBytes_add, wordsBytes_pt hc R1 _ e1, wordsBytes_of_words _ 8 _ h1 e2,
      wordsBytes_pt hc R2 _ (fun j hj => by rw [← e3 j hj]; congr 1; omega),
      wordsBytes_of_words _ 8 _ h2 (fun j hj => by rw [← e4 j hj]; congr 1; omega)]
    simp only [ByteArray.toList_data_append]
  have hv : pairingValidInput F = true := pairingFrame_valid h hc R1 R2 Q1 Q2 h1 h2
  have ho : Midfall.Yul.pairingOutput product F =
      some (Midfall.Yul.pairingOutputWord (product F)) := by
    rw [Midfall.Yul.pairingOutput, hv]; rfl
  have k1 : (Midfall.Yul.pairingRelation product).output = Midfall.Yul.pairingOutput product := rfl
  have k2 : (Midfall.Yul.pairingRelation product).validInput = pairingValidInput := rfl
  have hs : SentByContract (BitVec.ofNat 256 0x0f) F.data.toList := by
    rw [← hw]
    exact .inr (.inr (.inr ⟨rfl, Midfall.Proofs.Yul.Bytes.wordsBytes_length f 24⟩))
  have ha := honest_output hP (rel := Midfall.Yul.pairingRelation product)
    (by simp [Midfall.Yul.honestRelations]) F hs (by rw [k2]; exact hv) (by rw [k1]; exact ho)
  have h01 : (1 : U256) ≠ 0 := by decide
  refine ⟨if product F then 1 else 0, ?_, ?_, ?_⟩
  · rw [hw]
    refine Eq.trans ha ?_
    rw [wordBytes_eq, Midfall.Yul.pairingOutputWord]
    cases product F <;> rfl
  · cases product F <;> simp
  · rw [← h.pairing2 R1 R2 Q1 Q2, ← hF]
    cases product F <;> simp

end

end Midfall.Proofs.Algebra.Stages
