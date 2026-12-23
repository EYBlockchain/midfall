import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Opening.CallsWords
import Midfall.Proofs.Algebra.Stages.Transcript.Encoding

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.MsmPoints: a multiplication that answers had points only

## Purpose
The contract does not check that the points of a proof are on the curve and in the subgroup: the
precompile `G1MSM` does. This file states what the contract gets from it, on words and for any
number of pairs. Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `msmPairs_go_valid`: the model's reader of pairs, when it succeeds on points that pass, read a
  point at every place.
* `wordFrom_wordsBytes`: a word written in a row of words is read back.
* `msm_points`: **a multiplication that answers had points only.**

## Proof strategy
An honest precompile answers only if the model's test `g1MsmValidInput` passes. That test reads the
pairs one after the other. So at every place `160 · i` there is a frame of 128 bytes that the
model reads as a pair of coordinates, and the pair is a point of the subgroup.
`Eip2537.Holds.g1Decodes` gives the typed point of each frame. Its words are the words of the
input at that place.

## Assumptions
`HonestPrecompiles` and `Eip2537.Holds`, as hypotheses.

## Not covered
The value of the answer: `msm_answer` (Opening/CallsWords.lean).

## References
`Midfall/Spec/Externals.lean` (`g1MsmPairs?`); EIP-2537, "ABI for G1 MSM".
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Yul
open Midfall.Ir (Precompiles)
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes

/-! ### The model's reader -/

/-- **The reader of pairs read a point at every place.** Suppose the loop reads `n` pairs from the
    byte `o`, and every point in its result passes the test. Then each of the `n` places has 128
    bytes that the model reads as a point, and the point passes the test. -/
theorem msmPairs_go_valid (b : Bytes) : ∀ (n o : ℕ) (acc ps : List ((ℕ × ℕ) × ℕ)),
    g1MsmPairs?.go b o n acc = some ps → (∀ x ∈ ps, g1PointMsmValid x.1 = true) →
    (∀ x ∈ acc, g1PointMsmValid x.1 = true) ∧
      ∀ i < n, o + 160 * i + 128 ≤ b.size ∧ ∃ pt,
        g1Of? (bytesSlice b (o + 160 * i) 128) = some pt ∧ g1PointMsmValid pt = true
  | 0, _, acc, ps, h, hv => by
      simp only [g1MsmPairs?.go, Option.some.injEq] at h
      exact ⟨fun x hx => hv x (h ▸ List.mem_reverse.2 hx),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, o, acc, ps, h, hv => by
      rw [g1MsmPairs?.go] at h
      split at h
      · rename_i pb sb hp hs
        split at h
        · rename_i P hP
          obtain ⟨h1, h2⟩ := msmPairs_go_valid b n _ _ ps h hv
          have hsz : o + 128 ≤ b.size := by
            by_contra hn
            rw [bytesTake, show o + g1Bytes = o + 128 from rfl, ite_eq_right hn] at hp
            cases hp
          have hpb : pb = bytesSlice b o 128 :=
            Option.some.inj (hp.symm.trans (bytesTake_slice b o 128 hsz))
          refine ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), fun i hi => ?_⟩
          cases i with
          | zero =>
              have hv0 : g1PointMsmValid P = true := h1 (P, bytesToNatBE sb) (List.mem_cons_self ..)
              rw [hpb] at hP
              rw [Nat.mul_zero, Nat.add_zero]
              exact ⟨hsz, P, hP, hv0⟩
          | succ i =>
              have := h2 i (by omega)
              rwa [show o + g1MsmPairBytes + 160 * i = o + 160 * (i + 1) by
                rw [show g1MsmPairBytes = 160 from rfl]; omega] at this
        · cases h
      · cases h

/-! ### Words and bytes -/

/-- **A word written in a row of words is read back.** -/
theorem wordFrom_wordsBytes (f : ℕ → U256) (n m : ℕ) (h : m < n) :
    wordFrom (wordsBytes f n) (32 * m) = f m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (1 + d) := ⟨n - m - 1, by omega⟩
  refine wordFrom_piece (A := wordsBytes f m)
    (B := wordsBytes (fun j => f (m + (1 + j))) d) ?_ (wordsBytes_length f m)
  rw [wordsBytes_add, wordsBytes_add]
  simp [wordsBytes]

section Points
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {product : Midfall.Yul.PairingProduct} {Pc : Precompiles}

/-- **A multiplication that answers had points only, for any number of pairs.**

    In words: send `k` pairs of five words to the honest precompile `0x0c`. If it answers, the first
    four words of every pair are the 128-byte form of an element of the group. The scalars are any
    words.

    `Eip2537.Holds` does not state this for `k` pairs, and nothing is assumed for `k` pairs here:
    the model answers only if it read every point and every point passed; `Eip2537.Holds.g1Decodes`,
    which is about one point, applies to each. Used by `finalMsm_takes`, `pairingInputs_takes`. -/
theorem msm_points (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product) (k : ℕ)
    (f : ℕ → U256) (out : List UInt8)
    (h : Pc (BitVec.ofNat 256 0x0c) (Midfall.Ir.Bytes.wordsBytes f (5 * k)) = some out) :
    ∀ i < k, ∃ Q : G₁, ∀ j < 4, f (5 * i + j) = ptWord g1 Q j := by
  intro i hi
  have hlen : (wordsBytes f (5 * k)).length = 160 * k := by rw [wordsBytes_length]; omega
  -- the model accepted the input
  have hv : g1MsmValidInput ⟨(wordsBytes f (5 * k)).toArray⟩ = true := by
    have hr := hP g1MsmRelation (by simp [honestRelations]) (wordsBytes f (5 * k))
      (sent_msm k (by omega) f)
    rw [show g1MsmRelation.address = BitVec.ofNat 256 0x0c from rfl, h] at hr
    by_contra hn
    have hn' : g1MsmRelation.validInput ⟨(wordsBytes f (5 * k)).toArray⟩ = false :=
      Bool.eq_false_of_not_eq_true hn
    simp [ExternalCallRelation.respond, hn'] at hr
  -- so it read a point at the place of pair `i`
  have hs : (⟨(wordsBytes f (5 * k)).toArray⟩ : Bytes).size = 160 * k := by
    simpa [ByteArray.size] using hlen
  obtain ⟨h128, hpt⟩ : 0 + 160 * i + 128 ≤ (⟨(wordsBytes f (5 * k)).toArray⟩ : Bytes).size ∧
      ∃ pt, g1Of? (bytesSlice ⟨(wordsBytes f (5 * k)).toArray⟩ (0 + 160 * i) 128) = some pt ∧
        g1PointMsmValid pt = true := by
    unfold g1MsmValidInput at hv
    split at hv
    · cases hv
    · rename_i ps hps
      unfold g1MsmPairs? at hps
      split at hps
      · cases hps
      · rw [hs, show g1MsmPairBytes = 160 from rfl, Nat.mul_div_cancel_left _ (by omega)] at hps
        exact (msmPairs_go_valid _ _ _ _ _ hps (List.all_eq_true.1 hv)).2 i hi
  rw [Nat.zero_add] at h128 hpt
  -- the frame is the encoding of a typed point
  have hl : (bytesSlice ⟨(wordsBytes f (5 * k)).toArray⟩ (160 * i) 128).data.toList =
      ((wordsBytes f (5 * k)).drop (160 * i)).take 128 := by
    rw [bytesSlice, Nat.min_eq_left (by omega), Nat.min_eq_left h128]
    simp [List.extract_eq_take_drop]
  have hsz : (bytesSlice ⟨(wordsBytes f (5 * k)).toArray⟩ (160 * i) 128).size = g1Bytes := by
    have := congrArg List.length hl
    rw [List.length_take, List.length_drop, hlen] at this
    rw [ByteArray.size, ← Array.length_toList, this, show g1Bytes = 128 from rfl]
    omega
  obtain ⟨Q, -, hQ⟩ := hH.g1Decodes _ (by rw [hsz]; rfl) hpt
  refine ⟨Q, fun j hj => ?_⟩
  rw [ptWord, hQ, hl, ← wordFrom_slice _ _ _ _ (by omega),
    show 160 * i + 32 * j = 32 * (5 * i + j) by omega, wordFrom_wordsBytes _ _ _ (by omega)]

end Points

end Midfall.Proofs.Algebra.Stages
