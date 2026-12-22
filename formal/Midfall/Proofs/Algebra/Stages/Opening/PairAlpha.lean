import Midfall.Proofs.Algebra.Stages.Opening.CallsWords
import Midfall.Proofs.Algebra.Stages.TranscriptRel
import Midfall.Spec.Exclusions
import Midfall.Ir.Blocks.Pairing

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairAlpha: the batching scalar on words

## Purpose
With a public accumulator, the contract checks two pairing equations at once: the second one times
a scalar `α` hashed from the four points. This file proves that the scalar that the code computes
from 17 words of memory is the typed `batchAlpha`. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `mod_rW`: a word modulo `r` is the word of its class.
* `batchFrame_words`: the 17 words are the typed preimage `batchPreimage`.
* `batchAlpha_word`: **the hash of the 17 words, reduced, is the word of `batchAlpha`.**

## Proof strategy
The bytes of the 17 words are cut into 1 + 4 + 4 + 4 + 4 words. The first is the domain tag, each
group of four is the encoding of a point (`wordsBytes_pt`), so the whole is `batchPreimage`. The
machine's hash of it is `H` (`KeccakIs`), and the reduction modulo `r` is `frOfDigest`.

## Assumptions
`KeccakIs` and `G1CodecLaws`, as hypotheses.

## Not covered
That the scalar makes the batching sound: this is the event A3 of `Midfall/Spec/Exclusions.lean`.

## References
`templates/partials/verifier/FinalPairing.yul:15-28`; `src/lowering/layout/mod.rs:141-161`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes (wordsBytes_succ)

/-- **A word modulo `r` is the word of its class.** Used for every scalar drawn from a hash. -/
theorem mod_rW (w : U256) : w % rW = wd (Nat.cast w.toNat : Fr r) := by
  have hr : rW.toNat = r := by rw [← frMod_eq_r]; decide
  exact eq_wd (by rw [BitVec.toNat_umod, hr, ZMod.val_natCast])

section
variable {G₁ : Type} [Group G₁] {g1 : G1Codec G₁}

/-- **The 17 words that the code hashes are the typed preimage**: the domain tag, then the proof's
    right and left points, then the accumulator's right and left points. -/
theorem batchFrame_words (hc : G1CodecLaws g1) (KL KR AL AR : G₁) (f : ℕ → U256)
    (h0 : f 0 = BitVec.ofNat 256 Midfall.Ir.pairingBatchTag)
    (h1 : ∀ j < 4, f (1 + j) = ptWord g1 KR j) (h2 : ∀ j < 4, f (5 + j) = ptWord g1 KL j)
    (h3 : ∀ j < 4, f (9 + j) = ptWord g1 AR j) (h4 : ∀ j < 4, f (13 + j) = ptWord g1 AL j) :
    wordsBytes f 17 = (batchPreimage g1 KL KR AL AR).data.toList := by
  have ht : wordsBytes f 1 = (wordToBytesBE accPairingBatchDomainTag).data.toList := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, wordsBytes_succ, h0, wordBytes_eq,
      bytesNatBE_eq_natToBytesBE]
    rfl
  rw [show 17 = 1 + (4 + (4 + (4 + 4))) from rfl, wordsBytes_add, wordsBytes_add, wordsBytes_add,
    wordsBytes_add, ht, wordsBytes_pt hc KR _ h1,
    wordsBytes_pt hc KL _ (fun j hj => by rw [← h2 j hj]; congr 1; omega),
    wordsBytes_pt hc AR _ (fun j hj => by rw [← h3 j hj]; congr 1; omega),
    wordsBytes_pt hc AL _ (fun j hj => by rw [← h4 j hj]; congr 1; omega)]
  simp only [batchPreimage, ByteArray.toList_data_append, List.append_assoc]

/-- **The batching scalar.** Points and bytes only.

    Reading: the 17 words that the code hashes are the domain tag and the four points in the order
    proof right, proof left, accumulator right, accumulator left; the hash modulo `r`, with 0
    replaced by 1, is the word of `batchAlpha`.

    Hypotheses: `hk`, the machine's `keccak256` is `H`; `hc`, a point has 128 bytes; `h0` to `h4`,
    what the 17 words hold. -/
theorem batchAlpha_word {env : ExecEnv} {H : Halo2.Hash} (hk : KeccakIs env H)
    (hc : G1CodecLaws g1) (KL KR AL AR : G₁) (f : ℕ → U256)
    (h0 : f 0 = BitVec.ofNat 256 Midfall.Ir.pairingBatchTag)
    (h1 : ∀ j < 4, f (1 + j) = ptWord g1 KR j) (h2 : ∀ j < 4, f (5 + j) = ptWord g1 KL j)
    (h3 : ∀ j < 4, f (9 + j) = ptWord g1 AR j) (h4 : ∀ j < 4, f (13 + j) = ptWord g1 AL j) :
    (let w := env.keccakOf (Midfall.Ir.Bytes.wordsBytes f 17) % rW
     if w = 0 then 1 else w) = wd (batchAlpha (p := r) H g1 KL KR AL AR) := by
  have e : env.keccakOf (wordsBytes f 17) % rW =
      wd (frOfDigest (p := r) (H (batchPreimage g1 KL KR AL AR))) := by
    rw [batchFrame_words hc KL KR AL AR f h0 h1 h2 h3 h4, hk, mod_rW]
    rfl
  unfold batchAlpha
  dsimp only
  rw [e]
  by_cases h : frOfDigest (p := r) (H (batchPreimage g1 KL KR AL AR)) = 0
  · rw [ite_eq_left ((wd_eq_zero _).mpr h), ite_eq_left h]
    simp [wd, ZMod.val_one]
  · rw [ite_eq_right (fun h' => h ((wd_eq_zero _).mp h')), ite_eq_right h]

end

end Midfall.Proofs.Algebra.Stages
