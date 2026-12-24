import Midfall.Reference.Common.Codec

/-!
# Game.Chain: the hash chain of the Reference transcript, in closed form

## What this file is
The closed form of the Reference transcript's hash chain (SECURITY-SPEC §3.3): with `A_0, A_1, …`
the byte blocks absorbed between squeezes, the hash inputs are `q_0 = A_0` and
`q_(i+1) = wordToBytesBE (H q_i) ++ A_(i+1)`, and challenge `i` is `frOfDigest (H q_i)`.

## What it is for
Layer G (T4) states its game against these hash inputs; layer A proves that `Reference.verify`
queries exactly them (`Abs.challenges`, not in this file).

## Where it sits
Imports `Midfall.Reference.Common.Codec` only. Used by `Game/Protocol.lean`, `Game/Experiment.lean`.

## The main declarations
`chainFrom`, `chainQueries`, `chainChallenges`; proved: `length_chainFrom`, `chainFrom_congr`.

## How to read it
`pre` is the transcript state left by the previous squeeze: empty at the start, then 32 bytes.

## What it does not do
It does not prove that `Reference.verify` computes this chain (layer A, `challenge_eq`).
-/

set_option autoImplicit false

namespace Midfall.Security.Game

open Midfall

/-- The hash inputs of the chain, starting from state `pre`, absorbing the blocks in order. -/
def chainFrom (H : Bytes → H256) (pre : Bytes) : List Bytes → List Bytes
  | [] => []
  | A :: As => (pre ++ A) :: chainFrom H (wordToBytesBE (H (pre ++ A))) As

/-- The hash inputs of the transcript: the chain from the empty state. -/
def chainQueries (H : Bytes → H256) (blocks : List Bytes) : List Bytes :=
  chainFrom H ByteArray.empty blocks

/-- The challenges of the transcript: each digest reduced modulo `p` (no 128-bit cut here; a
    protocol that cuts a challenge does so inside its own acceptance predicate). -/
def chainChallenges {p : ℕ} [Fact (Nat.Prime p)] (H : Bytes → H256) (blocks : List Bytes) :
    List (Fr p) :=
  (chainQueries H blocks).map (fun q => frOfDigest (H q))

/-- **One hash input per block.**
    * In words: the chain makes exactly one hash query per absorbed block.
    * Hypotheses: none.
    * Does not say: that the queries are distinct.
    * Proof: induction on the blocks. -/
theorem length_chainFrom (H : Bytes → H256) (pre : Bytes) (blocks : List Bytes) :
    (chainFrom H pre blocks).length = blocks.length := by
  -- Strategy: induction on `blocks`, generalising `pre`.
  induction blocks generalizing pre with
  | nil => rfl
  | cons A As ih => simp [chainFrom, ih]

/-- **The chain reads the hash only at its own queries.**
    * In words: two hash functions that agree on the chain's hash inputs give the same chain.
    * Hypotheses: `h`, agreement on every query of the chain computed with `H`.
    * Does not say: anything about other inputs, nor about `Reference.verify` (layer A).
    * Proof: induction on the blocks; the first query is the same, so its digest is the same. -/
theorem chainFrom_congr (H H' : Bytes → H256) (pre : Bytes) (blocks : List Bytes)
    (h : ∀ q ∈ chainFrom H pre blocks, H q = H' q) :
    chainFrom H pre blocks = chainFrom H' pre blocks := by
  -- Strategy: induction on `blocks`, generalising `pre`; rewrite the head digest with `h`.
  induction blocks generalizing pre with
  | nil => rfl
  | cons A As ih =>
    have h0 : H (pre ++ A) = H' (pre ++ A) := h _ (by simp [chainFrom])
    have ht : ∀ q ∈ chainFrom H (wordToBytesBE (H (pre ++ A))) As, H q = H' q :=
      fun q hq => h q (by simp [chainFrom, hq])
    simp only [chainFrom, h0] at ht ⊢
    rw [ih _ ht]

end Midfall.Security.Game
