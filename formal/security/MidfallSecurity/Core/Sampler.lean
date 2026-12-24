import MidfallSecurity.Core.Count
import Midfall.Reference.Common.Codec
import Midfall.Reference.Exec.Arith

/-!
# Core.Sampler: from a count of field elements to a count of digests (CRUDE)

## What this file is
SECURITY-SPEC §5.2: `digestMult p`, the fibres of the real `frOfDigest` and of the real `truncate`,
and the count-to-probability step as a pure count on `H256`.

## What it is for
Layer G divides the digest count by `2 ^ 256` once.

## Where it sits
Imports `Core/Count.lean` and the Reference's `frOfDigest`, `truncate`.

## The main declarations
`digestMult`, `card_frOfDigest_fibre_le`, `atMost_frOfDigest_preimage`, `truncMult`,
`card_truncate_fibre_le`.

## How to read it
A fibre bound times a count of bad field elements gives a count of bad digests
(`AtMost.preimage`).

## What it does not do
No probability. CRUDE SKELETON: the fibre bounds are `sorry`.
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security

/-- The most digests that map to one field element: `⌈2^256 / p⌉` (three for BLS12-381). -/
def digestMult (p : ℕ) : ℕ := (2 ^ 256 + p - 1) / p

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **Each field element has at most `digestMult p` digests.**
    Proof: the fibre is `{d | d.toNat % p = c.val}`, an arithmetic progression in `[0, 2^256)`. -/
theorem card_frOfDigest_fibre_le (c : Fr p) :
    AtMost {d : H256 | (frOfDigest d : Fr p) = c} (digestMult p) := by
  -- Count the `j < 2^256` with `j ≡ c.val (mod p)`: at most `⌈2^256 / p⌉` (`Nat.count_modEq_card`
  -- or a direct injection `j ↦ j / p` into `range (digestMult p)`). Not done in the crude skeleton.
  sorry

/-- **A count of bad field elements is a count of bad digests.** In words: if at most `d`
    challenges are bad, at most `d * digestMult p` digests give a bad challenge.
    Proof: `AtMost.preimage` with `card_frOfDigest_fibre_le`. -/
theorem atMost_frOfDigest_preimage {bad : Set (Fr p)} {d : ℕ} (h : AtMost bad d) :
    AtMost {dg : H256 | (frOfDigest dg : Fr p) ∈ bad} (d * digestMult p) :=
  -- The preimage of `bad`; each fibre over a bad value has at most `digestMult p` digests.
  h.preimage (fun dg : H256 => (frOfDigest dg : Fr p)) fun c _ => card_frOfDigest_fibre_le c

/-- The most field elements that `truncate numBits` sends to one value: `⌈p / 2^(8·b)⌉`, with
    `b = ⌈⌈numBits / 8⌉ / 2⌉` the number of bytes kept. -/
def truncMult (p numBits : ℕ) : ℕ :=
  let b := divCeil (divCeil numBits 8) 2
  (p + 2 ^ (8 * b) - 1) / 2 ^ (8 * b)

/-- **Each value of the cut has at most `truncMult` preimages.**
    Proof: `truncate numBits x = x.val % 2^(8b)` (as in `truncate_eq_cutX3`), then count the
    residues. -/
theorem card_truncate_fibre_le (numBits : ℕ) (c : Fr p) :
    AtMost {x : Fr p | truncate numBits x = c} (truncMult p numBits) := by
  -- Rewrite `truncate` by `bytesToNatLE_natToBytesLE`; the fibre lies in one residue class
  -- modulo `2^(8b)` inside `[0, p)`. Not done in the crude skeleton.
  sorry

end Midfall.Security
