import MidfallSecurity.Core.Count
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Features
import Mathlib.Data.Set.Card

/-!
# Core.Batch: the batching weights and `batchErr` (CRUDE)

## What this file is
SECURITY-SPEC §5.3: `batchWeights` from the Reference's own `powers` / `truncatedPowers`, and
`batchErr`, the largest number of challenges that send one non-zero error vector to zero, as a
defined number (decision S5).

## What it is for
The counts of the `x1` and `x4` rounds (layer E).

## Where it sits
Imports `Core/Count.lean` and the Reference's `Arith`, `Features`.

## The main declarations
`batchWeights`, `batchErr`, `batchErr_powers`, `batchErr_two`.

## How to read it
`batchErr F fc n` is a number, never a hypothesis: no theorem can be vacuous because of it.

## What it does not do
No bound for three or more truncated terms (open, SPEC §10.1). CRUDE SKELETON: proofs `sorry`;
the example at a small prime is not written.
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The weights with which the opening batches `n` claims under challenge `c`: the powers of `c`,
    each cut by `truncate fc.numBits` when the feature is on (`Exec/Kzg/MultiOpen.lean:186`). -/
def batchWeights (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) : Array (Fr p) :=
  if F.truncatedChallenges then (truncatedPowers fc.numBits c n).toArray
  else (powers c n).toArray

/-- The largest number of challenges that send one non-zero vector of errors to zero (S5). -/
noncomputable def batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ) : ℕ :=
  ⨆ e : {e : Fin n → Fr p // e ≠ 0},
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e.1 j = 0}

/-- **Untruncated weights: at most `n - 1` bad challenges.**
    Proof: the weights are `c ^ j` (`powers`), so `atMost_sum_mul_pow`; then `ciSup_le`. -/
theorem batchErr_powers (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ)
    (h : F.truncatedChallenges = false) : batchErr F fc n ≤ n - 1 := by
  -- `powers c n` is `[c ^ 0, …, c ^ (n - 1)]` (induction on `powers.go`); each set is the root set
  -- of a non-zero polynomial of degree `≤ n - 1` (`atMost_sum_mul_pow`); `ciSup_le`.
  sorry

/-- **Two truncated terms: at most `⌈p / 2^128⌉` bad challenges** (research 11 §6c), at the
    deployed `numBits = 255`.
    Proof: `w₀ = truncate 1 = 1`, so `e₀ + e₁·truncate c = 0` fixes `truncate c` (or needs `e₀ = 0`
    and then `truncate c = 0`); `card_truncate_fibre_le`. -/
theorem batchErr_two (F : Features) (fc : FieldConsts (Fr p))
    (h : F.truncatedChallenges = true) (hb : fc.numBits = 255) :
    batchErr F fc 2 ≤ (p + 2 ^ 128 - 1) / 2 ^ 128 := by
  -- As in the docstring. Not done in the crude skeleton.
  sorry

end Midfall.Security
