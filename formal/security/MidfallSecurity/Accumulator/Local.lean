import Midfall.Reference.AccumulatorVerdict
import MidfallSecurity.Core.Count

/-!
# Accumulator.Local: stand-ins for Core definitions the accumulator layer needs

## What this file is
LOCAL STAND-INS, to be replaced by `Core/Batch.lean` and `Core/Sampler.lean` when they exist:
`batchWeights`, `batchErr` (SECURITY-SPEC §5.3, copied as written), the number of bits
`truncate` keeps, and the fibre count of `truncate`.

## What it is for
The fold bounds of T5 (`Accumulator/Fold.lean`) are stated with `batchErr`.

## Where it sits
Imports the Reference accumulator verdict and `Core/Count`. Used by every file of `Accumulator/`.

## The main declarations
`batchWeights`, `batchErr`, `truncBits`, `ncard_le_batchErr`, `batchErr_powers`,
`truncate_fibre_atMost`.

## How to read it
Each declaration has the signature SPEC §5.3 gives, so that the switch to Core is a rename.

## What it does not do
No bound on `batchErr` for three or more truncated weights (open, SPEC §10.1).
-/

set_option autoImplicit false

namespace Midfall.Security.Accumulator

open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- STAND-IN (Core/Batch.lean). The weights of `n` claims under challenge `c`: the Reference's
    `powers`, each cut by `truncate` when `truncatedChallenges` is on. -/
def batchWeights (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) : Array (Fr p) :=
  (if F.truncatedChallenges then truncatedPowers fc.numBits c n else powers c n).toArray

/-- STAND-IN (Core/Batch.lean). The largest number of challenges that send one non-zero vector
    of errors to zero under `batchWeights`. A defined number (decision S5). Differs from the
    SPEC text only by `∑ j : Fin n` and `getD (j : ℕ)`: as written, `j` elaborates as `ℕ`. -/
noncomputable def batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ) : ℕ :=
  ⨆ e : {e : Fin n → Fr p // e ≠ 0},
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e.1 j = 0}

/-- **A non-zero error vector has at most `batchErr` bad challenges.**
    In words: `batchErr` bounds each of the sets it is the supremum of.
    Hypotheses: `he`, the vector is not zero. Does not say: that the bound is small.
    Proof: `le_ciSup`, bounded above by `p` (`Set.ncard_le_card`-style bound in a finite type). -/
theorem ncard_le_batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ)
    (e : Fin n → Fr p) (he : e ≠ 0) :
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e j = 0}
      ≤ batchErr F fc n := by
  -- `le_ciSup` at `⟨e, he⟩`; `BddAbove` from `Set.ncard_le_ncard (Set.subset_univ _)`.
  sorry

/-- STAND-IN (Core/Batch.lean, SPEC §5.3). Untruncated weights: at most `n - 1` bad challenges.
    Proof: `powers c n = (List.range n).map (c ^ ·)`, then `atMost_sum_mul_pow`; `ciSup_le'`. -/
theorem batchErr_powers (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ)
    (h : F.truncatedChallenges = false) : batchErr F fc n ≤ n - 1 := by
  sorry

/-- The number of low bits `truncate numBits` keeps: 128 for `numBits = 255`. -/
def truncBits (numBits : ℕ) : ℕ := 8 * min (divCeil (divCeil numBits 8) 2) 32

/-- STAND-IN (Core/Sampler.lean). **Fibre of the 128-bit cut**: at most `⌈p / 2^k⌉` scalars
    truncate to a given value, `k = truncBits numBits`.
    Proof: `truncate numBits r = ((r.val % 2^k : ℕ) : Fr p)` (from `frToRepr`, `bytesToNatLE`);
    a residue class modulo `2^k` meets `[0, p)` in at most `⌈p / 2^k⌉` points. -/
theorem truncate_fibre_atMost (numBits : ℕ) (t : Fr p) :
    AtMost {r : Fr p | truncate numBits r = t}
      ((p + 2 ^ truncBits numBits - 1) / 2 ^ truncBits numBits) := by
  sorry

end Midfall.Security.Accumulator
