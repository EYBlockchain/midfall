import MidfallSecurity.Core.Key
import MidfallSecurity.Core.Batch
import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Kzg.Params
import Midfall.Reference.Exec.Kzg.GSMul
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Features
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Opening.Local: the definitions of layer E that Core does not have

## What this file is
The SPEC §5 definitions layer E needs and Core does not provide: `weight` (one batching weight),
`fibreMax` (the largest fibre of a map) and `x3Of` (the `x3` the verifier uses). The commitment
`commit`, the setup predicate `SrsOf` (`Core/Key.lean`), the weights `batchWeights` and the
number `batchErr` (`Core/Batch.lean`) are Core's: the stand-ins this file used to hold were
removed on 2026-12-27 (phase 1, W1.E) and every file of `Opening/` now names Core's definitions.

## What it is for
The bad sets and counts of `Opening/Rounds.lean`.

## Where it sits
Imports `Core/Key.lean`, `Core/Batch.lean` and the Reference's `Msm`, `Params`, `GSMul`, `Arith`;
used by every file of `Opening/`.

## The main declarations
`weight`, `fibreMax`, `x3Of`, `powers_go_eq`, `batchWeights_getD`.

## How to read it
`weight F fc c j` is the `j`-th entry of Core's `batchWeights F fc c n` for every `n > j`
(`batchWeights_getD`), so a bad set written with `weight` is the set Core's `batchErr` counts.
`fibreMax` is kept, not replaced by Core's `truncMult` (`Core/Sampler.lean`): `truncMult` is a
closed-form upper bound on the fibres of `truncate`, `fibreMax f` is the exact largest fibre of
any map `f`. They are different numbers; a bound `fibreMax (x3Of F fc) ≤ truncMult …` is a lemma
still to be written (it needs Core's `card_truncate_fibre_le`).

## What it does not do
No bound on `batchErr` (that is `batchErr_le_of_untruncated` in `Opening/Rounds.lean` and
`batchErr_powers` in Core), no bound on `fibreMax`.
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The `j`-th batching weight of challenge `c`: `c ^ j`, cut to 128 bits when the feature is on
    (`truncatedPowers`, `Arith.lean:342`). Core has no such definition; it is the entry `j` of
    Core's `batchWeights` (`batchWeights_getD`). -/
def weight (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (j : ℕ) : Fr p :=
  if F.truncatedChallenges then truncate fc.numBits (c ^ j) else c ^ j

/-- The largest fibre of a map on a finite type (for `truncate` it is about `⌈p / 2^128⌉` for
    BLS12-381; for the identity it is `1`). A defined number. Kept rather than replaced by Core's
    `truncMult`, which is an upper bound for `truncate` only (module docstring). -/
noncomputable def fibreMax {α β : Type} (f : α → β) : ℕ := ⨆ b : β, Set.ncard (f ⁻¹' {b})

/-- The `x3` the verifier uses, from the raw squeezed value (`MultiOpen.lean:342`). Core has no
    such definition. -/
def x3Of (F : Features) (fc : FieldConsts (Fr p)) (x3raw : Fr p) : Fr p :=
  if F.truncatedChallenges then truncate fc.numBits x3raw else x3raw

omit [Fact (Nat.Prime p)] in
/-- **The Reference's running product, by index.**

    * In words: `powers.go base n a` is the list `a, base·a, base²·a, …` of length `n`.
    * Hypotheses: none (any field).
    * Does not say: anything about `truncate`.
    * Proof: induction on `n`; `List.range_succ_eq_map` peels the first entry. -/
theorem powers_go_eq {K : Type} [Field K] [DecidableEq K] (base : K) :
    ∀ (n : ℕ) (a : K), powers.go base n a = (List.range n).map fun i => base ^ i * a
  | 0, a => by rw [powers.go]; rfl
  | n + 1, a => by
      -- One step of `go`, then the induction hypothesis at `base * a`.
      rw [powers.go, powers_go_eq base n, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

/-- **The weights read through Core's `batchWeights` are `weight`.**

    * In words: for `j < n`, entry `j` of the `n` batching weights of `c` is `weight F fc c j`,
      cut or not according to the profile.
    * Hypotheses: `hj`, the index is in range (out of range `getD` returns the default `0`).
    * Does not say: anything about `j ≥ n`.
    * Proof: `powers c n` is `(range n).map (c ^ ·)` (`powers_go_eq`), `truncatedPowers` maps
      `truncate` over it; read entry `j` with `List.getElem_map`, `List.getElem_range`. -/
theorem batchWeights_getD (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) {n j : ℕ}
    (hj : j < n) : (batchWeights F fc c n).getD j 0 = weight F fc c j := by
  -- Rewrite both lists as maps over `range n`, then read entry `j`.
  have hpow : powers c n = (List.range n).map fun i => c ^ i := by
    rw [powers, powers_go_eq]
    simp
  unfold batchWeights weight truncatedPowers
  cases F.truncatedChallenges <;> simp [hpow, Array.getD_eq_getD_getElem?, hj]

end Midfall.Security.Opening
