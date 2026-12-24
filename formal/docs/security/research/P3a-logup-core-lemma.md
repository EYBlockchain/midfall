# P3a - Prototype: the LogUp core lemma in Lean 4 + Mathlib

Status: IN PROGRESS (written as the work proceeds; a later section supersedes an earlier one).

Files: `formal/security-prototypes/logup-core/LogUpCore.lean` (items 1-4) and
`formal/security-prototypes/logup-core/Telescoping.lean` (item 5).
Compile: `cd formal && lake env lean security-prototypes/logup-core/<file>.lean`.

## Design chosen (before any proof closed)

- One numerator definition `fracNum I b S r c = Σ_{k∈S} C (c k) * ∏_{i ∈ I.erase (r k)} (X + C (b i))`
  covers both the numerator over the set of distinct values (`I = V ⊆ K`, `b = id`, `r = a`) and the
  numerator over the rows themselves, with repetitions (`I = S`, `b = a`, `r = id`).
- `crossPoly S a c T b m` is the fully multiplied-out difference (no merging of equal values); its
  value at `β` is exactly the division-free identity. Degree `≤ #S + #T - 1`.
- The core is proved in polynomial form (evaluate the merged numerator at a pole); the `RatFunc`
  statement is a corollary through one bridge lemma `map_fracNum` valid for any ring hom `K[X] → L`.

## Checkpoint 1 (03:22) - items 1, 2, 3 closed, no `sorry`

`LogUpCore.lean` compiles (about 14 s wall with `import Mathlib`, of which about 5 s is the import).
Closed so far: `eval_neg_fracNum`, `map_fracNum`, `fracNum_mul_fracDen`, `natDegree_crossPoly_le`,
`netWeight_eq_of_crossPoly_eq_zero` (core, weighted), `card_filter_eval_crossPoly_le`,
`crossPoly_eq_zero_iff_ratFunc`, `eval_crossPoly_eq_zero_iff`, `mem_table_of_crossPoly_eq_zero`
(boolean selector), `subset_table_of_crossPoly_eq_zero`, `subset_table_of_ratFunc_eq` (paper form),
`card_clearedIdentity_le` (bound `N + M - 1`), `exists_bad_finset` (bound `2 * #V - 1`),
`exists_bad_finset_of_not_mem` (bound `2 * (N + M) - 1`).
Still to do: converse, counterexamples, non-vacuity examples, pole lemmas, telescoping.
