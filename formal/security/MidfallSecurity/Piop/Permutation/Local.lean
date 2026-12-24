import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card

/-!
# Stand-ins for the Core definitions that the permutation layer uses

## What this file is

**A temporary file.** It holds the one definition of `docs/SECURITY-SPEC.md` §5 that the
permutation layer needs and that `MidfallSecurity/Core/` did not yet provide when this layer was
written: `AtMost`, the count of bad challenge values (§5.1).

## What it is for

So that the files of `Piop/Permutation/` compile on their own. When `Core/` exports `AtMost`,
delete the definition here, import the Core file instead, and keep the three lemmas (or move them
to Core): the statements of this layer do not change, because the definition below is the text
of the SPEC.

## Where it sits

Imports Mathlib only. Imported by `TwoStage.lean`, `Sound.lean` and `Examples.lean`.

## The main declarations

* `AtMost bad d`: the set `bad` has at most `d` elements.
* `AtMost.mono`: a smaller set with a larger bound.
* `atMost_of_subset_finset`: how a bound on a finite set of roots becomes an `AtMost`.
* `atMost_card_filter`: from `AtMost` back to the count inside a finite set `S` of challenges.

## How to read it

`Set.encard` is the number of elements of a set, as a natural number or infinity. So `AtMost bad d`
also says that `bad` is finite.

## What it does not do

No probability. `docs/SECURITY-SPEC.md` §5.2 turns a count into a probability, once, for the
sampler of this verifier (a 256-bit digest reduced modulo the field order).
-/

set_option autoImplicit false

namespace Midfall.Security.Permutation

/-- **`bad` holds of at most `d` values** (stand-in for `AtMost` of `docs/SECURITY-SPEC.md` §5.1,
    with the same body).

    Every count of this layer has this form, with `bad` a function of the data fixed before the
    challenge is derived. -/
def AtMost {α : Type*} (bad : Set α) (d : ℕ) : Prop := bad.encard ≤ d

/-- **A smaller set with a larger bound.**

    * In words: if at most `d` values are bad, then at most `d'` values of any subset are, for
      every `d' ≥ d`.
    * Hypotheses: `hsub` the inclusion, `hd` the comparison of the bounds.
    * Does not say: that the bound is attained.
    * Proof: `Set.encard_le_encard` (called `Set.encard_mono`) and transitivity. -/
theorem AtMost.mono {α : Type*} {bad bad' : Set α} {d d' : ℕ} (h : AtMost bad d)
    (hsub : bad' ⊆ bad) (hd : d ≤ d') : AtMost bad' d' := by
  -- Strategy: `encard` is monotone for inclusion; then compare the two natural numbers in `ℕ∞`.
  unfold AtMost at *
  exact (Set.encard_le_encard hsub).trans (h.trans (by exact_mod_cast hd))

/-- **A set inside a finite set of at most `d` elements has at most `d` elements.**

    * In words: this is how "the bad values are roots of a non-zero polynomial of degree `d`"
      becomes a count: the roots form a finite set `s`.
    * Hypotheses: `hsub` the inclusion in the finite set, `hd` the size of the finite set.
    * Does not say: that `bad` is the whole of `s`.
    * Proof: `Set.encard_coe_eq_coe_finsetCard` computes the size of a finite set. -/
theorem atMost_of_subset_finset {α : Type*} {bad : Set α} {d : ℕ} (s : Finset α)
    (hsub : bad ⊆ (s : Set α)) (hd : s.card ≤ d) : AtMost bad d := by
  -- Strategy: `bad ⊆ ↑s`, `(↑s).encard = s.card ≤ d`.
  unfold AtMost
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hd

open Classical in
/-- **From `AtMost` to a count inside a finite set of challenges.**

    * In words: if at most `d` values are bad at all, then at most `d` values of any finite set
      `S` are bad. `S` is the set the challenge is drawn from (for a truncated challenge it is
      not the whole field).
    * Hypotheses: `h` the count.
    * Does not say: anything about the distribution on `S`.
    * Proof: the filtered set is a subset of `bad`; compare the two sizes in `ℕ∞`. -/
theorem atMost_card_filter {α : Type*} {bad : Set α} {d : ℕ} (h : AtMost bad d) (S : Finset α) :
    (S.filter fun x => x ∈ bad).card ≤ d := by
  -- Strategy: `↑(S.filter (· ∈ bad)) ⊆ bad`, then `Set.encard_coe_eq_coe_finsetCard`.
  have hsub : ((S.filter fun x => x ∈ bad : Finset α) : Set α) ⊆ bad := by
    intro x hx
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have h' := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at h'
  exact_mod_cast h'

end Midfall.Security.Permutation
