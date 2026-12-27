import MidfallSecurity.Core.Count

/-!
# Two counting helpers of the permutation layer, on top of Core's `AtMost`

## What this file is

What is left of the stand-in file of this layer. It used to define `AtMost` (SECURITY-SPEC §5.1)
and `AtMost.mono` before `MidfallSecurity/Core/` existed. Both now come from `Core/Count.lean`
(`Midfall.Security.AtMost`, `Midfall.Security.AtMost.mono`), with the same body and the same
statement, so the local copies were deleted (phase 1, task W1.C of
`docs/security/DELEGATION.md`). The two helpers below have no counterpart in Core and stay.

## What it is for

So that the files of `Piop/Permutation/` have Core's `AtMost` in scope through one import, and
two bridges between `AtMost` and `Finset` cardinalities.

## Where it sits

Imports `Core/Count.lean`. Imported by `Cells.lean`, hence by every file of this layer.

## The main declarations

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
