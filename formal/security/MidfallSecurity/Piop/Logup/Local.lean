import MidfallSecurity.Core.Count

/-!
# Midfall.Security.Logup (Local): the two counting facts the LogUp layer adds to Core's

## What this file is
The counting predicate of the LogUp layer is Core's `Midfall.Security.AtMost`
(`Core/Count.lean`, SECURITY-SPEC §5.1). This file used to hold a stand-in for it, written when
`Core/` did not exist; the stand-in and its lemmas `mono`, `union`, `biUnion` (word for word
Core's) were removed on 2026-12-27, and every statement of the layer now names Core's
definition. What is left are two facts Core does not state, in the form this layer uses them.

## What it is for
Every count of the LogUp layer is stated as `AtMost bad d`: the set `bad` of challenge values has at
most `d` elements (decision S3 of the SPEC: a count, never a probability). The two facts here are
how those counts are proved: from an explicit `Finset`, and from the size of a finite field.

## Where it sits
Imports `Core/Count.lean`. Imported by every file of `MidfallSecurity/Piop/Logup/` that states a
count.

## The main declarations
* `AtMost.of_subset_finset`: how a count is proved, from a finite set that contains `bad`.
* `atMost_of_card_le`: in a finite type with at most `d` elements every set has at most `d`.

## How to read it
`AtMost bad d` is `bad.encard ≤ d` (Core). Inside the namespace `Midfall.Security.Logup` the
names `AtMost`, `AtMost.mono`, `AtMost.union`, `AtMost.biUnion` resolve to Core's; the two
lemmas below live in `Midfall.Security.Logup` so as not to claim names in Core's namespace.

## What it does not do
No probability, and nothing about which type the challenges are drawn from: a count holds for every
distribution of the challenge. The step from a count to a probability is SPEC §5.2.
-/

set_option autoImplicit false

namespace Midfall.Security.Logup

variable {α : Type*}

/-- **A set inside a finite set of at most `d` elements has at most `d` elements.** This is how
    every count of this layer is proved: the bad set is put inside an explicit `Finset`.

    * In words: if every bad value belongs to the finite set `s` and `s` has at most `d` elements,
      then there are at most `d` bad values.
    * Hypotheses: the inclusion; the size of `s`.
    * Does not say: that `bad` is equal to `s`.
    * Proof: Core's `atMost_coe_finset` for `s`, then Core's `AtMost.mono`. -/
theorem AtMost.of_subset_finset {bad : Set α} {d : ℕ} (s : Finset α) (hs : bad ⊆ (s : Set α))
    (hd : s.card ≤ d) : AtMost bad d :=
  -- the coerced `Finset` has at most `d` elements; a subset of it too
  (atMost_coe_finset.2 hd).mono hs le_rfl

/-- **In a type with at most `d` elements, every set has at most `d` elements.** This is why a
    count that exceeds the size of the field is true for free: see `atMost_badBetaVals_zmod`.

    * In words: a set cannot have more elements than the type it lives in.
    * Hypotheses: the type is finite and has at most `d` elements.
    * Does not say: anything useful when `d` is smaller than the type.
    * Proof: `Set.encard_le_card` and `ENat.card_eq_coe_fintype_card`. -/
theorem atMost_of_card_le [Fintype α] (bad : Set α) {d : ℕ} (h : Fintype.card α ≤ d) :
    AtMost bad d := by
  -- `encard bad ≤ ENat.card α = Fintype.card α ≤ d`
  refine Set.encard_le_card.trans ?_
  rw [ENat.card_eq_coe_fintype_card]
  exact_mod_cast h

/-- `AtMost` is not vacuous: the set `{0, 1}` of natural numbers has at most 2 elements, and it
    does not have at most 1. -/
example : AtMost ({0, 1} : Set ℕ) 2 ∧ ¬ AtMost ({0, 1} : Set ℕ) 1 := by
  constructor
  · exact AtMost.of_subset_finset {0, 1} (by simp) (by simp)
  · unfold AtMost
    rw [Set.encard_pair (by decide)]
    decide

end Midfall.Security.Logup
