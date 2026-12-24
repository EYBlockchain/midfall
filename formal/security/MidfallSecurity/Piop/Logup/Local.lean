import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Midfall.Security.Logup (Local): stand-ins for the Core definitions

## What this file is
The one definition of `formal/docs/SECURITY-SPEC.md` §5 that the LogUp layer uses, `AtMost`, written
here because `MidfallSecurity/Core/` did not exist when this layer was written, with the five small
facts about it that the layer needs.

**STAND-IN, to be replaced.** When `Core/` is importable, delete `AtMost` here, import the Core
definition, and keep (or move to Core) the lemmas, whose statements do not change: the definition
below is word for word the one of SPEC §5.1.

## What it is for
Every count of the LogUp layer is stated as `AtMost bad d`: the set `bad` of challenge values has at
most `d` elements (decision S3 of the SPEC: a count, never a probability).

## Where it sits
Imports Mathlib only. Imported by every file of `MidfallSecurity/Piop/Logup/` that states a count.

## The main declarations
* `AtMost bad d`: `bad.encard ≤ d`.
* `AtMost.mono`: a smaller set, a larger bound.
* `AtMost.of_subset_finset`: how a count is proved, from a finite set that contains `bad`.
* `AtMost.union`, `AtMost.biUnion`: the union bound, for two sets and for a finite family.
* `atMost_of_card_le`: in a finite type with at most `d` elements every set has at most `d`.

## How to read it
`Set.encard` is the number of elements of a set as an extended natural number (`⊤` when the set is
infinite). So `AtMost bad d` says both that `bad` is finite and that it has at most `d` elements.

## What it does not do
No probability, and nothing about which type the challenges are drawn from: a count holds for every
distribution of the challenge. The step from a count to a probability is SPEC §5.2.
-/

set_option autoImplicit false

namespace Midfall.Security.Logup

variable {α : Type*}

/-- **`bad` has at most `d` elements.** The form of every count of bad challenge values
    (SPEC §5.1, decision S3). STAND-IN for the Core definition of the same name. -/
def AtMost (bad : Set α) (d : ℕ) : Prop := bad.encard ≤ d

/-- **A smaller set has at most as many elements, and a bound can be raised.**

    * In words: if `bad` has at most `d` elements, `bad'` is contained in `bad` and `d ≤ d'`, then
      `bad'` has at most `d'` elements.
    * Hypotheses: the count for `bad`; the inclusion; the order of the bounds.
    * Does not say: that `bad'` is smaller than `bad`.
    * Proof: `Set.encard_le_encard` and transitivity. -/
theorem AtMost.mono {bad bad' : Set α} {d d' : ℕ} (h : AtMost bad d) (hs : bad' ⊆ bad)
    (hd : d ≤ d') : AtMost bad' d' :=
  -- monotonicity of `encard`, then the two bounds
  (Set.encard_le_encard hs).trans (h.trans (by exact_mod_cast hd))

/-- **A set inside a finite set of at most `d` elements has at most `d` elements.** This is how
    every count of this layer is proved: the bad set is put inside an explicit `Finset`.

    * In words: if every bad value belongs to the finite set `s` and `s` has at most `d` elements,
      then there are at most `d` bad values.
    * Hypotheses: the inclusion; the size of `s`.
    * Does not say: that `bad` is equal to `s`.
    * Proof: `Set.encard_coe_eq_coe_finsetCard` and monotonicity. -/
theorem AtMost.of_subset_finset {bad : Set α} {d : ℕ} (s : Finset α) (hs : bad ⊆ (s : Set α))
    (hd : s.card ≤ d) : AtMost bad d := by
  -- `encard` of a coerced `Finset` is its `card`
  refine (Set.encard_le_encard hs).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hd

/-- **Union bound for two sets.**

    * In words: if there are at most `d₁` values bad for one reason and at most `d₂` bad for
      another, there are at most `d₁ + d₂` bad for one reason or the other.
    * Hypotheses: the two counts.
    * Does not say: that the two sets are disjoint (the bound is not tight when they meet).
    * Proof: `Set.encard_union_le`. -/
theorem AtMost.union {a b : Set α} {d₁ d₂ : ℕ} (h₁ : AtMost a d₁) (h₂ : AtMost b d₂) :
    AtMost (a ∪ b) (d₁ + d₂) := by
  -- `encard (a ∪ b) ≤ encard a + encard b`, then add the two bounds
  refine (Set.encard_union_le a b).trans ?_
  have := add_le_add h₁ h₂
  exact_mod_cast this

/-- **Union bound for a finite family.** Used for the lookups of a circuit, which share `θ` and `β`.

    * In words: if for each `i` of a finite family at most `d i` values are bad for reason `i`,
      then at most `∑ i, d i` values are bad for some reason of the family.
    * Hypotheses: one count for each member of the family.
    * Does not say: anything better when the sets overlap.
    * Proof: induction on the finite family, with `AtMost.union` at each step. -/
theorem AtMost.biUnion {ι : Type*} (I : Finset ι) {bad : ι → Set α} {d : ι → ℕ}
    (h : ∀ i ∈ I, AtMost (bad i) (d i)) : AtMost (⋃ i ∈ I, bad i) (∑ i ∈ I, d i) := by
  classical
  -- induction on `I`; the empty union is empty, an insertion is a binary union
  induction I using Finset.induction_on with
  | empty => simp [AtMost]
  | insert a s ha ih =>
    have e : (⋃ i ∈ insert a s, bad i) = bad a ∪ ⋃ i ∈ s, bad i := by
      ext x; simp
    rw [e, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **In a type with at most `d` elements, every set has at most `d` elements.** This is why a
    count that exceeds the size of the field is true for free: see `badBeta_atMost_zmod`.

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
