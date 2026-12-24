import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots

/-!
# Core.Count: counting bad challenges

## What this file is
The counting interface of the security track (SECURITY-SPEC §5.1, decision S3). One predicate,
`AtMost bad d`: the set `bad` has at most `d` elements. Then the algebra of that predicate (a
smaller set, a union, a product of two rounds, a preimage under a map with small fibres) and the
one source of every count in the track: a non-zero polynomial of degree at most `d` has at most `d`
roots.

## What it is for
Every per-round soundness lemma of the track has the form
`theorem step (pre : Prefix) : AtMost (bad pre) d`: once everything before the challenge is fixed
(`pre`), at most `d` values of the challenge help a cheating prover. The bad set is a function of
`pre`, so it cannot depend on anything derived after the challenge. No statement here is a
probability. `Core/Sampler.lean` turns a count of field elements into a count of digests, and layer
G divides by `2 ^ 256` once.

## Where it sits
Imports Mathlib only. Imported by every other file of `Core/` and by every layer.

## The main declarations
* `AtMost`: the predicate.
* `atMost_iff_ncard`, `atMost_iff_card_filter`, `atMost_coe_finset`: the same count as a natural
  number, as the size of a filtered `Finset`, and for a set that is a `Finset`.
* `AtMost.mono`, `AtMost.union`, `AtMost.biUnion`, `AtMost.iUnion`: a smaller set with a larger
  bound; the union bound for two sets and for a finite family.
* `AtMost.prod`, `AtMost.prod_set`: two rounds (the second bad set may depend on the first
  challenge), and a rectangle.
* `AtMost.preimage`, `AtMost.image`: a map whose fibres have at most `m` elements multiplies the
  count by `m`; an image does not increase it.
* `AtMost.exists_not_mem`: a good challenge exists when the bound is below the size of the type.
* `atMost_roots`, `atMost_roots_of_natDegree_le`, `atMost_eval_eq`, `atMost_sum_mul_pow`: roots of
  a non-zero polynomial; agreement points of two different polynomials; a non-zero vector combined
  by powers of the challenge.
* `atMost_bad_of_root` and `claim_of_not_mem_bad`: the schema the layers apply (below).

## How to read it
The schema. A round has a challenge `c`, a check the verifier makes (`check c`) and a claim about
data fixed before `c` (`claim`). The bad set is `{c | check c ∧ ¬ claim}`. To bound it, exhibit a
polynomial `P`, built from the data fixed before `c`, that is non-zero when the claim fails and
vanishes at every `c` that passes the check: `atMost_bad_of_root` then gives `AtMost bad d` with
`d` a bound on the degree of `P`. To use it, `claim_of_not_mem_bad` reads: a challenge outside the
bad set that passes the check proves the claim.

## What it does not do
No probability, no sampler, no challenge type: `α` is any type. Nothing about which sets are bad
for which round: that is the content of layers B to E.
-/

set_option autoImplicit false

open Polynomial

namespace Midfall.Security

universe u v w

section Basic

variable {α : Type u} {β : Type v}

/-- **`bad` holds of at most `d` values.** `Set.encard` is the number of elements of a set as an
    extended natural number (`⊤` for an infinite set), so `AtMost bad d` also says that `bad` is
    finite. Every per-round lemma of the track has this form (SECURITY-SPEC §5.1, decision S3). -/
def AtMost (bad : Set α) (d : ℕ) : Prop := bad.encard ≤ d

/-- **A bounded set is finite.**

    * In words: a set with at most `d` elements is finite.
    * Hypotheses: `h`, the count.
    * Does not say: how many elements there are.
    * Proof: `Set.finite_of_encard_le_coe`. -/
theorem AtMost.finite {bad : Set α} {d : ℕ} (h : AtMost bad d) : bad.Finite :=
  -- An extended count below a natural number is not `⊤`.
  Set.finite_of_encard_le_coe h

/-- **The count as a natural number.**

    * In words: for a finite set, `AtMost bad d` is `bad.ncard ≤ d`, with `Set.ncard` the number of
      elements as a natural number.
    * Hypotheses: `hf`, finiteness; without it `ncard` is `0` for an infinite set and the right
      side would hold of a set the left side rejects.
    * Does not say: anything for an infinite set.
    * Proof: `Set.Finite.cast_ncard_eq` and `Nat.cast_le`. -/
theorem atMost_iff_ncard {bad : Set α} {d : ℕ} (hf : bad.Finite) :
    AtMost bad d ↔ bad.ncard ≤ d := by
  -- Rewrite the extended count as the cast of `ncard`, then drop the casts.
  unfold AtMost
  rw [← hf.cast_ncard_eq]
  exact Nat.cast_le

/-- **The count for a set given as a `Finset`.**

    * In words: a finite set listed as `s` has at most `d` elements exactly when `s.card ≤ d`.
    * Hypotheses: none.
    * Does not say: anything about sets not given as a `Finset`; see `atMost_iff_card_filter`.
    * Proof: `Set.encard_coe_eq_coe_finsetCard` and `Nat.cast_le`. -/
theorem atMost_coe_finset {s : Finset α} {d : ℕ} : AtMost (↑s : Set α) d ↔ s.card ≤ d := by
  -- The extended count of a coerced `Finset` is the cast of its `card`.
  unfold AtMost
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le

/-- **The count as the size of a filter**, in a finite type.

    * In words: in a finite type, `bad` has at most `d` elements exactly when the `Finset` of the
      elements of the type that lie in `bad` has at most `d`.
    * Hypotheses: `[Fintype α]` to list the type; `[DecidablePred (· ∈ bad)]` to filter. Any
      instance will do: the statement is for whichever one is in scope.
    * Does not say: that the count is computable for a given `bad`; that depends on the instance.
    * Proof: the set is the coercion of the filter; then `atMost_coe_finset`. -/
theorem atMost_iff_card_filter [Fintype α] {bad : Set α} [DecidablePred (· ∈ bad)] {d : ℕ} :
    AtMost bad d ↔ (Finset.univ.filter (· ∈ bad)).card ≤ d := by
  -- `bad` is the coercion of the filter of `univ`.
  have h : bad = ↑(Finset.univ.filter (· ∈ bad)) := by
    ext x
    simp
  conv_lhs => rw [h]
  exact atMost_coe_finset

/-- **The empty set has at most `d` elements**, for every `d`.

    * In words: no challenge is bad when the bad set is empty.
    * Hypotheses: none.
    * Does not say: anything else.
    * Proof: `Set.encard_empty`. -/
theorem atMost_empty (d : ℕ) : AtMost (∅ : Set α) d := by
  -- The extended count of the empty set is `0`.
  unfold AtMost
  rw [Set.encard_empty]
  exact zero_le

/-- **A one-element set has at most one element.**

    * In words: a single bad value counts for one.
    * Hypotheses: none.
    * Does not say: anything else.
    * Proof: `Set.encard_singleton`. -/
theorem atMost_singleton (a : α) : AtMost ({a} : Set α) 1 := by
  -- The extended count of a singleton is `1`.
  unfold AtMost
  rw [Set.encard_singleton]
  exact le_rfl

/-- **Weakening: a smaller set, a larger bound.**

    * In words: if `bad` has at most `d` elements, every subset of it has at most `d'` elements
      for every `d' ≥ d`.
    * Hypotheses: `h` the count; `hsub` the inclusion; `hd` the comparison of the bounds.
    * Does not say: that the subset is smaller by any amount.
    * Proof: `Set.encard_le_encard` and transitivity. -/
theorem AtMost.mono {bad bad' : Set α} {d d' : ℕ} (h : AtMost bad d) (hsub : bad' ⊆ bad)
    (hd : d ≤ d') : AtMost bad' d' :=
  -- Monotonicity of the extended count, then the two bounds.
  (Set.encard_le_encard hsub).trans (h.trans (Nat.cast_le.2 hd))

/-- **The union bound for two sets.**

    * In words: the challenges that are bad for one reason or for another are at most
      `d₁ + d₂`.
    * Hypotheses: `h₁`, `h₂`, the two counts.
    * Does not say: that the bound is attained; the two sets may overlap.
    * Proof: `Set.encard_union_le`. -/
theorem AtMost.union {bad₁ bad₂ : Set α} {d₁ d₂ : ℕ} (h₁ : AtMost bad₁ d₁) (h₂ : AtMost bad₂ d₂) :
    AtMost (bad₁ ∪ bad₂) (d₁ + d₂) := by
  -- The count of a union is at most the sum of the counts.
  unfold AtMost at *
  rw [Nat.cast_add]
  exact (Set.encard_union_le _ _).trans (add_le_add h₁ h₂)

/-- **The union bound for a finite family.**

    * In words: the challenges that are bad for some `i` of the finite index set `I` are at most
      the sum over `I` of the individual bounds.
    * Hypotheses: `h`, one count for each index of `I`.
    * Does not say: anything for an infinite family.
    * Proof: induction on `I` with `AtMost.union`. -/
theorem AtMost.biUnion {ι : Type w} (I : Finset ι) {bad : ι → Set α} {d : ι → ℕ}
    (h : ∀ i ∈ I, AtMost (bad i) (d i)) : AtMost (⋃ i ∈ I, bad i) (∑ i ∈ I, d i) := by
  -- Induction on the index set: the empty union is empty, and inserting one index is a union of
  -- two sets.
  classical
  induction I using Finset.induction_on with
  | empty => simpa using atMost_empty (α := α) 0
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).union
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The union bound for a family indexed by a finite type.**

    * In words: the challenges that are bad for some index are at most the sum of the bounds.
    * Hypotheses: `[Fintype ι]`; `h`, one count for each index.
    * Does not say: anything for an infinite index type.
    * Proof: `AtMost.biUnion` over `Finset.univ`. -/
theorem AtMost.iUnion {ι : Type w} [Fintype ι] {bad : ι → Set α} {d : ι → ℕ}
    (h : ∀ i, AtMost (bad i) (d i)) : AtMost (⋃ i, bad i) (∑ i, d i) := by
  -- The union over the type is the union over `Finset.univ`.
  have := AtMost.biUnion (Finset.univ : Finset ι) (bad := bad) (d := d) fun i _ => h i
  simpa using this

/-- **An image is no larger.**

    * In words: the image of a set with at most `d` elements has at most `d` elements.
    * Hypotheses: `h`, the count.
    * Does not say: anything about preimages; see `AtMost.preimage`.
    * Proof: `Set.encard_image_le`. -/
theorem AtMost.image {bad : Set α} {d : ℕ} (h : AtMost bad d) (f : α → β) :
    AtMost (f '' bad) d :=
  -- An image has at most as many elements as its source.
  (Set.encard_image_le f bad).trans h

/-- **A map with small fibres multiplies the count.**

    * In words: if at most `m` inputs are sent to each bad value and there are at most `d` bad
      values, then at most `d * m` inputs are sent into the bad set. This is how a count of
      field elements becomes a count of digests (`Core/Sampler.lean`), and how the cut of a
      challenge to 128 bits is accounted for.
    * Hypotheses: `h`, the count of bad values; `hf`, the bound on each fibre over a bad value.
    * Does not say: anything about fibres over values that are not bad.
    * Proof: the preimage is the union, over the finite set `bad`, of the fibres; then
      `AtMost.biUnion` and `Finset.sum_const`. -/
theorem AtMost.preimage {bad : Set β} {d m : ℕ} (h : AtMost bad d) (f : α → β)
    (hf : ∀ c ∈ bad, AtMost (f ⁻¹' {c}) m) : AtMost (f ⁻¹' bad) (d * m) := by
  -- List `bad` as a `Finset` `s`; the preimage of `bad` is the union of the fibres over `s`.
  classical
  have hfin := h.finite
  have hs : hfin.toFinset.card ≤ d := by
    have h' := h
    unfold AtMost at h'
    rw [hfin.encard_eq_coe_toFinset_card] at h'
    exact Nat.cast_le.1 h'
  have hU : f ⁻¹' bad = ⋃ c ∈ hfin.toFinset, f ⁻¹' {c} := by
    ext x
    simp
  rw [hU]
  refine (AtMost.biUnion hfin.toFinset (d := fun _ => m) fun c hc =>
    hf c (hfin.mem_toFinset.1 hc)).mono subset_rfl ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right m hs

/-- **A good challenge exists** when the bound is below the size of the challenge type.

    * In words: if fewer values are bad than there are values, some value is not bad.
    * Hypotheses: `[Fintype α]`; `h`, the count; `hd`, the bound is smaller than the type.
    * Does not say: how to find a good value.
    * Proof: otherwise `bad` is everything, of size `Fintype.card α > d`. -/
theorem AtMost.exists_not_mem [Fintype α] {bad : Set α} {d : ℕ} (h : AtMost bad d)
    (hd : d < Fintype.card α) : ∃ x, x ∉ bad := by
  -- By contradiction: if every value is bad, the count of `bad` is the size of the type.
  by_contra hcon
  push Not at hcon
  have huniv : bad = Set.univ := Set.eq_univ_of_forall hcon
  unfold AtMost at h
  rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card] at h
  exact absurd (Nat.cast_le.1 h) (not_le.2 hd)

/-- **A rectangle.**

    * In words: the pairs whose two components are both bad are at most `d₁ * d₂`.
    * Hypotheses: `h₁`, `h₂`, the two counts.
    * Does not say: anything about pairs with one bad component; that is `AtMost.prod`.
    * Proof: `Set.encard_prod`. -/
theorem AtMost.prod_set {bad₁ : Set α} {bad₂ : Set β} {d₁ d₂ : ℕ} (h₁ : AtMost bad₁ d₁)
    (h₂ : AtMost bad₂ d₂) : AtMost (bad₁ ×ˢ bad₂) (d₁ * d₂) := by
  -- The count of a product set is the product of the counts.
  unfold AtMost at *
  rw [Set.encard_prod, Nat.cast_mul]
  exact mul_le_mul' h₁ h₂

/-- **Two rounds.**

    * In words: a first challenge `x` with at most `d₁` bad values, then a second challenge `y`
      with at most `d₂` bad values whatever `x` was. The pairs `(x, y)` that are bad at one round
      or the other are at most `d₁ * #β + #α * d₂`. Divided by `#α * #β` this is
      `d₁ / #α + d₂ / #β`: the errors of the two rounds add.
    * Hypotheses: `[Fintype α] [Fintype β]`, since the bound mentions the two sizes; `h₁` the
      first count; `h₂` the second count, for **every** first challenge, so the second bad set may
      depend on the first challenge.
    * Does not say: anything when the second bound depends on `x`; state it with the largest.
    * Proof: split the pairs by which round is bad. The first part is the rectangle
      `bad₁ ×ˢ univ`. The second is counted row by row: `Finset.sum_product` and
      `Finset.sum_le_card_nsmul`. -/
theorem AtMost.prod [Fintype α] [Fintype β] {bad₁ : Set α} {bad₂ : α → Set β} {d₁ d₂ : ℕ}
    (h₁ : AtMost bad₁ d₁) (h₂ : ∀ x, AtMost (bad₂ x) d₂) :
    AtMost {q : α × β | q.1 ∈ bad₁ ∨ q.2 ∈ bad₂ q.1}
      (d₁ * Fintype.card β + Fintype.card α * d₂) := by
  -- Pass to `Finset`s with classical decidability and count the two parts.
  classical
  rw [atMost_iff_card_filter] at h₁ ⊢
  have h₂' : ∀ x, (Finset.univ.filter (· ∈ bad₂ x)).card ≤ d₂ := fun x =>
    atMost_iff_card_filter.1 (h₂ x)
  have hsplit : (Finset.univ.filter (· ∈ {q : α × β | q.1 ∈ bad₁ ∨ q.2 ∈ bad₂ q.1}))
      = (Finset.univ.filter fun q : α × β => q.1 ∈ bad₁)
        ∪ (Finset.univ.filter fun q : α × β => q.2 ∈ bad₂ q.1) := by
    ext q
    simp
  rw [hsplit]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · -- pairs whose first component is bad: the product of the bad first challenges with `univ`
    have heq : (Finset.univ.filter fun q : α × β => q.1 ∈ bad₁)
        = (Finset.univ.filter (· ∈ bad₁)) ×ˢ (Finset.univ : Finset β) := by
      ext q
      simp
    rw [heq, Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ h₁
  · -- pairs whose second component is bad for the first: at most `d₂` in each row
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    have hrow : ∀ x ∈ (Finset.univ : Finset α),
        (∑ y : β, if (x, y).2 ∈ bad₂ (x, y).1 then 1 else 0) ≤ d₂ := by
      intro x _
      rw [← Finset.card_filter]
      exact h₂' x
    refine (Finset.sum_le_card_nsmul _ _ d₂ hrow).trans ?_
    simp

end Basic

/-! ## Roots of a non-zero polynomial -/

section Roots

variable {K : Type u} [CommRing K] [IsDomain K]

/-- **A non-zero polynomial has at most as many roots as its degree.**

    * In words: at most `P.natDegree` values `x` have `P(x) = 0`.
    * Hypotheses: `hP`, the polynomial is not zero; the zero polynomial vanishes everywhere.
      `[IsDomain K]`: over a ring with zero divisors a polynomial can have more roots than its
      degree (`2X` over `ZMod 4` has two).
    * Does not say: that the bound is attained.
    * Proof: the set of roots is the `Finset` `P.roots.toFinset`, of size at most
      `P.roots.card ≤ P.natDegree` (`Polynomial.card_roots'`). -/
theorem atMost_roots {P : K[X]} (hP : P ≠ 0) : AtMost {x : K | P.eval x = 0} P.natDegree := by
  -- The roots as a `Finset`, then `Multiset.toFinset_card_le` and `Polynomial.card_roots'`.
  classical
  have hset : {x : K | P.eval x = 0} = ↑P.roots.toFinset := by
    ext x
    simp [Polynomial.mem_roots hP, Polynomial.IsRoot]
  rw [hset, atMost_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)

/-- **The same with a degree bound `d`**, the form later statements consume.

    * In words: a non-zero polynomial of degree at most `d` has at most `d` roots.
    * Hypotheses: `hP` as in `atMost_roots`; `hd` the degree bound.
    * Does not say: anything when `P = 0`.
    * Proof: `atMost_roots` and `AtMost.mono`. -/
theorem atMost_roots_of_natDegree_le {P : K[X]} (hP : P ≠ 0) {d : ℕ} (hd : P.natDegree ≤ d) :
    AtMost {x : K | P.eval x = 0} d :=
  -- Weaken the bound of `atMost_roots`.
  (atMost_roots hP).mono subset_rfl hd

/-- **Two different polynomials agree at few points.**

    * In words: two different polynomials of degree at most `d` take the same value at at most
      `d` points. This is how a claimed identity is compared with the true one.
    * Hypotheses: `hPQ`, the polynomials differ; `hP`, `hQ`, the degree bounds.
    * Does not say: where they agree.
    * Proof: `P - Q` is non-zero of degree at most `d`; its roots are the agreement points. -/
theorem atMost_eval_eq {P Q : K[X]} (hPQ : P ≠ Q) {d : ℕ} (hP : P.natDegree ≤ d)
    (hQ : Q.natDegree ≤ d) : AtMost {x : K | P.eval x = Q.eval x} d := by
  -- Apply the root count to `P - Q`.
  have h := atMost_roots_of_natDegree_le (sub_ne_zero.2 hPQ)
    ((natDegree_sub_le P Q).trans (max_le hP hQ))
  refine h.mono ?_ le_rfl
  intro x hx
  simpa [sub_eq_zero] using hx

/-- **A non-zero vector combined by powers of a challenge.**

    * In words: for `m + 1` field elements `a 0, …, a m`, not all zero, at most `m` challenges `y`
      give `∑ i, a i * y ^ i = 0`. This is the count behind the combination of the identities by
      powers of `y`, and behind `batchErr_powers` (`Core/Batch.lean`).
    * Hypotheses: `ha`, some entry is not zero.
    * Does not say: anything for weights other than powers; truncated weights are `batchErr`.
    * Proof: the sum is the value at `y` of the polynomial `∑ i, C (a i) * X ^ i`, which is
      non-zero (its coefficient `i` is `a i`) and of degree at most `m`. -/
theorem atMost_sum_mul_pow {m : ℕ} {a : Fin (m + 1) → K} (ha : a ≠ 0) :
    AtMost {y : K | ∑ i : Fin (m + 1), a i * y ^ (i : ℕ) = 0} m := by
  -- The polynomial with coefficients `a`.
  set P : K[X] := ∑ i : Fin (m + 1), C (a i) * X ^ (i : ℕ) with hPdef
  have hcoeff : ∀ j : Fin (m + 1), P.coeff j = a j := by
    intro j
    rw [hPdef, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Polynomial.coeff_C_mul_X_pow]
      have : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hne : P ≠ 0 := by
    intro h0
    apply ha
    funext j
    have := hcoeff j
    rw [h0] at this
    simpa using this.symm
  have hdeg : P.natDegree ≤ m := by
    rw [hPdef]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (a i) (i : ℕ)).trans (Nat.lt_succ_iff.1 i.2)
  have heval : ∀ y : K, P.eval y = ∑ i : Fin (m + 1), a i * y ^ (i : ℕ) := by
    intro y
    rw [hPdef, Polynomial.eval_finsetSum]
    simp
  refine (atMost_roots_of_natDegree_le hne hdeg).mono ?_ le_rfl
  intro y hy
  show P.eval y = 0
  rw [heval]
  exact hy

/-- **The schema of a round lemma.**

    * In words: a round has a check the verifier makes with the challenge `c` (`check c`) and a
      claim about data fixed before `c` (`claim`). If a polynomial `P`, fixed before `c`, is
      non-zero whenever the claim fails and vanishes at every challenge that passes the check,
      then at most `d` challenges pass the check although the claim fails.
    * Hypotheses: `hP`, a false claim makes `P` non-zero (this is where the algebra of each
      argument goes); `hd`, the degree bound, which becomes the error term; `hroot`, the check
      forces a root.
    * Does not say: that the claim holds; only how many challenges can hide its failure.
    * Proof: if the claim holds the bad set is empty; otherwise it lies in the roots of `P`. -/
theorem atMost_bad_of_root {claim : Prop} {check : K → Prop} {P : K[X]} {d : ℕ}
    (hP : ¬ claim → P ≠ 0) (hd : P.natDegree ≤ d) (hroot : ∀ c, check c → P.eval c = 0) :
    AtMost {c : K | check c ∧ ¬ claim} d := by
  -- Case on the claim.
  by_cases hc : claim
  · refine (atMost_empty d).mono ?_ le_rfl
    intro c hcb
    exact absurd hc hcb.2
  · exact (atMost_roots_of_natDegree_le (hP hc) hd).mono (fun c hcb => hroot c hcb.1) le_rfl

end Roots

/-- **Reading a round lemma backwards.**

    * In words: a challenge that passes the check and is not in the bad set proves the claim.
      This is the step the assembly (layer F) takes at each round.
    * Hypotheses: `hgood`, the challenge is outside the bad set; `hcheck`, it passes the check.
    * Does not say: how likely `hgood` is; that is the count of the bad set.
    * Proof: unfold the set. -/
theorem claim_of_not_mem_bad {α : Type u} {claim : Prop} {check : α → Prop} {c : α}
    (hgood : c ∉ {c : α | check c ∧ ¬ claim}) (hcheck : check c) : claim := by
  -- Otherwise `c` would be in the bad set.
  by_contra hn
  exact hgood ⟨hcheck, hn⟩

end Midfall.Security
