/-
Counting core, part 4 (prototype): a reusable "bad challenge count" interface.

`BadCount S bad d` says: at most `d` of the challenges in the finite set `S` are bad.
`S` is arbitrary (truncated challenges), so nothing here is a probability; a random-oracle
argument divides `d` by `S.card` once, at the very end.

The file gives the definition, its unfolding for any decidability instance, and the algebra the
later arguments need: weakening, union bound (two events, a finite family), existence of a good
challenge, and the composition of two rounds (a first challenge `x ∈ S`, then a second challenge
`y ∈ S'` whose bad set may depend on `x`).  One instance (univariate root counting) shows how the
lemmas of `RootCount.lean` are consumed.

Self-contained: imports Mathlib only.  Compile with
`cd formal && lake env lean security-prototypes/counting-core/BadCount.lean`.
-/
import Mathlib

namespace CountingCore

section BadCount

variable {α β : Type*}

open scoped Classical in
/-- `BadCount S bad d`: at most `d` elements of the finite challenge set `S` satisfy `bad`.
The count uses classical decidability; `badCount_iff` restates it for any instance. -/
def BadCount (S : Finset α) (bad : α → Prop) (d : ℕ) : Prop :=
  (S.filter bad).card ≤ d

/-- `BadCount` unfolds to `(S.filter bad).card ≤ d` whatever the decidability instance in use.
This is how a concrete counting lemma is turned into a `BadCount` and back. -/
theorem badCount_iff {S : Finset α} {bad : α → Prop} [DecidablePred bad] {d : ℕ} :
    BadCount S bad d ↔ (S.filter bad).card ≤ d := by
  unfold BadCount
  have h : (@Finset.filter α bad (fun a => Classical.propDecidable (bad a)) S)
      = S.filter bad := by
    apply Finset.filter_congr_decidable
  rw [h]

/-- Weakening: a smaller event with a larger bound. If `bad'` implies `bad` on `S` and `d ≤ d'`,
a bound `d` for `bad` gives the bound `d'` for `bad'`. -/
theorem BadCount.mono {S : Finset α} {bad bad' : α → Prop} {d d' : ℕ} (h : BadCount S bad d)
    (himp : ∀ x ∈ S, bad' x → bad x) (hd : d ≤ d') : BadCount S bad' d' := by
  classical
  rw [badCount_iff] at h ⊢
  refine le_trans (Finset.card_le_card ?_) (h.trans hd)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, himp x hx.1 hx.2⟩

/-- Union bound for two events: the challenges that are bad for one reason or the other are at
most `d₁ + d₂`. -/
theorem BadCount.or {S : Finset α} {bad₁ bad₂ : α → Prop} {d₁ d₂ : ℕ} (h₁ : BadCount S bad₁ d₁)
    (h₂ : BadCount S bad₂ d₂) : BadCount S (fun x => bad₁ x ∨ bad₂ x) (d₁ + d₂) := by
  classical
  rw [badCount_iff] at h₁ h₂ ⊢
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h₁ h₂)

/-- Union bound for a finite family of events indexed by `I`: the challenges that are bad for
some `i ∈ I` are at most `∑ i ∈ I, d i`. -/
theorem BadCount.exists_mem {ι : Type*} {S : Finset α} (I : Finset ι) {bad : ι → α → Prop}
    {d : ι → ℕ} (h : ∀ i ∈ I, BadCount S (bad i) (d i)) :
    BadCount S (fun x => ∃ i ∈ I, bad i x) (∑ i ∈ I, d i) := by
  classical
  rw [badCount_iff]
  have hsub : (S.filter fun x => ∃ i ∈ I, bad i x) ⊆ I.biUnion fun i => S.filter (bad i) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, i, hi, hbad⟩ := hx
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hxS, hbad⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro i hi
  exact badCount_iff.1 (h i hi)

/-- A good challenge exists: if the bound `d` is smaller than the size of `S`, some `x ∈ S` is
not bad. This is how a count is turned into an extraction / existence statement. -/
theorem BadCount.exists_good {S : Finset α} {bad : α → Prop} {d : ℕ} (h : BadCount S bad d)
    (hd : d < S.card) : ∃ x ∈ S, ¬ bad x := by
  classical
  rw [badCount_iff] at h
  by_contra hcon
  push Not at hcon
  have hfilter : S.filter bad = S := Finset.filter_true_of_mem hcon
  rw [hfilter] at h
  exact absurd h (not_le.2 hd)

/-- Counting the good challenges: at least `S.card - d` elements of `S` are not bad.
The form a "for all but `d` challenges" statement takes. -/
theorem BadCount.card_good {S : Finset α} {bad : α → Prop} [DecidablePred bad] {d : ℕ}
    (h : BadCount S bad d) : S.card - d ≤ (S.filter fun x => ¬ bad x).card := by
  rw [badCount_iff] at h
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) bad
  omega

/-- Two rounds: a first challenge `x ∈ S` with at most `d₁` bad values, then a second challenge
`y ∈ S'` with at most `d₂` bad values for every `x`. The bad pairs are at most
`d₁ * #S' + #S * d₂`; divided by `#S * #S'` this is `d₁ / #S + d₂ / #S'`. -/
theorem BadCount.prod {S : Finset α} {S' : Finset β} {bad₁ : α → Prop} {bad₂ : α → β → Prop}
    {d₁ d₂ : ℕ} (h₁ : BadCount S bad₁ d₁) (h₂ : ∀ x ∈ S, BadCount S' (bad₂ x) d₂) :
    BadCount (S ×ˢ S') (fun p : α × β => bad₁ p.1 ∨ bad₂ p.1 p.2)
      (d₁ * S'.card + S.card * d₂) := by
  classical
  rw [badCount_iff] at h₁ ⊢
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · -- the pairs whose first component is bad: a product of `S.filter bad₁` with `S'`
    have heq : ((S ×ˢ S').filter fun p : α × β => bad₁ p.1) = (S.filter bad₁) ×ˢ S' := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [heq, Finset.card_product]
    exact Nat.mul_le_mul_right _ h₁
  · -- the pairs whose second component is bad for the first: at most `d₂` for each `x`
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ x ∈ S, (∑ y ∈ S', if bad₂ (x, y).1 (x, y).2 then 1 else 0) ≤ d₂ := by
      intro x hx
      rw [← Finset.card_filter]
      exact badCount_iff.1 (h₂ x hx)
    refine (Finset.sum_le_card_nsmul S _ d₂ hrow).trans ?_
    simp

end BadCount

/-! ## How a counting lemma becomes a `BadCount`, and an example -/

section Instances

open Polynomial

/-- Univariate root counting as a `BadCount`: for a non-zero polynomial of degree at most `d`,
at most `d` challenges of any finite set `S` are roots. -/
theorem badCount_eval_eq_zero {K : Type*} [CommRing K] [IsDomain K] {P : K[X]} (hP : P ≠ 0)
    {d : ℕ} (hd : P.natDegree ≤ d) (S : Finset K) :
    BadCount S (fun x => P.eval x = 0) d := by
  classical
  rw [badCount_iff]
  refine le_trans (Polynomial.card_le_degree_of_subset_roots ?_) hd
  intro x hx
  rw [Finset.mem_val, Finset.mem_filter] at hx
  exact (Polynomial.mem_roots hP).2 hx.2

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- Example at `ZMod 17`: two rounds, each with a degree-one identity. A challenge `x` is bad if
`x - 1 = 0`, then `y` is bad if `y - x = 0`. At most `1 * 17 + 17 * 1 = 34` of the `289` pairs
are bad, so a good pair exists. -/
example : ∃ p ∈ (Finset.univ : Finset (ZMod 17)) ×ˢ (Finset.univ : Finset (ZMod 17)),
    ¬ ((X - C 1 : (ZMod 17)[X]).eval p.1 = 0 ∨ (X - C p.1 : (ZMod 17)[X]).eval p.2 = 0) := by
  have h₁ : BadCount (Finset.univ : Finset (ZMod 17))
      (fun x => (X - C 1 : (ZMod 17)[X]).eval x = 0) 1 :=
    badCount_eval_eq_zero (X_sub_C_ne_zero 1) (natDegree_X_sub_C 1).le _
  have h₂ : ∀ x ∈ (Finset.univ : Finset (ZMod 17)), BadCount (Finset.univ : Finset (ZMod 17))
      (fun y => (X - C x : (ZMod 17)[X]).eval y = 0) 1 :=
    fun x _ => badCount_eval_eq_zero (X_sub_C_ne_zero x) (natDegree_X_sub_C x).le _
  have h := BadCount.prod h₁ h₂
  apply h.exists_good
  simp

end Instances

end CountingCore
#print axioms CountingCore.BadCount
#print axioms CountingCore.badCount_iff
#print axioms CountingCore.BadCount.mono
#print axioms CountingCore.BadCount.or
#print axioms CountingCore.BadCount.exists_mem
#print axioms CountingCore.BadCount.exists_good
#print axioms CountingCore.BadCount.card_good
#print axioms CountingCore.BadCount.prod
#print axioms CountingCore.badCount_eval_eq_zero
