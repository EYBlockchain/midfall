import Mathlib.Algebra.Polynomial.Roots
import Midfall.Spec.Exclusions

/-!
# Midfall.Proofs.Rarity: the counts behind "the three events are rare"

## Purpose
The headline statements exclude three events, A1, A2 and A3 (`Midfall/Spec/Exclusions.lean`).
SPEC §2.5 and the design document (section "Are the events bugs?") argue that a prover cannot use
them, except with tiny odds. That argument has two steps:

1. **Counts.** Fix everything that the transcript holds before a challenge is drawn. Then only a few
   values of that challenge make the event happen: at most `n` for A2, at most one for A3, and for
   A1 at most one value of `β` and then at most the degree of the lookup's inputs for `x`.
2. **Odds.** Model Keccak as a random function. Then a challenge hits a set of `k` values with odds
   `k / r` on each try, and a prover who tries `T` times hits it with odds at most `T · k / r`.

This file proves step 1. **Step 2 is not proved**: it needs a model of the hash as a random
function, and none of the statements of the project has one. No statement uses this file; it backs
the prose.

## Main definitions
None.

## Main statements
* `card_roots_le`: a polynomial that is not 0 has at most as many roots as its degree.
* `a2_count`: **A2.** At most `n` values of `x` have `x ^ n = 1`.
* `a3_atMostOne`: **A3.** For four fixed points, unless both of Rust's pairing equations hold, at
  most one `α` makes the contract's combined equation hold.
* `a1_beta_count`: **A1, the draw of `β`.** For fixed polynomials `f₁ … fₘ`, at most `m` values of
  `β` make some `fⱼ + β` the zero polynomial.
* `a1_x_count`: **A1, the draw of `x`.** For any other `β`, at most `deg f₁ + … + deg fₘ` values of
  `x` make some `fⱼ(x) + β` zero.

## Proof strategy
A2 and A1 are the bound on the roots of a polynomial (`Polynomial.card_le_degree_of_subset_roots`),
applied to `X ^ n - 1` and to each `fⱼ + β`, with a union bound over the inputs
(`card_filter_exists_le`). A3 is linear algebra: by bilinearity the combined defect is
`d_K + α • d_A` (`Reference.pairingDefect_batched`), and in a vector space a line through a point
that is not 0 meets 0 at most once (`line_subsingleton`).

## Assumptions
None beyond the hypotheses of each theorem.

## Not covered
* Step 2, the odds, as said above.
* **For A1, that the `fⱼ` are polynomials fixed before `β` and `x`.** The Rust verifier computes
  `fⱼ(x)` from the evaluations that the proof carries, and the prover sends these after `x`. If they
  are the values of the committed polynomials at `x`, each `fⱼ` is a polynomial in `X` fixed by the
  commitments and by `θ`, and the counts apply. If they are not, the prover reaches A1 at will: an
  input that is one advice column, with the evaluation `-β`, does it. The contract then accepts only
  if its multi-open check passes on a wrong evaluation, which the binding of KZG commitments
  excludes. That binding is a cryptographic assumption and is not proved here. So "A1 is rare" means
  "A1 together with the contract's acceptance is rare", not "A1 is rare".
* For A1, the link between the key's lookup expressions and polynomials, and their degree: an
  expression of degree `d` in columns of degree below `n` gives a polynomial of degree below
  `d · n`.
* For A3, that the contract replaces a draw of 0 by 1 (`Reference.batchAlpha`). The value 1 then has
  twice the odds of any other, so the odds of A3 on one try are at most `2 / r`, not `1 / r`.

## References
SPEC §2.5; `Midfall/Spec/Exclusions.lean` (the events); `docs/design.tex`, section "Are the events
bugs?"; PLAN §3 decision 113.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Rarity

open Polynomial

/-! ### Counting in a finite field -/

section Field
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **A polynomial that is not 0 has at most as many roots as its degree.**

    In words: in a finite field, the number of `x` with `f(x) = 0` is at most the degree of `f`,
    unless `f` is the zero polynomial. The tool for A1 and A2. -/
theorem card_roots_le (f : K[X]) (hf : f ≠ 0) :
    (Finset.univ.filter fun x => f.eval x = 0).card ≤ f.natDegree :=
  card_le_degree_of_subset_roots fun _ hx => (mem_roots hf).2 (Finset.mem_filter.1 hx).2

/-- **The union bound.** If each `P f` holds of at most `n f` elements, then "some `P f`, for `f` in
    the list" holds of at most the sum of the `n f`. -/
theorem card_filter_exists_le {α β : Type} [Fintype α] [DecidableEq α] (P : β → α → Prop)
    [∀ f, DecidablePred (P f)] (n : β → ℕ) :
    ∀ (fs : List β), (∀ f ∈ fs, (Finset.univ.filter (P f)).card ≤ n f) →
      (Finset.univ.filter fun x => ∃ f ∈ fs, P f x).card ≤ (fs.map n).sum
  | [], _ => by simp
  | f :: fs, h => by
    have e : (Finset.univ.filter fun x => ∃ g ∈ f :: fs, P g x) =
        Finset.univ.filter (P f) ∪ Finset.univ.filter fun x => ∃ g ∈ fs, P g x := by
      ext x; simp
    rw [e, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h f List.mem_cons_self)
      (card_filter_exists_le P n fs fun g hg => h g (List.mem_cons_of_mem _ hg)))

/-- **A2: at most `n` values of `x` are in the domain.**

    In words: for `n > 0`, at most `n` elements `x` of the field have `x ^ n = 1`. The event A2 is
    `x ^ vk.n = 1` for the challenge `x`, and `vk.n = 2 ^ k` is not 0. For Nightfall `n = 2 ^ 21`,
    so `x` hits the domain with odds at most `2 ^ 21 / r`, about `2 ^ -234`, on each try (step 2,
    not proved).

    Strategy: the roots of `X ^ n - 1`. -/
theorem a2_count (n : ℕ) (hn : 0 < n) :
    (Finset.univ.filter fun x : K => x ^ n = 1).card ≤ n := by
  have h := card_roots_le (X ^ n - C 1 : K[X]) (X_pow_sub_C_ne_zero hn 1)
  rw [natDegree_X_pow_sub_C] at h
  simpa [sub_eq_zero] using h

/-- **A1, the draw of `β`: at most one value of `β` for each input.**

    In words: for polynomials `f₁ … fₘ`, at most `m` values of `β` make some `fⱼ + β` the zero
    polynomial. Since `θ` and the commitments are fixed before `β` is drawn, so are the `fⱼ`, when
    the proof's evaluations are honest (see "Not covered" at the head of the file).

    Strategy: `f + C a = 0` and `f + C b = 0` give `C a = C b`, so `a = b`; then the union bound. -/
theorem a1_beta_count (fs : List K[X]) :
    (Finset.univ.filter fun β : K => ∃ f ∈ fs, f + C β = 0).card ≤ fs.length := by
  have h := card_filter_exists_le (fun (f : K[X]) (β : K) => f + C β = 0) (fun _ => 1) fs
    fun f _ => Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact C_inj.1 ((add_right_inj f).1 (ha.trans hb.symm))
  simpa using h

/-- **A1, the draw of `x`: at most the sum of the degrees.**

    In words: let `β` make no `fⱼ + β` the zero polynomial. Then at most
    `deg f₁ + … + deg fₘ` values of `x` make some denominator `fⱼ(x) + β` zero. For an input
    expression of degree `d` in columns of degree below `n`, `deg fⱼ < d · n`; so for Nightfall,
    with `n = 2 ^ 21`, the odds per input are below `d · 2 ^ 21 / r`.

    Strategy: the roots of each `fⱼ + β`, whose degree is that of `fⱼ`; then the union bound. -/
theorem a1_x_count (fs : List K[X]) (β : K) (h : ∀ f ∈ fs, f + C β ≠ 0) :
    (Finset.univ.filter fun x : K => ∃ f ∈ fs, f.eval x + β = 0).card ≤
      (fs.map natDegree).sum :=
  card_filter_exists_le (fun (f : K[X]) (x : K) => f.eval x + β = 0) natDegree fs fun f hf => by
    have h1 := card_roots_le (f + C β) (h f hf)
    rw [natDegree_add_C] at h1
    simpa using h1

end Field

/-! ### A3 -/

/-- **A line through a point that is not 0 meets 0 at most once.**

    In words: in a vector space, if `d₁` and `d₂` are not both 0, at most one scalar `α` has
    `d₁ + α • d₂ = 0`. -/
theorem line_subsingleton {K V : Type} [Field K] [AddCommGroup V] [Module K V] (d₁ d₂ : V)
    (h : ¬ (d₁ = 0 ∧ d₂ = 0)) : {α : K | d₁ + α • d₂ = 0}.Subsingleton := by
  intro a ha b hb
  simp only [Set.mem_ofPred_eq] at ha hb
  have h2 : (a - b) • d₂ = 0 := by
    rw [sub_smul]
    have := congrArg₂ (· - ·) ha hb
    simpa using this
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd ⟨by simpa [h3] using ha, h3⟩ h

section Pairing
open Midfall.Halo2 Midfall.Reference
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **A3: at most one `α` passes the contract's check when Rust's checks do not both pass.**

    In words: fix the two sides `K_L`, `K_R` of the proof's pairing input and the two sides `A_L`,
    `A_R` of the accumulator. If Rust's two pairing equations do not both hold, then at most one
    scalar `α` makes the contract's combined equation hold. The contract draws `α` by hashing the
    four points (`Reference.batchAlpha`), so after they are fixed; with Keccak as a random function
    the odds are at most `2 / r` on each try (the 2 because a draw of 0 becomes 1).

    Strategy: the combined defect is `d_K + α • d_A` (`pairingDefect_batched`), and the target group
    is a vector space over `ZMod p`; then `line_subsingleton`. -/
theorem a3_atMostOne (params : ParamsVerifierKZG G₁ G₂) (KL KR AL AR : G₁)
    (h : ¬ (rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)) :
    {α : Fr p | batchedPairingCheck params α KL KR AL AR}.Subsingleton := by
  rw [rustPairingCheck_iff_defect, rustPairingCheck_iff_defect] at h
  intro a ha b hb
  simp only [Set.mem_ofPred_eq, batchedPairingCheck, rustPairingCheck_iff_defect,
    pairingDefect_batched] at ha hb
  exact line_subsingleton (K := ZMod p) _ _ h ha hb

end Pairing

end Midfall.Proofs.Rarity
