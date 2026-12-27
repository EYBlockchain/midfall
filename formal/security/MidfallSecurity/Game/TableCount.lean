import MidfallSecurity.Core.Count
import Midfall.Reference.Common.Codec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Game.TableCount: counting answer tables with one coordinate pinned

## What this file is
Four counting facts about the finite answer tables `a : Fin T → H256` of the lazy oracle in
`Game/Experiment.lean`, and one about the digest type itself. They are the arithmetic half of the
two error terms of T4 (`card_badHit_le`, `card_coll_le`): an event that pins coordinate `t` of the
table to at most `c` values, once the other coordinates are fixed, holds on at most
`c · 2^(256 (T-1))` tables.

## What it is for
`Game/Experiment.lean` proves the two counts by exhibiting, for each fresh index `t`, a fibre
bound (`card_table_fibre_le`), then a union over `t` (`card_exists_fin_le`) and over the secret
(`card_pair_le`).

## Where it sits
Imports `Core/Count.lean`, `Midfall.Reference.Common.Codec` (for `H256`) and Mathlib. Imported by
`Game/Experiment.lean`. Nothing here mentions the protocol or the adversary.

## The main declarations
`card_H256`, `card_table_fibre_le`, `card_pair_le`, `card_exists_fin_le`,
`sum_fin_two_mul_add_one`.

## How to read it
`Function.update a t x` is the table `a` with coordinate `t` replaced by `x`. A fibre bound is a
statement "for every `a`, at most `c` values `x` make `p (update a t x)` true"; it says that `p`
pins coordinate `t` once the others are fixed.

## What it does not do
No probability: a count divided by `2^(256 T)` is the probability, and that division is left to
the reader of T4.
-/

set_option autoImplicit false

namespace Midfall.Security.Game

open Midfall

/-- **There are `2^256` digests.**
    * In words: `H256 = BitVec 256` has `2^256` elements.
    * Hypotheses: none.
    * Does not say: anything about the hash.
    * Proof: `BitVec 256` is equivalent to `Fin (2^256)`: the `Fintype` instance is the one of
      `FinEnum (BitVec n)`, whose equivalence `FinEnum.equiv` lands in `Fin (FinEnum.card _)`,
      and `FinEnum.card_bitVec` computes that card. -/
theorem card_H256 : Fintype.card H256 = 2 ^ 256 := by
  rw [Fintype.card_congr (FinEnum.equiv (α := H256)), Fintype.card_fin, FinEnum.card_bitVec]

/-- **All coordinates but one.** There are `T - 1` indices of `Fin T` other than `t`. Used by
    `card_table_fibre_le` to count the tables restricted to the other coordinates. -/
private theorem card_subtype_ne_fin {T : ℕ} (t : Fin T) :
    Fintype.card {j : Fin T // j ≠ t} = T - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- **One pinned coordinate costs a factor `2^256`.**
    * In words: if, for every table `a`, at most `c` values `x` make `p (update a t x)` true,
      then at most `c · 2^(256 (T-1))` tables satisfy `p`.
    * Hypotheses: `h`, the fibre bound at coordinate `t`.
    * Does not say: anything when the fibre bound fails for some `a`.
    * Proof: send each table `a` to its restriction to the other coordinates,
      `fun j : {j // j ≠ t} => a j`. A fibre of that map, through a table `a₀`, injects by
      `a ↦ a t` into the values `x` with `p (update a₀ t x)`, so it has at most `c` elements
      (`Finset.card_le_mul_card_image`); the image lies among the `(2^256)^(T-1)` functions
      on the other `T - 1` coordinates. -/
theorem card_table_fibre_le {T : ℕ} (t : Fin T) (p : (Fin T → H256) → Prop) [DecidablePred p]
    (c : ℕ)
    (h : ∀ a : Fin T → H256,
      (Finset.univ.filter (fun x : H256 => p (Function.update a t x))).card ≤ c) :
    (Finset.univ.filter p).card ≤ c * 2 ^ (256 * (T - 1)) := by
  -- 1. Let `f a` be the restriction of `a` to the coordinates `j ≠ t`. By
  --    `Finset.card_le_mul_card_image`, the count is at most `c` times the size of the image of
  --    `f`, once every fibre of `f` over a point of the image has at most `c` elements.
  -- 2. Fibre bound: a point of the image is `f a₀` for some table `a₀`. A table `a` in its fibre
  --    agrees with `a₀` off `t`, so `a = update a₀ t (a t)`; hence `a ↦ a t` maps the fibre into
  --    the values `x` with `p (update a₀ t x)`, and it is injective there (two tables of the
  --    fibre with the same coordinate `t` agree everywhere). The hypothesis `h a₀` bounds that set
  --    by `c` (`Finset.card_le_card_of_injOn`).
  -- 3. The image has at most as many elements as the function type `{j // j ≠ t} → H256`, which
  --    has `(2^256)^(T-1) = 2^(256 (T-1))` (`Fintype.card_fun`, `card_H256`,
  --    `card_subtype_ne_fin`).
  classical
  let f : (Fin T → H256) → ({j : Fin T // j ≠ t} → H256) := fun a j => a j
  refine (Finset.card_le_mul_card_image (f := f) _ c ?_).trans ?_
  · -- 2.
    intro g hg
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hg
    refine (Finset.card_le_card_of_injOn (fun a => a t) ?_ ?_).trans (h a₀)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hrebuild : Function.update a₀ t (a t) = a := by
        funext j
        by_cases hj : j = t
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          exact (congrFun ha.2 ⟨j, hj⟩).symm
      rw [hrebuild]
      exact ha.1
    · intro a ha a' ha' hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      funext j
      by_cases hj : j = t
      · subst hj; exact hx
      · exact (congrFun ha.2 ⟨j, hj⟩).trans (congrFun ha'.2 ⟨j, hj⟩).symm
  · -- 3.
    refine Nat.mul_le_mul_left c ((Finset.card_le_univ _).trans (le_of_eq ?_))
    rw [Fintype.card_fun, card_H256, card_subtype_ne_fin, ← pow_mul]

/-- **A count per secret gives a count over pairs.**
    * In words: if for every secret `τ` at most `c` tables satisfy `p τ`, then at most `|F| · c`
      pairs `(τ, a)` satisfy `p`.
    * Hypotheses: `h`, the bound per secret.
    * Does not say: anything about the distribution of `τ`.
    * Proof: `Finset.card_eq_sum_card_fiberwise` along `Prod.fst`; each fibre injects into the
      tables satisfying `p τ`. -/
theorem card_pair_le {F : Type} [Fintype F] {T : ℕ} (p : F → (Fin T → H256) → Prop)
    [DecidablePred (fun ω : F × (Fin T → H256) => p ω.1 ω.2)] [∀ τ, DecidablePred (p τ)]
    (c : ℕ) (h : ∀ τ, (Finset.univ.filter (p τ)).card ≤ c) :
    (Finset.univ.filter (fun ω : F × (Fin T → H256) => p ω.1 ω.2)).card
      ≤ Fintype.card F * c := by
  -- 1. Fibre the pairs by their secret (`Prod.fst`) over all of `F`
  --    (`Finset.card_le_mul_card_image_of_maps_to`): the count is at most `c · |F|` once every
  --    fibre has at most `c` elements.
  -- 2. The fibre over `τ` injects by `Prod.snd` into the tables satisfying `p τ`, of which there
  --    are at most `c` (`h τ`).
  classical
  refine (Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) c ?_).trans (le_of_eq ?_)
  · -- 2.
    intro τ _
    refine (Finset.card_le_card_of_injOn Prod.snd ?_ ?_).trans (h τ)
    · intro ω hω
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      obtain ⟨hp, rfl⟩ := hω
      exact hp
    · intro ω hω ω' hω' he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω hω'
      exact Prod.ext (hω.2.trans hω'.2.symm) he
  · rw [Finset.card_univ, Nat.mul_comm]

/-- **The union bound over a coordinate index.**
    * In words: the tables for which some index `t` satisfies `p t` are at most the sum over `t`
      of the tables satisfying `p t`.
    * Hypotheses: none.
    * Does not say: that the events are disjoint.
    * Proof: the filter is contained in `univ.biUnion (fun t => univ.filter (p t))`
      (a witness `t` puts `a` in the `t`-th set); `Finset.card_biUnion_le`. -/
theorem card_exists_fin_le {α : Type} [Fintype α] [DecidableEq α] {T : ℕ} (p : Fin T → α → Prop)
    [∀ t, DecidablePred (p t)] [DecidablePred (fun a => ∃ t, p t a)] :
    (Finset.univ.filter (fun a => ∃ t, p t a)).card
      ≤ ∑ t : Fin T, (Finset.univ.filter (p t)).card := by
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro a ha
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp ha).2
  exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

/-- **The sum of the odd numbers below `2T` is `T²`.**
    * In words: `Σ_{t < T} (2t + 1) = T · T`; the chain-collision term charges coordinate `t` at
      most `2t + 1` values (`t` earlier answers, `t` earlier queries, the value `init`).
    * Hypotheses: none.
    * Does not say: anything else.
    * Proof: `Fin.sum_univ_eq_sum_range`, then induction on `T`. -/
theorem sum_fin_two_mul_add_one (T : ℕ) : ∑ t : Fin T, (2 * (t : ℕ) + 1) = T * T := by
  -- Pass to a sum over `range T`, then induct on `T`: the step adds `2T + 1`, and
  -- `T·T + (2T + 1) = (T+1)(T+1)`.
  rw [Fin.sum_univ_eq_sum_range (fun t => 2 * t + 1) T]
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

end Midfall.Security.Game
