import MidfallSecurity.Opening.Code.Base
import Midfall.Proofs.Grouping.Rename
import Midfall.Proofs.Planned

/-!
# Opening.Code.Grouping: code lemma 1, what `constructIntermediateSets` returns

* What this file is: chapter E §5, code lemma 1. The main package's `Proofs/Grouping` describes
  the result of `constructIntermediateSets` (`Reference/Exec/Kzg/Utils.lean`) for any comparison
  of commitments that is the equality of a key on the queries at hand (`grouping_ok`,
  `grouping_err`, `IsGrouping`). Here the key of the verifier's comparison `kzgCommitBeq` is
  `comKey` (the slot of a one-piece commitment, the points and scalars of a linear one), so a run
  of the grouping that succeeds has distinct names and returns an `IsGrouping`.
* Where it sits: imports `Opening/Code/Base` and `Proofs/Grouping/Rename`; used by `Opening/Guard`.
* Status (2026-12-27, wave 2): everything here is proved.
* What it does not do: the dummy-query pass (`dummyQueries = false`, SPEC S12).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The key of the verifier's comparison** `kzgCommitBeq`: the allocation slot of a one-piece
    commitment, the points and scalars of a linear one (labels ignored, as in Rust). -/
def comKey : CommitmentReference (Fr p) G₁ → CommitSlot ⊕ (List G₁ × List (Fr p))
  | .onePiece s _ => .inl s
  | .linear pts ss _ => .inr (pts.toList, ss.toList)

omit [Fact (Nat.Prime p)] in
/-- **An element-wise test on two lists of one length is their equality**, when the test on a pair
    is the equality of its two sides. Proof: induction on the lists. -/
theorem all_zip_iff {α : Type} {c : α × α → Bool} (hc : ∀ x y, c (x, y) = true ↔ x = y) :
    ∀ l₁ l₂ : List α, l₁.length = l₂.length → ((l₁.zip l₂).all c = true ↔ l₁ = l₂)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, hc,
      all_zip_iff hc l₁ l₂ (by simpa using h), List.cons.injEq]

open Classical in
/-- **`kzgCommitBeq` is the equality of `comKey`.** Proof: by cases; for two linear combinations,
    a size test and two element-wise tests are list equality (`all_zip_iff`). -/
theorem kzgCommitBeq_eq_decide (a b : CommitmentReference (Fr p) G₁) :
    kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a b = decide (comKey a = comKey b) := by
  cases a with
  | onePiece s _ =>
    cases b with
    | onePiece t _ =>
      show (s == t) = decide (Sum.inl s = Sum.inl t)
      rw [Bool.eq_iff_iff, beq_iff_eq]
      simp
    | linear _ _ _ => exact (decide_eq_false Sum.inl_ne_inr).symm
  | linear ps ss ls =>
    cases b with
    | onePiece t _ => exact (decide_eq_false Sum.inr_ne_inl).symm
    | linear ps' ss' ls' =>
      have h1 : ∀ x y : G₁, decideBool (P.decEqG₁ x y) = true ↔ x = y :=
        fun x y => decideBool_iff _
      have h2 : ∀ x y : Fr p, (x == y) = true ↔ x = y := fun x y => beq_iff_eq
      rw [Bool.eq_iff_iff]
      simp only [kzgCommitBeq, comKey, Sum.inr.injEq, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨hp, hs⟩, hp'⟩, hs'⟩
        exact ⟨(all_zip_iff (fun x y => h1 x y) _ _ (by simpa using hp)).mp hp',
          (all_zip_iff (fun x y => h2 x y) _ _ (by simpa using hs)).mp hs'⟩
      · rintro ⟨hp, hs⟩
        have hp0 : ps.size = ps'.size := by simpa using congrArg List.length hp
        have hs0 : ss.size = ss'.size := by simpa using congrArg List.length hs
        exact ⟨⟨⟨hp0, hs0⟩, (all_zip_iff (fun x y => h1 x y) _ _ (by simpa using hp0)).mpr hp⟩,
          (all_zip_iff (fun x y => h2 x y) _ _ (by simpa using hs0)).mpr hs⟩

open Classical in
/-- **Code lemma 1 (grouping).**

    * In words: if the verifier's grouping of the queries succeeds with `(cm, ps)`, then no
      commitment is queried twice at a point (the names are distinct) and `(cm, ps)` is the
      grouping of the names (`IsGrouping`: one entry per commitment key, each with the set of its
      points and its evaluations at the positions of the points, and the point sets).
    * Hypotheses: `h`, the run of `constructIntermediateSets` with `kzgCommitBeq`.
    * Does not say: anything about the order of the sets after `buildQ` (`setOrder`).
    * Proof: `kzgCommitBeq_eq_decide`; `grouping_err` excludes repeated names, `grouping_ok` gives
      the result, which is `(cm, ps)` because the function is deterministic. -/
theorem grouping_sound (queries : Array (VerifierQuery (Fr p) G₁))
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries = .ok (cm, ps)) :
    (Midfall.Proofs.Grouping.names comKey queries.toList).Nodup ∧
      Midfall.Proofs.Grouping.IsGrouping comKey queries.toList cm ps := by
  -- The comparison is the equality of the key; then the two cases of `pass1_spec`.
  have hkey : ∀ a ∈ queries.toList, ∀ b ∈ queries.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment b.commitment =
        decide (comKey a.commitment = comKey b.commitment) :=
    fun a _ b _ => kzgCommitBeq_eq_decide _ _
  by_cases hn : (Midfall.Proofs.Grouping.names comKey queries.toList).Nodup
  · obtain ⟨cm', ps', h', hG⟩ := Midfall.Proofs.Grouping.grouping_ok hkey hn
    rw [h] at h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h')
    exact ⟨hn, hG⟩
  · obtain ⟨e, he⟩ := Midfall.Proofs.Grouping.grouping_err hkey hn
    rw [h] at he
    cases he

end Midfall.Security.Opening
