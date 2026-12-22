import Mathlib.Data.List.GetD
import Midfall.Proofs.Algebra.Stages.TranscriptCode

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Lists: lists of points and words in memory

## Purpose
The transcript section leaves lists in the region `data`: points of four words each, field elements
of one word each. This file has the lemmas for putting two lists behind each other and for "the code
that follows does not write there". Layer: algebra (SPEC §10), part 1.

## Main definitions
None: `PtsAt`, `WordsAt` and `LookupsAt` are in `Midfall.Proofs.Algebra.Stages.TranscriptCode`.

## Main statements
* `PtsAt.append`, `WordsAt.append`: two lists behind each other are the concatenation.
* `LookupsAt.cons`: one lookup in front of others.
* `PtsAt.keep`, `WordsAt.keep`, `LookupsAt.keep`: what a later part does not write stays.

## Proof strategy
Arithmetic on positions.

## Assumptions
None.

## Not covered
Where the lists are: `Transcript/Parts.lean`.

## References
docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir

variable {G : Type} [One G] {g1 : G1Codec G} {σ σ' : Store}

/-- Two lists of points behind each other. -/
theorem PtsAt.append {i : ℕ} {l l' : List G} (h : PtsAt g1 i l σ)
    (h' : PtsAt g1 (i + 4 * l.length) l' σ) : PtsAt g1 i (l ++ l') σ := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hl : k < l.length
  · rw [List.getD_append _ _ _ _ hl]
    exact h k hl
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have := h' (k - l.length) (by omega)
    rwa [show i + 4 * l.length + 4 * (k - l.length) = i + 4 * k by omega] at this

/-- Two lists of field elements behind each other. -/
theorem WordsAt.append {i : ℕ} {l l' : List (Fr r)} (h : WordsAt i l σ)
    (h' : WordsAt (i + l.length) l' σ) : WordsAt i (l ++ l') σ := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hl : k < l.length
  · rw [List.getD_append _ _ _ _ hl]
    exact h k hl
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have := h' (k - l.length) (by omega)
    rwa [show i + l.length + (k - l.length) = i + k by omega] at this

/-- One field element. -/
theorem WordsAt.one {i : ℕ} {a : Fr r} (h : σ (.mem "data" i) = wd a) : WordsAt i [a] σ := by
  intro k hk
  have hk : k = 0 := by simpa using hk
  subst hk
  exact h

/-- One field element in front of others. -/
theorem WordsAt.cons {i : ℕ} {a : Fr r} {l : List (Fr r)} (h : σ (.mem "data" i) = wd a)
    (h' : WordsAt (i + 1) l σ) : WordsAt i (a :: l) σ := (WordsAt.one h).append h'

omit [One G] in
/-- One point stays when its four words do. -/
theorem RepPt.keep {reg : RegionName} {i : ℕ} {Q : G} (h : RepPt g1 reg i Q σ)
    (hk : ∀ j < 4, σ' (.mem reg (i + j)) = σ (.mem reg (i + j))) : RepPt g1 reg i Q σ' :=
  fun j hj => (hk j hj).trans (h j hj)

/-- A list of `n` points stays when its `4 n` words do. -/
theorem PtsAt.keep {i : ℕ} {l : List G} (h : PtsAt g1 i l σ)
    (hk : ∀ j < 4 * l.length, σ' (.mem "data" (i + j)) = σ (.mem "data" (i + j))) :
    PtsAt g1 i l σ' :=
  fun k hl => (h k hl).keep fun j hj => by rw [Nat.add_assoc]; exact hk _ (by omega)

/-- A list of field elements stays when its words do. -/
theorem WordsAt.keep {i : ℕ} {l : List (Fr r)} (h : WordsAt i l σ)
    (hk : ∀ j < l.length, σ' (.mem "data" (i + j)) = σ (.mem "data" (i + j))) : WordsAt i l σ' :=
  fun k hl => (hk k hl).trans (h k hl)

/-- The helpers up to and with lookup `i` are not more than all helpers. -/
theorem take_sum_le (ns : List ℕ) (i : ℕ) (hi : i < ns.length) :
    (ns.take i).sum + ns.getD i 0 ≤ ns.sum := by
  induction ns generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
      omega

/-- The points of the lookups stay when the words of the helpers and of the running sums do. -/
theorem LookupsAt.keep {h z : ℕ} {ns : List ℕ} {l : List G} (hl : LookupsAt g1 h z ns l σ)
    (h1 : ∀ j < 4 * ns.sum, σ' (.mem "data" (h + j)) = σ (.mem "data" (h + j)))
    (h2 : ∀ j < 4 * ns.length, σ' (.mem "data" (z + j)) = σ (.mem "data" (z + j))) :
    LookupsAt g1 h z ns l σ' := by
  intro i hi
  have hs := take_sum_le ns i hi
  obtain ⟨a, b⟩ := hl i hi
  exact ⟨fun j hj => (a j hj).keep fun q hq => by rw [Nat.add_assoc]; exact h1 _ (by omega),
    b.keep fun q hq => by rw [Nat.add_assoc]; exact h2 _ (by omega)⟩

/-- **One lookup in front of others**: its helpers from word `h` on, its running sum at word `z`. In
    the list it comes first; in memory the other lookups' helpers are behind its helpers, and their
    running sums behind its running sum. -/
theorem LookupsAt.cons {h z n : ℕ} {ns : List ℕ} {hs l : List G} {Z : G} (hn : hs.length = n)
    (h1 : PtsAt g1 h hs σ) (h2 : RepPt g1 "data" z Z σ)
    (h3 : LookupsAt g1 (h + 4 * n) (z + 4) ns l σ) :
    LookupsAt g1 h z (n :: ns) (hs ++ Z :: l) σ := by
  subst hn
  intro i hi
  cases i with
  | zero =>
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj : j < hs.length := hj
      rw [show ((hs.length :: ns).take 0).sum + j = j by simp,
        show ((hs.length :: ns).take 0).sum + 0 + j = j by simp, List.getD_append _ _ _ _ hj]
      exact h1 j hj
    · rw [show ((hs.length :: ns).take (0 + 1)).sum + 0 = hs.length by simp,
        List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      exact h2
  | succ i =>
    obtain ⟨a, b⟩ := h3 i (by simpa using hi)
    have e : ∀ m, ((hs.length :: ns).take (m + 1)).sum = hs.length + (ns.take m).sum := by simp
    refine ⟨fun j hj => ?_, ?_⟩
    · have := a j hj
      rw [e, List.getD_append_right _ _ _ _ (by omega),
        show hs.length + (ns.take i).sum + (i + 1) + j - hs.length = (ns.take i).sum + i + j + 1 by
          omega, List.getD_cons_succ,
        show h + 4 * (hs.length + (ns.take i).sum + j) =
          h + 4 * hs.length + 4 * ((ns.take i).sum + j) by omega]
      exact this
    · rw [e, List.getD_append_right _ _ _ _ (by omega),
        show hs.length + (ns.take (i + 1)).sum + (i + 1) - hs.length =
          (ns.take (i + 1)).sum + i + 1 by omega, List.getD_cons_succ,
        show z + 4 * (i + 1) = z + 4 + 4 * i by omega]
      exact b

end Midfall.Proofs.Algebra.Stages
