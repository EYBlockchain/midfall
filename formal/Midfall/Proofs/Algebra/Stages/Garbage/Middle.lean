import Midfall.Proofs.Algebra.Stages.Garbage.Late
import Midfall.Proofs.Algebra.Stages.Opening.PairStable
import Midfall.Proofs.Algebra.Stages.Transcript.Names
import Midfall.Proofs.Addresses
import Midfall.Proofs.Grouping.Opening

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Middle: nothing writes over a point before it is taken

## Purpose
The transcript leaves the points of the proof in their slots; the opening's last multiplication
reads them there, after other sections. This file shows that none of those sections writes one of
these slots, on any calldata. Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `midIx p`: the window of `data` that the sections in the middle write: from word 26 after
  `THETA_MPTR` (`X_N_MPTR`) to word 200, the last before `Q_EVAL_CPTR_MPTR`.

## Main statements
* `ptSlot_range`: a point of the proof is at word 10 or 14 after `THETA_MPTR`, or behind word 219.
* `mid_only_slots`: the sections in the middle write in the window only.
* `mid_slots`: **nothing writes over a point before it is taken.**

## Proof strategy
All positions are counted from `THETA_MPTR`, in words. The window has the Lagrange table (by
`LagrFits`), the named results, and the three tables of the opening. These fit because the planner
tested it (`PlanError.window`, through `Checked.opening_wf`). The points are outside: the two points
of the opening argument below the window, the commitments and limbs above, after the evaluations.

## Assumptions
As hypotheses: the plan is the planner's, `LagrFits` (`lagrFits_of_plan` proves it from the plan),
`QuotOk` (`QuotientOf.quotOk` proves it).

## Not covered
The accumulator's points: they are at words 18 to 25, below the window, but Garbage does not speak
of them.

## References
`Gen/MemoryMap.lean` (the positions); `Garbage/Late.lean` (what each builder writes).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Ir
open Midfall.Spec (GenInput)
open Midfall.Gen (Plan QuotientSection QuotientSizes ProofPoint g1Bytes)

variable {I : GenInput} {z : QuotientSizes} {p : Plan} {Q : QuotientSection}

/-! ### Two lists of statements -/

/-- The slots that two lists write, one after the other. -/
theorem slotsWL_append (a b : List ACode) (k : Slot) :
    slotsWL (a ++ b) k ↔ slotsWL a k ∨ slotsWL b k := by
  induction a with
  | nil => simp [slotsWL]
  | cons c a ih => simp [slotsWL, ih, or_assoc]

/-- The slots that a list of statements, one for each element, writes. -/
theorem slotsWL_map {α : Type} (f : α → ACode) (l : List α) (k : Slot) :
    slotsWL (l.map f) k ↔ ∃ a ∈ l, slotsW (f a) k := by
  induction l with
  | nil => simp [slotsWL]
  | cons a l ih => simp [slotsWL, ih]

/-- The slots that a list of pieces writes. -/
theorem slotsWL_flatMap {α : Type} (f : α → List ACode) (l : List α) (k : Slot) :
    slotsWL (l.flatMap f) k ↔ ∃ a ∈ l, slotsWL (f a) k := by
  induction l with
  | nil => simp [slotsWL]
  | cons a l ih => simp [slotsWL_append, ih]

/-! ### The window -/

/-- **The words of `data` that the sections between the transcript and the last multiplication
    write**: words 26 to 200 after `THETA_MPTR`. -/
def midIx (p : Plan) (i : ℕ) : Prop :=
  p.layout.userChallenges + 26 ≤ i ∧ i < p.layout.userChallenges + 201

/-- Sub-blocks 3 of the opening write in the window. -/
theorem evalSets_only (hw : p.opening.wf = true) : OnlyInL (midIx p) (evalSetsC p) := by
  obtain ⟨-, -, -, -, h5⟩ := (openingWf_iff _).mp hw
  have key : ∀ l : List (OpeningSet × ℕ), (∀ a ∈ l, p.opening.sets[a.2]? = some a.1) →
      OnlyInL (midIx p) (l.flatMap fun (S, s) => evalSetC p s S) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.flatMap_nil, OnlyInL]
    | cons a l ih =>
        intro h
        have ha := h a (List.mem_cons_self ..)
        have he : Only (midIx p) (p.opening.evalSetPC a.2 a.1) :=
          evalSet_only _ _ _ fun k hk => by
            have := evalOff_add_le _ ha (List.getElem?_eq_some_iff.mp ha).1
            rw [openIx_word]
            unfold midIx
            simp only [OpeningWord.entry]
            omega
        simp only [List.flatMap_cons, evalSetC, List.cons_append, List.nil_append, OnlyInL, OnlyIn,
          toACodeL_only, he, true_and]
        exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
  exact key _ fun a ha => List.mem_zipIdx_iff_getElem?.1 ha

/-- **The sections in the middle write in the window only**, but for the quotient's part, which is
    a hypothesis of `mid_slots` in this form. -/
theorem mid_only_slots (hw : p.opening.wf = true) (hL : LagrFits p) (hQ : QuotOk p Q) (s i : ℕ)
    (h : slotsWL (midC p Q s) (.mem "data" i)) : midIx p i := by
  obtain ⟨-, -, h3, h4, -⟩ := (openingWf_iff _).mp hw
  have hq : midIx p (slotIx p .quotientEval) := by
    rw [slotIx_word]; unfold midIx; simp only [Midfall.Gen.ThetaSlot.word]; omega
  have hl : OnlyInL (midIx p) (toACodeL (lagrangePC p.lagrange s)) := by
    refine (toACodeL_only _).2 (lagrange_only _ s fun e he => ?_)
    have h1 : ∀ e, p.lagrange.tab e = p.layout.userChallenges + 26 + e := fun e =>
      congrArg (· + e) (datIx_theta p 26)
    have h2 : datIx p (p.layout.window .qEvalCptr) = p.layout.userChallenges + 201 :=
      datIx_theta p 201
    unfold LagrFits at hL
    rw [h1, h2] at hL
    rw [h1]
    unfold midIx
    omega
  have hn : OnlyInL (midIx p) (toACodeL [linearizationPC p.lin]) := by
    have hx : dataIx p.lin.dataBase p.lin.quotMptr = p.layout.userChallenges + 33 :=
      slotIx_word p .quotient
    have := lin_only (S := midIx p) p.lin (by rw [hx]; unfold midIx; omega)
      (by rw [hx]; unfold midIx; omega)
    simp only [toACodeL, OnlyInL, and_true]
    exact this
  have hr : Only (midIx p) p.opening.rotationsPC := rotations_only _ fun k hk => by
    rw [openIx_word]; unfold midIx; simp only [OpeningWord.entry]; omega
  have hx : Only (midIx p) p.opening.x1PowersPC := x1Powers_only _ fun k hk => by
    rw [openIx_word]; unfold midIx; simp only [OpeningWord.entry]; omega
  have hf : Only (midIx p) (fEvalBodyPC p.fEval (s + 2)) := fEval_only _ _ (by
    rw [show dataIx p.fEval.dataA p.fEval.fEvalA = p.layout.userChallenges + 38 from
      slotIx_word p .fEval]
    unfold midIx; omega)
  have ho : OnlyInL (midIx p)
      (rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++ fEvalC p (s + 2)))) := by
    simp only [onlyInL_append, rotationsC, x1PowersC, fEvalC, OnlyInL, OnlyIn, toACodeL_only, hr,
      hx, hf, evalSets_only hw, and_self]
  unfold midC at h
  simp only [slotsWL_append] at h
  rcases h with ((h | h) | h) | h
  · exact hl.writes h
  · exact hQ.writes i h ▸ hq
  · exact hn.writes h
  · exact ho.writes (by simpa only [slotsWL_append] using h)

/-! ### The points -/

/-- **Where the points are**: `f_com` at word 10 after `THETA_MPTR`, `pi` at word 14, every
    commitment and limb from word 220 on, behind the evaluations. True of every plan. -/
theorem ptSlot_range {q : ProofPoint} (hq : q ∈ p.protocol.points) :
    (q = .fCom ∧ ptSlot p q = p.layout.userChallenges + 10) ∨
    (q = .pi ∧ ptSlot p q = p.layout.userChallenges + 14) ∨
    (q ≠ .fCom ∧ q ≠ .pi ∧ p.layout.userChallenges + 220 ≤ ptSlot p q) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, -⟩ := mapBases p.layout
  -- every address from the first commitment on is behind word 219
  have hge : ∀ a, p.layout.commsBase ≤ a → p.layout.userChallenges + 220 ≤ datIx p a := by
    intro a ha
    change _ ≤ (a - p.layout.challengeMptr) / 32
    omega
  rw [points_eq] at hq
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, lookupNames] at hq
  rcases hq with ⟨c, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨i, -, rfl⟩ |
    ⟨i, -, rfl⟩ | rfl | rfl
  · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
  · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
  · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
  · obtain ⟨i, -, ⟨j, -, rfl⟩ | rfl⟩ := mem_lookupComs hc
    · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
    · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
  · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
  · exact .inr (.inr ⟨by simp, by simp, hge _ (by omega)⟩)
  · exact .inl ⟨rfl, slotIx_word p .fCom⟩
  · exact .inr (.inl ⟨rfl, slotIx_word p .pi⟩)

/-- **Nothing writes over a point before it is taken.**

    In words: neither the code between the transcript and the last multiplication, nor (for `pi`)
    that multiplication's own sub-block, writes a slot of a point of the proof.

    Needs the table of the Lagrange block to be short (`hL`, which `lagrFits_of_plan` proves from
    the plan), and the quotient's code to write one word of `data` only (`hQ`, which
    `QuotientOf.quotOk` proves). Used by `opening_takes`, with `keepsL`. -/
theorem mid_slots (hp : Plan.of I z = .ok p) (hL : LagrFits p) (hQ : QuotOk p Q) (s s' : ℕ) :
    (∀ q ∈ p.protocol.points, ∀ j < 4,
      ¬ slotsWL (midC p Q s) (.mem "data" (ptSlot p q + j))) ∧
    ∀ j < 4, ¬ slotsWL (finalMsmC p s') (.mem "data" (ptSlot p .pi + j)) := by
  have hw := (checked_of_plan hp).opening_wf
  refine ⟨fun q hq j hj h => ?_, fun j hj h => ?_⟩
  · have hm := mid_only_slots hw hL hQ s _ h
    unfold midIx at hm
    rcases ptSlot_range hq with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ <;> omega
  · -- the last multiplication writes words 39 to 43
    have hf : Only (fun i => p.layout.userChallenges + 39 ≤ i)
        (p.opening.finalMsmPC s') := finalMsm_only _ _
      (fun j _ => by rw [openIx_word]; simp only [OpeningWord.entry]; omega)
      (by rw [openIx_word]; simp only [OpeningWord.entry]; omega)
    have hc : OnlyInL (fun i => p.layout.userChallenges + 39 ≤ i) (finalMsmC p s') := by
      simp only [finalMsmC, OnlyInL, OnlyIn, toACodeL_only, hf, and_self]
    have h1 := hc.writes h
    have h2 : ptSlot p .pi = p.layout.userChallenges + 14 := slotIx_word p .pi
    omega

end Midfall.Proofs.Algebra.Stages
