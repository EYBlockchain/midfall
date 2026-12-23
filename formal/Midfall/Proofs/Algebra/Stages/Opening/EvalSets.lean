import Midfall.Proofs.Algebra.Stages.Opening.EvalLoop

/-!
# Midfall.Proofs.Algebra.Stages.Opening.EvalSets: the batched evaluations of all point sets

## Purpose
Sub-blocks 3 of the opening section, one after the other, and where the windows of the section are.
Layer: algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `SetsInv`: the state after the first `m` sets.

## Main statements
* `evalAt_word`: an evaluation is before the window of the sums or after the last window.
* `not_evalSetW`: what a sub-block does not write.
* `evalSets_refines`: **the sub-blocks 3 write the batched evaluations of all sets.**

## Proof strategy
Induction on the number of sets with `SetsInv`. One set is EvalRow.lean or EvalLoop.lean. The rest
is that its stores do not touch what is still read: the powers (word 80 on, at most 65), the
evaluations (word 32, or 220 and after), and the sums of the sets before (word 145 on, at most 56).

## Assumptions
`OpenShape.wf`.

## Not covered
The bytes behind the slots: the certified check.

## References
`Midfall/Ir/Blocks/Opening/Plan.lean` (`OpeningWord.entry`, `OpeningSchedule.wf`); Rust
`proofs/solidity-verifier/src/lowering/layout/mod.rs:489-588`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet comRef evalRef)

/-! ### Where the windows are -/

/-- **An evaluation is before the window of the sums, or after the last window**: the linearized
    polynomial's is a named word, those of the proof start 220 words after `THETA_MPTR`. -/
theorem evalAt_word (p : Plan) (c : Option CommitSlot) (rot : ℤ) :
    dataIx p.opening.challengeMptr (p.opening.evalAt (evalRef p.addresses p.protocol c rot)) =
        p.layout.userChallenges + 32 ∨
      p.layout.userChallenges + 220 ≤
        dataIx p.opening.challengeMptr
          (p.opening.evalAt (evalRef p.addresses p.protocol c rot)) := by
  cases c with
  | none => exact .inl (openIx_word p .quotientEval)
  | some s =>
      refine .inr ?_
      change _ ≤ (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 + 32 * _ -
        p.layout.challengeMptr) / 32
      omega

/-- **A word of `data` outside a set's part of the window is not written by its sub-block.** -/
theorem not_evalSetW {p : Plan} {s i : ℕ} {T : OpeningSet}
    (h : i < p.opening.ix .qEvalSet + p.opening.evalOff s ∨
      p.opening.ix .qEvalSet + p.opening.evalOff s + T.rots.length ≤ i) :
    ¬ evalSetW p s T (.mem .data i) := by
  rintro (⟨j, hj, he⟩ | ⟨-, j, -, he⟩)
  · have := (Slot.mem.inj he).2; omega
  · exact evalTab_ne_data s (Slot.mem.inj he).1.symm

/-! ### All sets -/

section
variable {G : Type}

/-- **The state after the first `m` sets**: the powers and the evaluations are unchanged, the sums
    of these sets are written, and nothing else has changed since `σ`. -/
def SetsInv (p : Plan) (a : Reads (Fr r) G × Quot (Fr r)) (V : Vars) (σ : Store) (m : ℕ)
    (V' : Vars) (τ : Store) : Prop :=
  V' = V ∧ RepEvalsIn p a τ ∧
    (∀ s < m, ∀ S, p.sets[s]? = some S → RepSetEval p s (setEvalT p a.1 a.2 S) τ) ∧
    SameOut (evalSetsW p) σ τ

/-- **The batched evaluations of all point sets.**

    Reading: from the powers of `x1` and the evaluations, the sub-blocks 3 write, set after set, the
    batched evaluations of every point set from `Q_EVAL_SET_MPTR` on, and nothing else except the
    tables of the loop forms. They never reject. -/
theorem evalSets_refines {Pc : Precompiles} (C : Ctx) (env : ExecEnv) (p : Plan)
    (hs : OpenShape p) :
    RefinesIn (evalSetsW p) (RepEvalsIn p)
      (fun a : Reads (Fr r) G × Quot (Fr r) => RepSetEvals p a.1 a.2)
      some (semL C env (Oracle.ordinary Pc) (evalSetsC p)) := by
  intro a V σ hV ha
  obtain ⟨-, hx65, h56⟩ := hs.windows
  have hlen : p.opening.sets.length = p.sets.length := by rw [sched_sets, List.length_map]
  have hcode : evalSetsC p = (List.range p.opening.sets.length).flatMap fun s =>
      evalSetC p s (p.opening.sets.getD s ⟨[], []⟩) := by
    unfold evalSetsC
    have := zipIdx_map_range id ⟨[], []⟩ p.opening.sets
    rw [List.map_id] at this
    rw [this, List.flatMap_map]
    rfl
  obtain ⟨V', τ, e, rfl, -, h₁, h₂⟩ := semL_up (C := C) (env := env) (ω := Oracle.ordinary Pc)
    (fun s => evalSetC p s (p.opening.sets.getD s ⟨[], []⟩)) (SetsInv p a V σ)
    p.opening.sets.length (fun s hsl V' τ ⟨hV', ha', hw, hf⟩ => by
      subst hV'
      have hS : p.sets[s]? = some p.sets[s] := List.getElem?_eq_getElem (hlen ▸ hsl)
      have hT : p.opening.sets[s]? = some (p.opening.sets.getD s ⟨[], []⟩) := by
        rw [getD_lt _ _ hsl]; exact List.getElem?_eq_getElem hsl
      generalize p.opening.sets.getD s ⟨[], []⟩ = T at hT ⊢
      -- one set, in the form that is printed
      have hstep : RefinesIn (evalSetW p s T) (RepEvalsIn p) (RepSetEval p s)
          (fun a : Reads (Fr r) G × Quot (Fr r) => some (setEvalT p a.1 a.2 p.sets[s]))
          (semL C env (Oracle.ordinary Pc) (evalSetC p s T)) := by
        cases hr : T.rolled
        · exact evalSet_unrolled_refines C env p hs s _ T hS hT hr
        · exact evalSet_rolled_refines C env p hs s _ T hS hT hr
      obtain ⟨_, τ', e', ⟨hV'', hb⟩, hf'⟩ := hstep a V' τ hV ha'
      rw [hV''] at e'
      have hin : p.opening.evalOff s + T.rots.length ≤ 56 := (evalOff_add_le _ hT hsl).trans h56
      have hq := openIx_word p .qEvalSet
      simp only [OpeningWord.entry] at hq
      refine ⟨V', τ', e', rfl, ⟨fun i hi => ?_, fun S hS c hc rot hrot => ?_⟩, fun t ht S hS' => ?_,
        fun k hk => (hf' k fun h => hk ⟨s, T, hT, h⟩).trans (hf k hk)⟩
      · -- the powers are before the window
        have := openIx_word p .x1Powers
        simp only [OpeningWord.entry] at this
        rw [hf' _ (not_evalSetW (.inl (by omega)))]
        exact ha'.1 i hi
      · -- the evaluations are before it or after it
        rw [hf' _ (not_evalSetW (by rcases evalAt_word p c rot with h | h <;> omega))]
        exact ha'.2 S hS c hc rot hrot
      · by_cases hts : t = s
        · subst hts
          rw [hS] at hS'
          obtain rfl := Option.some.inj hS'
          exact hb
        · -- the sums of the sets before are before this set's
          have hT' : p.opening.sets[t]? = some (schedSet p S) := by
            rw [sched_sets, List.getElem?_map, hS']; rfl
          have := evalOff_add_le p.opening hT' (show t < s by omega)
          intro k hk
          have hk' : k < (schedSet p S).rots.length := by
            rw [(setEvalT_getD p a.1 a.2 S).1] at hk; exact hk
          rw [hf' _ (not_evalSetW (.inl (by omega)))]
          exact hw t (by omega) S hS' k hk)
    V σ ⟨rfl, ha, fun s hs => absurd hs (by omega), fun _ _ => rfl⟩
  refine ⟨_, τ, by rw [hcode]; exact e, ⟨rfl, fun s S hS => h₁ s ?_ S hS⟩, h₂⟩
  rw [hlen]
  exact (List.getElem?_eq_some_iff.mp hS).1

end

end Midfall.Proofs.Algebra.Stages
