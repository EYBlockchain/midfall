import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Lowering.Assemble
import Midfall.Proofs.Coverage.Sections.Acc

/-!
# Midfall.Proofs.Coverage.Sections.Acc.OfPlan: the accumulator's facts hold for a plan

## Purpose
`acc_ok` assumes `AccFacts` of the plan's accumulator record. Here they are proved for the
records the planner makes, if no scalar for a fixed base follows the accumulator. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `AccLimbs p`: the accumulator's encoding, if there is one, has 7 limbs for a coordinate.

## Main statements
* `AccLimbs.of_ok`: **every plan that `Plan.of` returns has it**: the planner tests it.
* `AccFacts.of_plan`: **the facts hold for a plan.**

## Proof strategy
The addresses are the same expressions in the record and in the memory map (`rfl`). The scratch
starts at `max SELECTOR_ACC_MPTR 0x7000`; both are multiples of 32, the first when the regions are
in order (`MainMap.ok`). Its end is in the list whose maximum is the end of generated memory
(`LayoutPlan.traceMptr`), with one pair when there is an accumulator without tail.

## Assumptions
None (kernel axioms only).

## Not covered
Plans with a tail (`p.accTail ≠ 0`), which `Plan.build` refuses (PLAN §3, decision 81).

## References
`docs/COVERAGE.md` §3; `Midfall/Gen/Plan/Blocks.lean` (`Plan.acc`), Rust
`layout/memory.rs:821-826` (the scratch) and `:836-863` (the end of memory).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec Midfall.Proofs.Lowering

/-- **The accumulator's coordinates have 7 limbs**, if the plan has an accumulator. The planner
    refuses any other number (`AccSupported`). -/
def AccLimbs (p : Plan) : Prop := ∀ e ∈ p.input.config.accumulator, e.numLimbs = 7

/-- **A plan that was made has it**: `checkInput` tests `AccSupported`, whose first part this is. -/
theorem AccLimbs.of_ok {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Plan.of I q = .ok p) :
    AccLimbs p := by
  -- Strategy: walk back through the two `do` blocks; were the test of the encoding to fail,
  -- `checkInput` would end in an error whatever the tests before it say.
  have hc : p.input = I ∧ checkInput I = .ok () := by
    simp only [Plan.of, bind, Except.bind] at h
    split at h
    · cases h
    · next P hP =>
      split at h
      · cases h
      · cases h
        refine ⟨rfl, ?_⟩
        simp only [ProtocolPlan.of, bind, Except.bind] at hP
        split at hP
        · cases hP
        · next u hu => exact hu
  obtain ⟨rfl, hc⟩ := hc
  intro e he
  by_contra hne
  have hn : ¬ ∀ enc ∈ p.input.config.accumulator, AccSupported enc p.input.ni
      p.input.vk.fixedCommitments.size p.input.vk.permutation.commitments.size :=
    fun hall => hne (hall e he).1
  simp only [checkInput, hn, not_false_eq_true, ite_true, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at hc
  repeat' split at hc
  all_goals cases hc

/-- **The facts of the accumulator hold for a plan.**
    * `hm`: the regions of memory do not overlap (`QuotientOf.map_ok`).
    * `hl`: the coordinates have 7 limbs (`AccLimbs.of_ok`).
    * `ht`: no scalar for a fixed base follows the accumulator; `Plan.build` refuses the others. -/
theorem AccFacts.of_plan (p : Plan) (hm : p.layout.mainMap.ok = true) (hl : AccLimbs p)
    (ht : p.accTail = 0) {A : AccPlan} (hA : p.acc = some A) : AccFacts p.layout.mainMap A := by
  simp only [Plan.acc, Option.map_eq_some_iff] at hA
  obtain ⟨e, he, rfl⟩ := hA
  have hal : p.layout.selectorAccMptr % 32 = 0 := ((MainMap.ok_iff _).mp hm).2.2.2.2.2.1
  have hterms : p.layout.accMsmTerms = 1 := by
    show (if p.input.config.accumulator.isSome then p.accTail + 1 else 0) = 1
    simp [he, ht]
  have htop : max p.layout.selectorAccMptr 0x7000 + msmPairBytes * p.layout.accMsmTerms ≤
      p.layout.traceMptr :=
    (roundUp_max (by iterate 20 apply List.mem_cons_of_mem
                     exact List.mem_cons_self)).1
  rw [hterms] at htop
  have b1 : p.layout.selectorAccMptr = p.layout.challengeMptr + 32 * p.layout.userChallenges +
      32 * 220 + 32 * p.layout.numEvals + 128 * p.layout.commitmentG1s := rfl
  exact
    { noTail := by simp [Plan.accBases, ht]
      vk := rfl
      ch := rfl
      inv := rfl
      scratch := by
        show p.layout.selectorAccMptr ≤ max p.layout.selectorAccMptr 0x7000 ∧
          (max p.layout.selectorAccMptr 0x7000 - p.layout.selectorAccMptr) % 32 = 0 ∧
          max p.layout.selectorAccMptr 0x7000 + 0xa0 ≤ p.layout.traceMptr
        simp only [msmPairBytes, g1Bytes] at htop
        omega
      theta := by
        show p.layout.challengeMptr ≤ p.layout.thetaMptr ∧
          (p.layout.thetaMptr - p.layout.challengeMptr) % 32 = 0 ∧
          p.layout.thetaMptr + 32 * 26 ≤ p.layout.selectorAccMptr
        rw [b1]
        simp only [LayoutPlan.thetaMptr]
        omega
      limbs := by
        show e.numLimbs + 3 < 2 ^ 256
        rw [hl e (by simp [he])]; decide }

end Midfall.Proofs.Coverage
