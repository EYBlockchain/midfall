import Midfall.Proofs.Coverage.Sections.Common
import Midfall.Proofs.Coverage.Sections.OfBuild

/-!
# Midfall.Proofs.Coverage.Sections.HelperTable: the circuit's own helpers are in the table

## Purpose
A section's triple needs that the helpers it calls have their signatures in the table of the block.
`helpers_lookup` says so for the helpers that every contract has. This file says it for the
accumulator's and for the quotient's, which depend on the circuit. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `acc_lookup`: the accumulator's helpers.
* `quot_lookup`, `BuildOf.qHelpers`: the quotient's helpers, for every built plan.

## Proof strategy
There are few cases: no accumulator or one of two kinds, and each of three helpers printed or not.
In each case the names in the table are fixed, so the lookup is computed.

## Assumptions
None.

## Not covered
That a section calls no other helper: that is in its triple.

## References
`Midfall/Gen/Main.lean` (`helperParts`, `parts`), `Midfall/Gen/Plan/Quotient/Parts.lean`
(`helpersOf`); `Midfall/Proofs/Coverage/Main.lean` (`sectionsOk_plan`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen Midfall.Spec

/-- **The accumulator's helpers have their signatures in the block's table**: the decoders, and the
    validator when there is an accumulator. The hypothesis of `acc_ok` on the table. -/
theorem acc_lookup (M : MainPlan) : ∀ f ∈ accHelpersPF M.acc,
    (partsFns M.parts).lookup f.sig.1 = some f.sig.2 := by
  unfold MainPlan.parts MainPlan.helperParts
  cases M.acc with
  | none =>
      simp only [accHelpersPF, accDecodersPF, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      and_intros <;> rfl
  | some A =>
      simp only [accHelpersPF, accDecodersPF, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      cases A.kind <;> and_intros <;> rfl

/-- **The quotient's helpers have their signatures in the block's table**, if they are chosen from
    the three that exist. The hypothesis of the quotient's section on the table. -/
theorem quot_lookup (M : MainPlan) (g : PFn → Bool)
    (h : M.qHelpers = [qPow5PF, qLimb7PF false, qLimb7PF true].filter g) : ∀ f ∈ M.qHelpers,
    (partsFns M.parts).lookup f.sig.1 = some f.sig.2 := by
  unfold MainPlan.parts MainPlan.helperParts
  rw [h]
  cases h1 : g qPow5PF <;> cases h2 : g (qLimb7PF false) <;> cases h3 : g (qLimb7PF true) <;>
    simp only [List.filter_cons, h1, h2, h3, List.filter_nil, ite_true, Bool.false_eq_true,
      ite_false, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;>
    and_intros <;> cases M.acc with
    | none => rfl
    | some A => cases hk : A.kind <;> simp only [accHelpersPF, accDecodersPF, hk] <;> rfl

/-- The quotient's helpers of a built plan are chosen from the three (`Quotient.helpersOf`). -/
theorem BuildOf.qHelpers {H : Hash} {I : GenInput} {R : Contracts} {p₀ : Plan}
    {q : CompiledQuotient} {b : QuotientBlock} (h : BuildOf H I R p₀ q b) :
    ∃ g, R.main.qHelpers = [qPow5PF, qLimb7PF false, qLimb7PF true].filter g := by
  have h1 : R.main.qHelpers = b.helpers := by rw [h.main]; rfl
  obtain ⟨_, -, h2⟩ := bind_ok h.block
  obtain ⟨c, -, h3⟩ := bind_ok h.compiled
  obtain ⟨ch, -, h3⟩ := bind_ok h3
  obtain ⟨q', hq, h3⟩ := bind_ok h3
  cases h2
  cases h3
  obtain ⟨perm, -, hq⟩ := bind_ok hq
  obtain ⟨ls, -, hq⟩ := bind_ok hq
  obtain ⟨ts, -, hq⟩ := bind_ok hq
  obtain ⟨_, -, hq⟩ := bind_ok hq
  obtain ⟨inl, -, hq⟩ := bind_ok hq
  obtain ⟨nat, -, hq⟩ := bind_ok hq
  cases hq
  have key : ∀ c, ∃ g, Quotient.helpersOf c =
      [qPow5PF, qLimb7PF false, qLimb7PF true].filter g := fun c => ⟨_, rfl⟩
  rw [h1]
  exact key _

end Midfall.Proofs.Coverage
