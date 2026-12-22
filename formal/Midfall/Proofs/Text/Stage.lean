import Midfall.Gen.Generator
import Midfall.Proofs.Lowering.Assemble
import Midfall.Proofs.Text.Printed

/-!
# Midfall.Proofs.Text.Stage: the certified generator's texts say what its trees say

## Purpose
`PrintedText` for `Midfall.gen`. The last stage of the generator (`Midfall.Gen.assemble`) prints
both texts with the functions of `Midfall.Proofs.Text.Printed` and runs the test `textOk`; so
whatever it returns satisfies `Printed`. Layer: text (SPEC §9).

## Main definitions
None.

## Main statements
* `printed_of_assemble`: success of the last stage gives `Printed`.
* `gen_printedText`: `PrintedText gen`, without hypothesis.

## Proof strategy
Take the conditions of the stage off one by one, as in `Midfall.Proofs.Lowering.Assemble`; the
result's fields are then those of the records, by definition.

## Assumptions
None. That solc reads the texts as the reader of `Midfall.Spec.Text` does is trusted.

## Not covered
That the generator does not refuse a supported input because of `textOk` (coverage).

## References
SPEC §9, "Text to tree"; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open Midfall Midfall.Gen Midfall.Ir Midfall.Spec Midfall.Spec.Text
open Midfall.Proofs.Lowering (need_ok needAccepted_ok)

/-- A last condition that did not stop the stage holds. -/
theorem need_last {b : Bool} {why : String} (h : need b why = .ok ()) : b = true := by
  cases b
  · cases h
  · rfl

/-- Success of the test of the records gives the test of the texts. -/
theorem textOk_of_recordsAgree {mode : LayoutMode} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {ls : List SolLine} (h : recordsAgree mode M S K ls = .ok ()) :
    textOk S (partsCst M.parts) K = true := by
  unfold recordsAgree at h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  split at h
  · cases h
  obtain ⟨-, h⟩ := need_ok (f := fun _ => _) h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  exact need_last h

/-- The general part of the stage passes the two texts and the payload on, and its two trees are
    those of the parts. -/
theorem texts_of_assembleParts {mode : LayoutMode} {p : Parts} {A : Artifacts}
    (h : assembleParts mode p = .ok A) :
    A.verifierSol = p.verifierSol ∧ A.vkSol = p.vkSol ∧ A.headGuard = emitL p.headCode ∧
      A.main = toAstL (partsCst p.main) ∧ A.payload = p.payload.toList := by
  unfold assembleParts at h
  split at h
  · obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := needAccepted_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := needAccepted_ok h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- **What the last stage returns has texts that say what its trees say**, whatever the records.
    Hypothesis: the stage succeeded. -/
theorem printed_of_assemble {I : GenInput} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {A : Artifacts} (h : assemble I M S K = .ok A) : Printed A := by
  unfold assemble at h
  cases hr : recordsAgree I.render.layout M S K (shellLines S (partsCst M.parts)) with
  | error e => simp only [hr] at h; cases h
  | ok u =>
    simp only [hr] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := texts_of_assembleParts h
    simp only [stageParts, List.drop_one] at h1 h2 h3 h4 h5
    exact printed_of_textOk (textOk_of_recordsAgree hr) h1 h3 h4 h2 h5

/-- **`PrintedText` for the certified generator.** In words: whatever `Midfall.gen` returns, the
    trusted reader reads its verifier's text as the contract whose two assembly blocks have the
    tokens of `A.headGuard` and `A.main`, and its key contract's text as the contract that deploys
    `0xfe` and `A.payload`. No hypothesis. -/
theorem gen_printedText : Statements.PrintedText gen := fun _ _ _ h =>
  have ⟨_, _, ha⟩ := gen_ok.1 h
  printed_of_assemble ha

end Midfall.Proofs.Text
