import Midfall.Proofs.Text.Key

/-!
# Midfall.Proofs.Text.Printed: the two printed texts say what the theorems speak of

## Purpose
The statement `Statements.PrintedText` as far as it concerns the printing functions: for a
generator that prints its two contracts with `shellLines` and `keyLines`, and runs the test `textOk`
before it returns, the texts say what the theorems speak of. Layer 6 (`Proofs`) of SPEC §5.3.

## Main definitions
None.

## Main statements
* `printed_of_textOk`: `Printed` for one output.

## Proof strategy
`readVerifier_shell` and `readKey_key`; the tree of the argument guard erases to its code's Yul by
`toAstL_toCstL`.

## Assumptions
None.

**Not covered.** The generator `Midfall.gen` itself: `Midfall.Proofs.Text.Stage`.

## References
SPEC §9, "Text to tree"; PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open Midfall.Ir Midfall.Spec Midfall.Spec.Text Midfall.Gen

/-- **The printed texts say what the theorems speak of.** Reading guide:
    * Statement: if `A`'s two texts are the printed contracts for the plan `P`, the main tree `main`
      and the key `K`, and its two blocks and its payload are those of the same `P`, `main` and `K`,
      then the reader finds in the texts the tokens of the two blocks and the bytes of the payload.
    * Hypotheses: `h`, the test the generator runs. The others say how `A`'s fields are made; each
      is an equation that holds by definition for a generator that is written that way.
    * Not said: that solc reads a text as the reader does (`Midfall.Spec.Text`). -/
theorem printed_of_textOk {A : Artifacts} {P : ShellPlan} {main : List Cst} {K : KeyPlan}
    (h : textOk P main K = true)
    (hv : A.verifierSol = solText (shellLines P main))
    (hg : A.headGuard = emitL (toACodeL (abiGuardPC P.layout.numInstanceCptr)))
    (hm : A.main = toAstL main)
    (hk : A.vkSol = solText (keyLines K))
    (hp : A.payload = K.runtime.tail) : Printed A := by
  simp only [textOk, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨_, hv ▸ readVerifier_shell h1 h2 h3 h4 h5, ?_, hm ▸ rfl⟩, ?_⟩
  · rw [hg, ← toAstL_toCstL]
  · rw [hk, hp]; exact readKey_key h6 h7 h8

end Midfall.Proofs.Text
