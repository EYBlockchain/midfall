import Midfall.Proofs.Main
import Midfall.Proofs.TextHeadline
import Midfall.Proofs.Text.Unique
import Midfall.Proofs.Witness.Headline
import Midfall.Statements

/-!
# Midfall.Proofs.Headline: what is proved, line by line

## Purpose
This file pins the types of the headline theorems. Each `example` below says a statement in full and
gives the theorem that proves it, so the library does not build if a theorem comes to say something
else: with one more hypothesis, with a weaker conclusion, about another generator, or not at all.
Without this file nothing would notice. The gate on the axioms reads the *names* of theorems and
what their proofs rest on, not what they say.

The file is one of the trusted files (`TRUSTED` in `tools/gates.py`): its fingerprint is recorded,
and a change to a line needs approval, as for `Midfall/Statements.lean`. The gate also reads the
list of statements from `Midfall/Statements.lean` and fails if one of them has no line here. So a
new statement is not finished until its theorem is.

**To add a statement**: define it in `Midfall/Statements.lean`, prove it for `Midfall.gen`, and add
the line `example : Statements.NewName Midfall.gen := its_theorem` below, in this form: the gate
looks for these words, on one line.

## Main definitions
None.

## Main statements
None of its own. The first part has one line for each definition in the namespace
`Midfall.Statements`. The second part restates in full the two theorems that are not of the form
"a statement, for `Midfall.gen`": `hypotheses_hold` (`Midfall/Proofs/Witness/Headline.lean`) and
`gen_onlyTrees` (`Midfall/Proofs/Text/Unique.lean`).

## Proof strategy
Each line is the theorem itself. Lean checks that its type is the one written.

## Assumptions
None.

## Not covered
* What the statements mean: that is for a reader of `Midfall/Statements.lean` and of the definitions
  listed in `docs/TRUSTED-DEFINITIONS.md`.
* The axioms of the theorems: `Midfall/Proofs/Checks.lean` and `tools/AxiomWalk.lean`.

## References
SPEC §2.4 (the statements), §13.3 (the gates).
-/
set_option autoImplicit false

namespace Midfall.Proofs

/-! ### The statements, for the certified generator

What each says is in its docstring in `Midfall/Statements.lean`. None has a hypothesis here. -/

example : Statements.SoundDespiteFailures Midfall.gen := gen_soundDespiteFailures
example : Statements.SoundDespiteFailuresZeroSafe Midfall.gen := gen_soundDespiteFailuresZeroSafe
example : Statements.Lowering Midfall.gen := gen_lowering
example : Statements.EveryRunAgrees Midfall.gen := gen_everyRunAgrees
example : Statements.Algebra Midfall.gen := Algebra.gen_algebra
example : Statements.CertifiedGenerator Midfall.gen := gen_certified
example : Statements.CertifiedGeneratorZeroSafe Midfall.gen := gen_certifiedZeroSafe
example : Statements.CertifiedText Midfall.gen := gen_certifiedText
example : Statements.Coverage Midfall.gen := Coverage.gen_coverage
example : Statements.FailureMonotone Midfall.gen := gen_failureMonotone
example : Statements.GuardFailsClosed Midfall.gen := gen_guardFailsClosed
example : Statements.MemorySafe Midfall.gen := gen_memorySafe
example : Statements.MemorySafeDespiteFailures Midfall.gen := gen_memorySafeDespiteFailures
example : Statements.PrintedText Midfall.gen := Text.gen_printedText

/-! ### The two theorems beside the statements -/

section
open YulSemantics YulSemantics.EVM
open Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Spec Midfall.Lowering
open Midfall.Ir (Precompiles)

/-- **The hypotheses of `CertifiedGenerator` can hold together**
    (`Midfall.Witness.hypotheses_hold`). In words: for every hash, and every supported input with
    `Witness.RealPoints` (its commitments and its `g2` are points that the precompiles accept, of
    order `r`; `g2` is not infinity; `sG2` is a multiple of `g2`), there are groups, a pairing, a
    codec, a key, precompiles, contracts, a chain and a call for which every hypothesis of the main
    theorem holds. So the main theorem is not true for the empty reason that its hypotheses
    contradict one another. It does not say that the call is accepted, nor that the pairing is that
    of the real curve, nor that a real chain's precompiles are honest: the precompiles found are the
    byte model itself. -/
example (H : Halo2.Hash) (I : GenInput) (hI : Supported I) (hP : Witness.RealPoints I) :
    ∃ (G₁ G₂ Gₜ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Group Gₜ)
      (_ : PrimeOrderWith G₁ r) (_ : PrimeOrderWith G₂ r) (_ : PrimeOrderWith Gₜ r)
      (_ : Module (ZMod r) (Additive G₁)) (_ : Module (ZMod r) (Additive G₂))
      (_ : Module (ZMod r) (Additive Gₜ)) (_ : AdmissiblePairing G₁ G₂ Gₜ)
      (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
      (params : ParamsVerifierKZG G₁ G₂) (product : PairingProduct) (P : Precompiles)
      (A : Artifacts) (fmp : U256) (W : ExecEnv) (call : Call),
      Midfall.gen H I = .ok A ∧ Linked A W ∧ E.dummyQueries = false ∧ RustConstants E ∧
        Decodes E c₂ I vk params ∧ G1CodecLaws E.g1 ∧ HonestPrecompiles P product ∧
        Eip2537.Holds E.g1 c₂ product ∧
        ¬ Reference.Excluded E H (Features.of I.render) params vk I.ni I.config.accumulator
          call.calldata ∧
        (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) :=
  Witness.hypotheses_hold H I hI hP

/-- **The trees of a generated verifier are the only ones that its text can be read as**
    (`Midfall.Proofs.Text.Unique.gen_onlyTrees`). In words: whatever `Midfall.gen` returns, the
    trusted reader finds two assembly blocks in the text of its verifier; the first has the tokens
    of `A.headGuard` and of no other tree, the second those of `A.main` and of no other. The only
    hypothesis is that the generator succeeded. -/
example (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (h : Midfall.gen H I = .ok A) :
    ∃ fr, Spec.Text.readVerifier A.verifierSol = some fr ∧
      (∀ b, Spec.Text.tokensOf b = fr.head ↔ b = A.headGuard) ∧
      (∀ b, Spec.Text.tokensOf b = fr.main ↔ b = A.main) :=
  Text.Unique.gen_onlyTrees h

end

end Midfall.Proofs
