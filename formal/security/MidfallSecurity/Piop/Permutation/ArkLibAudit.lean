import ArkLib.Data.Polynomial.PermutationFingerprint
import ArkLib.Data.Polynomial.AffineFactorBadChallenge
import ArkLib.Data.Finset.CyclicProduct

/-!
# The ArkLib lemmas of the permutation layer, checked by the kernel

## What this file is

An audit, not a development. It imports the three ArkLib modules that the research report on the
permutation argument (`docs/security/research/02-permutation.md` §6.2) names, and asks Lean which
axioms each lemma depends on.

## What it is for

Decision U8 of `docs/SECURITY-SPEC.md`: no theorem of the security track may have `sorry` in its
proof closure. A `grep` for the word `sorry` in one file does not see the files it imports.
`#print axioms` does: it lists `sorryAx` whenever a `sorry` is anywhere below.

## Where it sits

Imports ArkLib only (revision `608f550b`, the pin of `formal/lake-manifest.json`). Nothing imports
it. `Count.lean` imports the first two of the three modules.

## The main declarations

None. The file is a list of `#print axioms` commands. The result of each is recorded in
`docs/security/C-permutation.md` §5.

## How to read it

Build it (`cd formal/security && lake build MidfallSecurity.Piop.Permutation.ArkLibAudit`) and read
the messages: each must be a subset of `[propext, Classical.choice, Quot.sound]`.

## What it does not do

It does not audit the rest of ArkLib, and it says nothing about whether the lemmas fit this
verifier (they are generic; the fit is `Count.lean`).
-/

-- The fingerprint polynomial: non-zero for a table that the permutation moves, of low degree.
#print axioms PermutationFingerprint.eval_polynomial
#print axioms PermutationFingerprint.products_eq_of_invariant
#print axioms PermutationFingerprint.totalDegree_polynomial_le
#print axioms PermutationFingerprint.invariant_of_polynomial_eq_zero
#print axioms PermutationFingerprint.polynomial_ne_zero
#print axioms PermutationFingerprint.invariant_iff_fingerprint_eq_zero
#print axioms PermutationFingerprint.prob_fingerprint_eq_zero_le
-- The second bad event: a factor of the identity side vanishes.
#print axioms AffineFactorBadChallenge.factor_eq_zero_iff
#print axioms AffineFactorBadChallenge.existsUnique_bad_gamma
#print axioms AffineFactorBadChallenge.prob_badChallenge_le
-- Telescoping of one product, without division.
#print axioms CyclicProduct.prefix_invariant
#print axioms CyclicProduct.products_eq
#print axioms CyclicProduct.ratioPrefix_recurrence
#print axioms CyclicProduct.ratioPrefix_end
