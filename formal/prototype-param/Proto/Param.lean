import Proto.Code.ParamInst
import Proto.Code.ParamAdv
import Proto.Code.ParamMean
import Proto.Code.ParamAdvMean
import Proto.Code.Synth
import Proto.Code.Lint

/-!
# Proto.Param: round 4's headline theorems and their axioms

## Purpose
Collects the round-4 modules (facts for every parameter value) into the default target and prints
the axioms of each headline theorem (only `propext`, `Classical.choice`, `Quot.sound` allowed).

## Main definitions
None.

## Main statements
Coverage: `instBlockP_accepts`, `advLoopP_accepts`. Meaning: `instBlockP_sem`,
`instBlockP_rejects`, `instances_below_r`, `advLoopP_sem`. Generic: `check_mono`, `Acc1.forN`,
`forIter_inv`, `forIter_exact`. Lint: `lint_excerpt`. Round-3 facts still hold after the
round-4 changes: `excIR_ok`.

## Proof strategy
None (re-exports).

## Assumptions
None.

## References
Round-4 brief.
-/

#print axioms Proto.AC.check_mono
#print axioms Proto.AC.Acc1.forN
#print axioms Proto.AC.instBlockP_accepts
#print axioms Proto.AC.advLoopP_accepts
#print axioms Proto.AC.forIter_inv
#print axioms Proto.AC.forIter_exact
#print axioms Proto.AC.instBlockP_sem
#print axioms Proto.AC.instBlockP_rejects
#print axioms Proto.AC.instances_below_r
#print axioms Proto.AC.advLoopP_sem
#print axioms Proto.AC.lint_excerpt
#print axioms Proto.AC.excIR_ok
#print axioms Proto.AC.excerpt_sound
