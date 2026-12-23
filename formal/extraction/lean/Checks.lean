import Equivalence

/-!
# The axioms of the extraction's theorems

`tools/gates.py` runs this file (`lake env lean Checks.lean` in `formal/extraction/lean`) and reads the
reports: every theorem of the permutation slice may name Lean's three axioms (`propext`,
`Classical.choice`, `Quot.sound`) and nothing else, except `expressions_same`, which may also name the six
functions that Aeneas could not translate and that the query lookup calls (decision 131 of
`docs/PLAN.md`). A theorem added to the slice is added here.
-/

open Midfall.Extraction

#print axioms read_product_commitments_same
#print axioms VerifyingKey_evaluate_same
#print axioms Committed_evaluate_same
#print axioms expressions_same
