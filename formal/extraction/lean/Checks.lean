import Equivalence

/-!
# The axioms of the extraction's theorems

`tools/gates.py` runs this file (`lake env lean Checks.lean` in `formal/extraction/lean`) and reads the
reports: every theorem of the proved slices may name Lean's three axioms (`propext`,
`Classical.choice`, `Quot.sound`) and nothing else, except those whose statement reaches the query
lookup (`expressions_same` and the theorems of `Equivalence/Queries.lean`), which may also name the five
`Debug::fmt` that Aeneas could not translate and that the lookup names without calling (decisions 147
and 149 of `docs/PLAN.md`). A theorem added to a slice is added here.
-/

open Midfall.Extraction

#print axioms read_product_commitments_same
#print axioms VerifyingKey_evaluate_same
#print axioms Committed_evaluate_same
#print axioms expressions_same
#print axioms get_any_query_index_same
#print axioms queryIndexAs
#print axioms expressions_same_of_queries
#print axioms evaluate_field_same
#print axioms trash_expressions_same
#print axioms trash_read_committed_same
#print axioms trash_Committed_evaluate_same
#print axioms first_simple_selector_same
#print axioms gates_same
#print axioms partiallyEvaluateIdentities_eq
