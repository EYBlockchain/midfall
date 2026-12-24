import Midfall.Spec.Exclusions
import Midfall.Reference.AccumulatorVerdict
import Midfall.Proofs.Algebra.Field.SetValue
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Set.Card

open Polynomial Midfall Midfall.Halo2

#check @Midfall.Reference.dualMSM_check_iff
#check @Midfall.Reference.rustPairingCheck_iff_spec
#check @Midfall.Reference.rustPairingCheck
#check @Midfall.Reference.msmSpecific_eq_prod
#check @Midfall.Proofs.Algebra.interp_eval
#check @Midfall.Proofs.Algebra.fEval_eq
#check @Midfall.Proofs.Algebra.setVal
#check @Midfall.Proofs.Algebra.refStep_ok
#check @Set.encard_le_coe_iff
#check @Set.ncard_le_card
#check @Set.Finite.cast_ncard_eq
#check @Set.encard_coe_eq_coe_finsetCard
#check @Polynomial.card_roots'
#check @Lagrange.eval_interpolate_at_node
#check @Lagrange.nodal
#check @Lagrange.eval_nodal
#check @Lagrange.degree_interpolate_lt
#check @smul_eq_zero
#check @le_ciSup
#check @Set.encard_union_le
#check @Set.encard_iUnion_le
#check @Polynomial.card_le_degree_of_subset_roots
#check @Polynomial.eval_finset_sum
#check @Polynomial.natDegree_sum_le_of_forall_le
#check @Polynomial.modByMonic_add_div
#check @Polynomial.mul_divByMonic_eq_iff_isRoot
#check @Polynomial.dvd_iff_isRoot
#check @Features
#print Midfall.Halo2.Features
