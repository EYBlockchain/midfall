import MidfallSecurity.Audit.Tool
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery
import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
import VCVio.CryptoFoundations.SeededFork
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.GroupModel.GenericPairing
import VCVio.CryptoFoundations.GroupModel.GenericSDH
import ArkLib.Data.MvPolynomial.Interpolation
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Audit: VCVio's random oracle, forking lemmas and generic group model; Schwartz-Zippel

Prints, for VCVio's random-oracle bounds (lazy oracle, bad-query bound, lazy = eager on a finite
domain), its forking lemmas (seeded and replay), its generic-group-model bounds for the pairing
discrete logarithm and for t-SDH, and the Schwartz-Zippel lemmas of mathlib, VCVio and ArkLib:
full name, module and line, axioms, statement. Then scans every module of VCVio, PolyFun and
their `ToMathlib`/`ToCslib` that these imports load for a direct `sorryAx`.

Classic file on purpose (see `Tool.lean`). Results: docs/security/research/P1-…, §3.
-/

#audit prEvent_randomOracle_le_of_bad_queries prEvent_randomOracle_le_of_bad_queries_weighted
#audit evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable
#audit evalDist_simulateQ_randomOracle_run'_eq_completeTable
#audit evalDist_simulateQ_romImpl_run'_eq_completeTable
#audit le_prEvent_isSome_seededFork le_prEvent_isSome_seededFork_sq le_prEvent_isSome_contextFork
#audit PairingDLog.experiment_ofGeneric_le_of_total TSDH.experiment_ofGeneric_le_of_total
#audit prEvent_runGen_symbolic_le_add_of_polynomial
#audit schwartz_zippel_sum_degreeOf schwartz_zippel_totalDegree schwartz_zippel_sup_sum
#audit schwartz_zippel_counting card_zeros_le_of_totalDegree_le
#audit schwartz_zippel_of_fintype schwartz_zippel'
#sorryScan VCVio ToMathlib PolyFun ToCslib Cslib CompPoly
