import MidfallSecurity.Audit.Tool
import ArkLib.Data.CodingTheory.ListDecodability.Bounds.ReedSolomon

/-!
# Audit, the control: a `sorry` of ArkLib must be seen from here

ArkLib is written in the module system, where an importing `module` does not load the proofs. The
audit files are classic files, which load them. This file checks that claim on one of the two
theorems of ArkLib at the pin that are admitted with `sorry`
(`ArkLib/Data/CodingTheory/ListDecodability/Bounds/ReedSolomon.lean:729`,
`rs_random_domain_lambda_le`, an external result): `#audit` must print `UNUSABLE` with `sorryAx`,
and `#sorryScan` must list it. A proved theorem of the same file must come out `USABLE`.

If this control printed `USABLE` for the admitted theorem, every `USABLE` of the other audit
files would mean nothing.
-/

#audit rs_random_domain_lambda_le rs_codimension_one_list_size
#sorryScan ArkLib.Data.CodingTheory
