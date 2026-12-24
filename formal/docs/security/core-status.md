# Core status: which files of `S/MidfallSecurity/Core/` are importable

One line per file, added when the file compiles and its `.olean` is in place (`import MidfallSecurity.Core.<File>`; namespace `Midfall.Security`).

- `Core/Count.lean` (03:27): `AtMost` (`bad.encard ≤ d`), `AtMost.finite`, `atMost_iff_ncard`, `atMost_coe_finset`, `atMost_iff_card_filter`, `atMost_empty`, `atMost_singleton`, `AtMost.mono`, `AtMost.union`, `AtMost.biUnion`, `AtMost.iUnion`, `AtMost.image`, `AtMost.preimage`, `AtMost.exists_not_mem`, `AtMost.prod_set`, `AtMost.prod`, `atMost_roots`, `atMost_roots_of_natDegree_le`, `atMost_eval_eq`, `atMost_sum_mul_pow`, `atMost_bad_of_root`, `claim_of_not_mem_bad`. All proved, imports Mathlib only.
