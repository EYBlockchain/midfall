import MidfallSecurity.Witness.Full

/-!
# Witness.Stated: the remaining witnesses of layer I, stated (crude skeleton)

What this file is: the accepted runs with a copy constraint, a lookup and a trash argument, their
rejected controls, the forgery of a false statement under a known setup secret, and the one
falsifier expressible before Core exists (`SrsOf`).
What it is for: SPEC §8 V1 (one joint witness) and V3 (falsifiers); T8.
Where it sits: imports `Witness.Full` (the fixture `proveFull` and the toy circuit).
Main declarations: `perm_accepts`, `lookup_accepts`, `trash_accepts`, `full_accepts`, the four
`*_rejects_bad_witness`, `forgery_accepts`, `not_square_17`, `srs_falsifier`.
How to read it: every statement was checked by compiled evaluation (`#eval`, evidence, not a
theorem) in `security-prototypes/I-nonvacuity/check*.lean`; each proof is `sorry` with its plan.
What it does not do: the falsifiers for `SelectorsLinear`, the boolean lookup selector, the
characteristic bound, `inst.size ≤ n` and coset disjointness need Core's `Satisfied` and `KeyOf`;
they are listed in chapter I, not stated here.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- Gate and copy constraint `(a,1) = (b,0)` (two permutation columns): the honest proof is
    accepted. -/
theorem perm_accepts : verdictOf true false false = .ok () := by
  -- plan: `ok_of_isOk (by decide +kernel)`, after writing the messages as literals (as GateLit)
  sorry

/-- Gate and one LogUp lookup (`a ∈ T`): the honest proof is accepted. -/
theorem lookup_accepts : verdictOf false true false = .ok () := by
  -- plan: as `perm_accepts`
  sorry

/-- Gate and one trash argument (`b ∈ {0, 3}` where `qt = 1`): the honest proof is accepted. -/
theorem trash_accepts : verdictOf false false true = .ok () := by
  -- plan: as `perm_accepts`
  sorry

/-- The joint witness (SPEC §8 V1): gate, copy constraint, lookup and trash argument together;
    the honest proof is accepted. -/
theorem full_accepts : verdictOf true true true = .ok () := by
  -- plan: as `perm_accepts`; the prover-in-kernel form is being timed (chapter I §3)
  sorry

/-- Control: with `a₂ = 6` (the gate fails on row 2) the honest proof is rejected. -/
theorem perm_rejects_bad_witness : verdictOf true false false 6 ≠ .ok () := by
  -- plan: `decide +kernel` on `isOk … = false`, then `cases`
  sorry

/-- Control for the lookup configuration. -/
theorem lookup_rejects_bad_witness : verdictOf false true false 6 ≠ .ok () := by
  -- plan: as `perm_rejects_bad_witness`
  sorry

/-- Control for the trash configuration. -/
theorem trash_rejects_bad_witness : verdictOf false false true 6 ≠ .ok () := by
  -- plan: as `perm_rejects_bad_witness`
  sorry

/-- Control for the joint witness. -/
theorem full_rejects_bad_witness : verdictOf true true true 6 ≠ .ok () := by
  -- plan: as `perm_rejects_bad_witness`
  sorry

/-- 17 is not a square modulo 7681, so the statement `instFalse` is false for the gate
    `q·(a² - inst)` on row 2 (where `q = 1`). -/
theorem not_square_17 : ∀ a : F, a * a ≠ 17 := by
  -- plan: `decide +kernel` over the 7681 elements (checked by `#eval` in check2.lean)
  sorry

/-- **The forgery with a known setup secret** (SPEC §4.2, V7): the verifier accepts a proof of
    the false statement `instFalse`, made with the trapdoor `tau` for `f_com` and `pi`. So the
    root disjunct of T3 is necessary. -/
theorem forgery_accepts :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true true true).vk
      instFalse msgsForged = .ok () := by
  -- plan: as `perm_accepts`
  sorry

/-- **Falsifier for `SrsOf`**: with `params` built on `σ = 5` instead of the key's `tau`, a
    prover knowing `σ` makes the verifier accept the false statement `instFalse`. -/
theorem srs_falsifier :
    ∃ ms : List (Msg F G),
      verifyMsgs (Gₜ := G) env toyHash Features.solidity
        (ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd 5)) (setupOf true true true).vk
        instFalse ms = .ok () := by
  -- plan: the fixture with `pi = (P(σ) - v) / (σ - x3)`; then `decide +kernel` on literals
  sorry

end Midfall.Security.Witness
