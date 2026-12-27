import MidfallSecurity.Witness.FullLit

/-!
# Witness.LookupAccept: the gate and one LogUp lookup `a ∈ T`; the accepted run and its control, checked by the kernel

## Purpose
Layer I (non-vacuity, T8), task W2.I2 to W2.I4 of `DELEGATION.md` §3: the message-level
Reference verifier accepts the honest proof for the key `(setupOf false true false).vk` and rejects the
fixture's output on a bad witness. The proofs are about the literal messages of `FullLit.lean`;
the step from the fixture's output to the literal is in `Stated.lean`.

## Main definitions
None.

## Main statements
* `lookup_accepts_lit`: the verifier returns `ok` on `lookupLit`.
* `lookup_rejects_lit`: the verifier does not return `ok` on `lookupBadLit`.

## Proof strategy
Each is `decide +kernel` on the Boolean test `isOk (verifyMsgs …)`: the kernel runs the
verifier, including the computation of the key's commitments from `setupOf`; then `ok_of_isOk`
or `ne_ok_of_isOk_false`. `decide`, `rfl` and `with_unfolding_all rfl` fail on such terms
(prototype P2 §4). No `native_decide`.

## Assumptions
None: every input is a literal or a closed computation. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.

## References
SECURITY-SPEC §8 V1, V2; chapter `docs/security/I-nonvacuity.md` §3 (kernel costs);
`GateAccept.lean` (the gate-only run, the same method).
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- **In words.** The message-level Reference verifier accepts the honest toy proof `lookupLit` for
    the gate and one LogUp lookup `a ∈ T`, at `p = 7681`, `n = 16`, public inputs `[4, 9, 25]`. The run covers
    one lookup with one chunk (multiplicities, one helper, the accumulator).
    **Hypotheses.** None: every input is a literal or a closed computation.
    **Does not say** anything about soundness, about BLS12-381, or that `lookupLit` is the
    fixture's output (that is `FullLit.lean`'s link lemma).
    **Used by** `Stated.lean`. -/
theorem lookup_accepts_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf false true false).vk inst
      lookupLit = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

/-- **In words.** The fixture's output for the same key on the witness with `a₂ = 6` (the gate
    `q·(a² − inst)` fails on row 2, `36 ≠ 25`) is rejected.
    **Hypotheses.** None.
    **Does not say** which check rejects it, nor that every wrong proof is rejected (a forgery
    with the known secret is accepted, `forgery_accepts`).
    **Used by** `Stated.lean`. -/
theorem lookup_rejects_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf false true false).vk inst
      lookupBadLit ≠ .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ne_ok_of_isOk_false`
  ne_ok_of_isOk_false (by decide +kernel)

end Midfall.Security.Witness
