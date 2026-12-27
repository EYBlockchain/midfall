import MidfallSecurity.Witness.FullLit

/-!
# Witness.FullAccept: the joint circuit: the gate, the copy constraint, the lookup and the trash argument; the accepted run and its control, checked by the kernel

## Purpose
Layer I (non-vacuity, T8), task W2.I2 to W2.I4 of `DELEGATION.md` §3: the message-level
Reference verifier accepts the honest proof for the key `(setupOf true true true).vk` and rejects the
fixture's output on a bad witness. The proofs are about the literal messages of `FullLit.lean`;
the step from the fixture's output to the literal is in `Stated.lean`.

## Main definitions
None.

## Main statements
* `full_accepts_lit`: the verifier returns `ok` on `fullLit`.
* `full_rejects_lit`: the verifier does not return `ok` on `fullBadLit`.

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

/-- **In words.** The message-level Reference verifier accepts the honest toy proof `fullLit` for
    the joint circuit: the gate, the copy constraint, the lookup and the trash argument, at `p = 7681`, `n = 16`, public inputs `[4, 9, 25]`. The run covers
    all of the above in one key, with eight blinding rows.
    **Hypotheses.** None: every input is a literal or a closed computation.
    **Does not say** anything about soundness, about BLS12-381, or that `fullLit` is the
    fixture's output (that is `FullLit.lean`'s link lemma).
    **Used by** `Stated.lean`. -/
theorem full_accepts_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true true true).vk inst
      fullLit = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

/-- **In words.** The fixture's output for the same key on the witness with `a₂ = 6` (the gate
    `q·(a² − inst)` fails on row 2, `36 ≠ 25`) is rejected.
    **Hypotheses.** None.
    **Does not say** which check rejects it, nor that every wrong proof is rejected (a forgery
    with the known secret is accepted, `forgery_accepts`).
    **Used by** `Stated.lean`. -/
theorem full_rejects_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true true true).vk inst
      fullBadLit ≠ .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ne_ok_of_isOk_false`
  ne_ok_of_isOk_false (by decide +kernel)

end Midfall.Security.Witness
