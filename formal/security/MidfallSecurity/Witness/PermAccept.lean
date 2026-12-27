import MidfallSecurity.Witness.FullLit

/-!
# Witness.PermAccept: the gate and the copy constraint `(a, 1) = (b, 0)` on two permutation columns; the accepted run and its control, checked by the kernel

## Purpose
Layer I (non-vacuity, T8), task W2.I2 to W2.I4 of `DELEGATION.md` §3: the message-level
Reference verifier accepts the honest proof for the key `(setupOf true false false).vk` and rejects the
fixture's output on a bad witness. The proofs are about the literal messages of `FullLit.lean`;
the step from the fixture's output to the literal is in `Stated.lean`.

## Main definitions
None.

## Main statements
* `perm_accepts_lit`: the verifier returns `ok` on `permLit`.
* `perm_rejects_lit`: the verifier does not return `ok` on `permBadLit`.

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

/-- **In words.** The message-level Reference verifier accepts the honest toy proof `permLit` for
    the gate and the copy constraint `(a, 1) = (b, 0)` on two permutation columns, at `p = 7681`, `n = 16`, public inputs `[4, 9, 25]`. The run covers
    two product polynomials, so the link identity between them runs.
    **Hypotheses.** None: every input is a literal or a closed computation.
    **Does not say** anything about soundness, about BLS12-381, or that `permLit` is the
    fixture's output (that is `FullLit.lean`'s link lemma).
    **Used by** `Stated.lean`. -/
theorem perm_accepts_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true false false).vk inst
      permLit = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

/-- **In words.** The fixture's output for the same key on the witness with `a₂ = 6` (the gate
    `q·(a² − inst)` fails on row 2, `36 ≠ 25`) is rejected.
    **Hypotheses.** None.
    **Does not say** which check rejects it, nor that every wrong proof is rejected (a forgery
    with the known secret is accepted, `forgery_accepts`).
    **Used by** `Stated.lean`. -/
theorem perm_rejects_lit :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true false false).vk inst
      permBadLit ≠ .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ne_ok_of_isOk_false`
  ne_ok_of_isOk_false (by decide +kernel)

end Midfall.Security.Witness
