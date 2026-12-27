import MidfallSecurity.Witness.FullLit

/-!
# Witness.SrsForge: the falsifier of `SrsOf`, checked by the kernel

## Purpose
Layer I (non-vacuity, T8), task W2.I5 of `DELEGATION.md` §3. If the verifier's parameters are
built on a scalar `σ = 5` that the prover knows, while the key was committed under `tau = 3001`,
the verifier accepts a proof of the false statement `instFalse = [4, 9, 17]`. So the hypothesis
`SrsOf τ params` (the parameters are the key's setup) cannot be dropped.

## Main definitions
None.

## Main statements
* `srs_forged_accepts`: the verifier accepts `srsForgedLit` for `instFalse` under the
  parameters `[1]₂, [5]₂`.

## Proof strategy
`decide +kernel` on the Boolean test, as `GateAccept.lean`. The control (the same messages are
rejected under the true `params`) is a `#guard` at the end: compiled evaluation, not a theorem,
to spare one more kernel run of the joint key.

## Assumptions
None. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## References
SECURITY-SPEC §8 V3; chapter `docs/security/I-nonvacuity.md`.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- **In words.** With the parameters built on `σ = 5` (known to the prover) instead of the
    key's `tau`, the messages `srsForgedLit` make the verifier accept the false statement
    `instFalse` for the joint key.
    **Hypotheses.** None.
    **Does not say** anything when the parameters are the key's.
    **Used by** `Stated.srs_falsifier`. -/
theorem srs_forged_accepts :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity
      (ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd 5)) (setupOf true true true).vk
      instFalse srsForgedLit = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

-- Control: under the true parameters `[1]₂, [tau]₂` the same messages are rejected, so the
-- acceptance above comes from the parameters (compiled evaluation, evidence, not a theorem).
#guard !isOk (verifyMsgs (Gₜ := G) env toyHash Features.solidity params
  (setupOf true true true).vk instFalse srsForgedLit)

end Midfall.Security.Witness
