import MidfallSecurity.Witness.GateLit

/-!
# Witness.GateAccept: the gate-only accepted run and its control, checked by the kernel

What this file is: the two theorems of layer I that are proved today (T8, first step).
What it is for: the first kernel-checked statement that `verifyMsgs` (the message-level
Reference verifier) returns `ok` on anything, and a control showing the check is not vacuous.
Where it sits: imports `Witness.GateLit` (literal key and proof); nothing imports it yet.
Main declarations: `gate_accepts`, `gate_rejects_bad_eval`, `gate_verify_accepts`.
How to read it: each proof is `decide +kernel` on a Boolean test, then a two-line lemma.
What it does not do: no `native_decide`; no claim about BLS12-381; the setup secret is known.
Kernel cost (prototype P2, machine under load): about 9 to 13 s and 3.7 GB per theorem.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- **In words.** The message-level Reference verifier accepts the honest toy proof for the
    gate `q·(a² - inst)` at `p = 7681`, `n = 16`, public inputs `[4, 9, 25]`.
    **Hypotheses.** None: every input is a literal.
    **Does not say** anything about soundness or about BLS12-381.
    **Proof.** The kernel evaluates `isOk (verifyMsgs …)` (`decide +kernel`). -/
theorem gate_accepts :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

/-- **In words.** The same proof with one evaluation changed (`a(x)` from 2234 to 2235) is
    rejected with the opening error.
    **Hypotheses.** None.
    **Does not say** that every wrong proof is rejected.
    **Proof.** As `gate_accepts`, with `openingError_of`. -/
theorem gate_rejects_bad_eval :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsBadEval =
      .error (.error .opening) :=
  -- strategy: kernel evaluation of the Boolean test, then `openingError_of`
  openingError_of (by decide +kernel)

/-- The native proof bytes of the gate-only run: the wire form of `msgsLit`. -/
def gateProofBytes : Bytes := wire env msgsLit

/-- **In words.** The byte-level `Reference.verify` accepts the wire bytes of the same proof.
    **Hypotheses.** None.
    **Does not say** anything beyond this one input.
    **Proof.** `decide +kernel` (prototype attempt K6, about 9 s). -/
theorem gate_verify_accepts :
    Reference.verify (Gₜ := G) env toyHash Features.solidity params vkLit inst gateProofBytes
      = .ok () :=
  -- strategy: kernel evaluation of the Boolean test, then `ok_of_isOk`
  ok_of_isOk (by decide +kernel)

end Midfall.Security.Witness
