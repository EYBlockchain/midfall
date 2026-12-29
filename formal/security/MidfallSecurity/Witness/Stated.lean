import MidfallSecurity.Witness.Full
import MidfallSecurity.Witness.PermAccept
import MidfallSecurity.Witness.LookupAccept
import MidfallSecurity.Witness.TrashAccept
import MidfallSecurity.Witness.FullAccept
import MidfallSecurity.Witness.ForgeAccept
import MidfallSecurity.Witness.SrsForge
import MidfallSecurity.Witness.CoreToy
import MidfallSecurity.Witness.FullCore

/-!
# Witness.Stated: the remaining witnesses of layer I, stated (crude skeleton)

What this file is: the two fully kernel-checked facts of layer I that were stated before Core
existed: `17` is not a square modulo 7681, and the falsifier of `SrsOf`.
What it is for: SPEC §8 V3 (falsifiers); V7.
Where it sits: imports `Witness.Full` (the fixture `proveFull` and the toy circuit).
Main declarations: `not_square_17`, `srs_falsifier`.
How to read it: both are fully kernel-checked, no `sorry`. The kernel-checked verdicts on the
literal messages are in `PermAccept`, `LookupAccept`, `TrashAccept`, `FullAccept`,
`ForgeAccept`, `SrsForge`; the nine theorems that stated the same verdicts about the fixture's
output (`perm_accepts`, `lookup_accepts`, `trash_accepts`, `full_accepts`, the four
`*_rejects_bad_witness`, `forgery_accepts`) depended on the nine `sorry` link lemmas of
`FullLit` and were removed with them (statement change C23 / P12). The equalities between the
fixture's output and the literals remain `#guard` checks (compiled evaluation, evidence).
T8 itself (`Statements.JointWitness`) is proved in `FullCore.lean` (`jointWitness`), and T8's
forgery (`Statements.KnownSecretForgery` at `Layers.ofLayers`) in `FullCore.lean`
(`full_knownSecretForgery`), with no `sorry`.
What it does not do: the falsifiers for `SelectorsLinear`, the boolean lookup selector, the
characteristic bound, `inst.size ≤ n` and coset disjointness need Core's `Satisfied` and `KeyOf`;
they are listed in chapter I, not stated here.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- 17 is not a square modulo 7681, so the statement `instFalse` is false for the gate
    `q·(a² - inst)` on row 2 (where `q = 1`). -/
theorem not_square_17 : ∀ a : F, a * a ≠ 17 := by
  -- the same kernel check as `not_square_17_core` in `FullCore`, shared to avoid a second run
  exact not_square_17_core

/-- **Falsifier for `SrsOf`**: with `params` built on `σ = 5` instead of the key's `tau`, a
    prover knowing `σ` makes the verifier accept the false statement `instFalse`. -/
theorem srs_falsifier :
    ∃ ms : List (Msg F G),
      verifyMsgs (Gₜ := G) env toyHash Features.solidity
        (ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd 5)) (setupOf true true true).vk
        instFalse ms = .ok () :=
  -- witnessed by the fixture's forgery at `σ = 5` (`FullLit.msgsSrsForged`), written as the
  -- literal `srsForgedLit`; the verdict on it is kernel-checked (`srs_forged_accepts`)
  ⟨srsForgedLit, srs_forged_accepts⟩

end Midfall.Security.Witness
