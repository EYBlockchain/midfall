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

What this file is: the accepted runs with a copy constraint, a lookup and a trash argument, their
rejected controls, the forgery of a false statement under a known setup secret, and the one
falsifier expressible before Core exists (`SrsOf`).
What it is for: SPEC §8 V1 (one joint witness) and V3 (falsifiers); T8.
Where it sits: imports `Witness.Full` (the fixture `proveFull` and the toy circuit).
Main declarations: `perm_accepts`, `lookup_accepts`, `trash_accepts`, `full_accepts`, the four
`*_rejects_bad_witness`, `forgery_accepts`, `not_square_17`, `srs_falsifier`.
How to read it: each accepted run and control is proved from two facts: the kernel-checked
verdict on the literal messages (`PermAccept`, `LookupAccept`, `TrashAccept`, `FullAccept`,
`ForgeAccept`, `SrsForge`) and the link "the fixture's output is that literal" (`FullLit`),
which is `sorry`, checked by `#guard` only, because the kernel cannot run the fixture
`proveFull` in budget. So these theorems depend on `sorryAx` through the link. Two are fully
kernel-checked: `not_square_17` and `srs_falsifier` (an existential, witnessed by the literal
itself).
T8 itself (`Statements.JointWitness`) is proved in `FullCore.lean` (`jointWitness`), with no
`sorry`: it uses the kernel-checked verdict on the literal `fullLit`, not the link.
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
  -- the fixture's output is `permLit` (link, `sorry`); the verdict on it is kernel-checked
  unfold verdictOf
  rw [msgsOf_perm]
  exact perm_accepts_lit

/-- Gate and one LogUp lookup (`a ∈ T`): the honest proof is accepted. -/
theorem lookup_accepts : verdictOf false true false = .ok () := by
  -- as `perm_accepts`
  unfold verdictOf
  rw [msgsOf_lookup]
  exact lookup_accepts_lit

/-- Gate and one trash argument (`b ∈ {0, 3}` where `qt = 1`): the honest proof is accepted. -/
theorem trash_accepts : verdictOf false false true = .ok () := by
  -- as `perm_accepts`
  unfold verdictOf
  rw [msgsOf_trash]
  exact trash_accepts_lit

/-- The joint witness (SPEC §8 V1): gate, copy constraint, lookup and trash argument together;
    the honest proof is accepted. -/
theorem full_accepts : verdictOf true true true = .ok () := by
  -- as `perm_accepts`
  unfold verdictOf
  rw [msgsOf_full]
  exact full_accepts_lit

/-- Control: with `a₂ = 6` (the gate fails on row 2) the honest proof is rejected. -/
theorem perm_rejects_bad_witness : verdictOf true false false 6 ≠ .ok () := by
  -- the fixture's output is `permBadLit` (link, `sorry`); its rejection is kernel-checked
  unfold verdictOf
  rw [msgsOf_perm_bad]
  exact perm_rejects_lit

/-- Control for the lookup configuration. -/
theorem lookup_rejects_bad_witness : verdictOf false true false 6 ≠ .ok () := by
  -- as `perm_rejects_bad_witness`
  unfold verdictOf
  rw [msgsOf_lookup_bad]
  exact lookup_rejects_lit

/-- Control for the trash configuration. -/
theorem trash_rejects_bad_witness : verdictOf false false true 6 ≠ .ok () := by
  -- as `perm_rejects_bad_witness`
  unfold verdictOf
  rw [msgsOf_trash_bad]
  exact trash_rejects_lit

/-- Control for the joint witness. -/
theorem full_rejects_bad_witness : verdictOf true true true 6 ≠ .ok () := by
  -- as `perm_rejects_bad_witness`
  unfold verdictOf
  rw [msgsOf_full_bad]
  exact full_rejects_lit

/-- 17 is not a square modulo 7681, so the statement `instFalse` is false for the gate
    `q·(a² - inst)` on row 2 (where `q = 1`). -/
theorem not_square_17 : ∀ a : F, a * a ≠ 17 := by
  -- the kernel runs through the 7681 elements; the list is deeper than the default limit
  set_option maxRecDepth 100000 in decide +kernel

/-- **The forgery with a known setup secret** (SPEC §4.2, V7): the verifier accepts a proof of
    the false statement `instFalse`, made with the trapdoor `tau` for `f_com` and `pi`. So the
    root disjunct of T3 is necessary. -/
theorem forgery_accepts :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true true true).vk
      instFalse msgsForged = .ok () := by
  -- the fixture's forgery is `forgedLit` (link, `sorry`); the verdict on it is kernel-checked
  rw [msgsForged_eq]
  exact forged_accepts_lit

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
