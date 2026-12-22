import Midfall.Proofs.Coverage.Text.Code

/-!
# Midfall.Proofs.Coverage.Text.Shell: the helper functions and the small blocks pass the text test

## Purpose
One lemma for each builder of `Midfall/Ir/Helpers.lean`, `Ir/Blocks/Shell.lean`, `AbiShape.lean`,
`VkLoad.lean` and `Final.lean`: its tree can be printed and read back. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `codeOk_vkLoad`: the block that loads the key.
* `fnOk_scalarInv`, `fnOk_squeeze`, `fnOk_batchInvert`, …: the helper functions.
* `okL_guard`, `okL_abiGuard`, `okL_probe`, `okL_final`: the guards, the deployment test, the
  return.

## Proof strategy
`simp` with the set `text_ok` goes through the builder. What is left are the constants that are
printed by name: for each one, the address in the builder's record is the constant's value. These
equations are the hypotheses.

## Assumptions
The hypotheses: a record has the memory map's addresses. `Midfall.Proofs.Coverage.Text.Main` proves
them for the records of the planner.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-- The guard. -/
theorem okL_layoutGuard {low : Nat} (h : m.low = low) :
    okL (tab m code cert X) true (layoutGuardPC low) = true := by
  simp only [layoutGuardPC, text_ok, h]

/-- The guard of the layout mode: none for `.pin`. -/
theorem okL_guard : ∀ {mode : Spec.LayoutMode}, m.low = Spec.lowBase mode →
    okL (tab m code cert X) true (guardPC mode) = true
  | .pin, _ => rfl
  | .raised, h => okL_layoutGuard h

/-- The deployment test of the precompiles. -/
theorem okL_probe (P : ProbePlan) (s : Nat) :
    okL (tab m code cert X) true (probePC P s) = true := by
  simp only [probePC, zeroLoop, requireInfinity, text_ok]

/-- The guard on the shape of the calldata, if the number of public inputs is where the constant
    says. -/
theorem okL_abiGuard {n : Nat} (h : m.numInstanceCptr = n) :
    okL (tab m code cert X) true (abiGuardPC n) = true := by
  simp only [abiGuardPC, text_ok, h]

/-- The return, if the scratch region starts where the constant says. -/
theorem okL_final {rA : Nat} (h : m.low = rA) :
    okL (tab m code cert X) true (finalPC rA) = true := by
  simp only [finalPC, text_ok, h]

/-- The function `scalar_inv`. -/
theorem fnOk_scalarInv (A s : Nat) : fnOk (tab m code cert X) (scalarInvPF A s) = true := by
  simp only [scalarInvPF, bar, text_ok]
/-- The function `transcript_init`. -/
theorem fnOk_transcriptInit {tm : Nat} (h : m.low = tm) :
    fnOk (tab m code cert X) (transcriptInitPF tm) = true := by
  simp only [transcriptInitPF, text_ok, h]
/-- The function that absorbs a word. -/
theorem fnOk_commonWord (i : Nat) : fnOk (tab m code cert X) (commonWordPF i) = true := by
  simp only [commonWordPF, text_ok]
/-- The function that absorbs a point. -/
theorem fnOk_g1 (i : Nat) : fnOk (tab m code cert X) (g1PF i) = true := by
  simp only [g1PF, rangeP, text_ok]
/-- The function that squeezes a challenge. -/
theorem fnOk_squeeze {tm : Nat} (h : m.low = tm) (w : Nat) (rc : RegionName) (ic : Nat) :
    fnOk (tab m code cert X) (squeezePF tm w rc ic) = true := by
  simp only [squeezePF, text_ok, h]

/-- The function `batch_invert`. -/
theorem fnOk_batchInvert (b : BatchAt) : fnOk (tab m code cert X) (batchInvertPF b) = true := by
  simp only [batchInvertPF, batchOnePC, modexpFramePC, failLeavePC, batchFwdPC, batchBwdPC, text_ok]
/-- **The block that loads the key**, if its record has the addresses, the lengths and the two
    hashes that the constants declare. -/
theorem codeOk_vkLoad {P : VkLoadPlan} (hv : m.vkMptr = P.vkA) (hw : m.payloadWords = P.words)
    (hc : code = P.codehash) (hq : cert = P.certHash) (hl : proofCptr - 32 = P.proofLenC)
    (hn : m.numInstanceCptr = P.numInstanceC) (hi : m.instanceCptr = P.instanceC) :
    codeOk (tab m code cert X) true (vkLoadPC P) = true := by
  simp only [vkLoadPC, vkBanner, vkKeyPC, vkHeaderPC, vkAbiPC, headerEq, foldSuccess,
    requireSuccess, bar, LayoutPlan.vkSlot, VkSlot.word, text_ok, hv, hw, hc, hq, hl, hn, hi]
/-- The call that checks the accumulator, whatever the checked code it stands for. -/
theorem okL_accPrecheck (inst : List ACode) :
    okL (tab m code cert X) true (accPrecheckPC inst) = true := by
  simp only [accPrecheckPC, requireSuccess, text_ok]

end Midfall.Proofs.Coverage.Text
