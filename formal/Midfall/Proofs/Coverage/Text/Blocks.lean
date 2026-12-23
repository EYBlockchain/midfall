import Midfall.Proofs.Coverage.Text.Code

/-!
# Midfall.Proofs.Coverage.Text.Blocks: the short blocks pass the text test

## Purpose
The linearization, the Lagrange block, the pairing and the functions for the accumulator can be
printed and read back. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `codeOk_lin`, `okL_lagrange`, `okL_finalPairing`, `okL_rAndSuccess`: the blocks.
* `fnOk_ecPairing`, `fnOk_accHelpers`: the helper functions.

## Proof strategy
As in `Midfall.Proofs.Coverage.Text.Shell`. The accumulator's comments have numbers in hexadecimal,
which are plain (`plain_hexText`).

## Assumptions
The hypotheses: a record has the memory map's addresses.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-- **The linearization**, if the constants `X_MPTR` and `QUOTIENT_MPTR` have its addresses. -/
theorem codeOk_lin {p : LinPlan} (hx : m.slot .x = p.xMptr) (hq : m.slot .quotient = p.quotMptr) :
    codeOk (tab m code cert X) true (linearizationPC p) = true := by
  simp only [linearizationPC, bar, text_ok, hx, hq]

/-- **The Lagrange block**, if its record has the memory map's addresses. -/
theorem okL_lagrange {P : LagrangePlan} (hv : m.vkMptr = P.vkMptr) (ht : m.thetaMptr = P.thetaMptr)
    (hi : m.instanceCptr = P.instanceCptr) (hb : m.selectorAccMptr = P.batchInvMptr) (s : Nat) :
    okL (tab m code cert X) true (lagrangePC P s) = true := by
  simp only [lagrangePC, lagrangeBlockPC, xPowPC, denominatorsPC, lagrangeValuesPC, lBlindPC,
    instanceEvalPC, lagrangeResultsPC, overTablePC, LagrangePlan.xNE, LagrangePlan.entryE,
    LagrangePlan.xN, LagrangePlan.at', requireSuccess, bar, LayoutPlan.slot, ThetaSlot.word,
    LayoutPlan.vkSlot, VkSlot.word, text_ok, hv, ht, hi, hb, ite_self]

/-- The function `ec_pairing`. -/
theorem fnOk_ecPairing {P : PairingPlan} (hv : m.vkMptr = P.vkMptr) (il ir s : Nat) :
    fnOk (tab m code cert X) (ecPairingPF P il ir s) = true := by
  simp only [ecPairingPF, LayoutPlan.vkSlot, VkSlot.word, text_ok, hv]

/-- A point's slot is copied under its name, with or without spaces for the alignment. -/
@[text_ok] theorem codeOk_copyTo (g : G1Slot) (dst : PExpr) (r : RegionName) (i k f : Nat) :
    codeOk (tab m code cert X) true (g.copyTo dst r i k f) =
      (pOk (tab m code cert X) true dst && pOk (tab m code cert X) true g.e) := by
  unfold G1Slot.copyTo
  split <;> split <;> simp only [text_ok]

/-- A point's slot is written as its name. -/
@[text_ok] theorem pOk_e {T : Table} {cm : Bool} (g : G1Slot) :
    pOk T cm g.e = fmtOk T g.addr (.name g.name) := rfl

/-- **The last pairing**, with and without an accumulator. -/
theorem okL_finalPairing {P : PairingPlan} (ht : m.thetaMptr = P.thetaMptr) (hasAcc : Bool)
    (s : Nat) : okL (tab m code cert X) true (finalPairingPC P hasAcc s) = true := by
  simp only [finalPairingPC, accBatchPC, foldAccPC, flagCallIfPC,
    pairingLhsSlot, pairingRhsSlot, accLhsSlot, accRhsSlot, thetaG1,
    requireSuccess, LayoutPlan.slot, ThetaSlot.word, text_ok, ht, ite_self]

/-! ### Accumulator -/

/-- The word `true`. -/
@[text_ok] theorem fmtOk_true : fmtOk (tab m code cert X) 1 (.name "true") = true := rfl

/-- The functions that decode an accumulator, for both kinds. -/
theorem fnOk_accDecoders (kind : AccKind) (n i : Nat) :
    ∀ f ∈ accDecodersPF kind n i, fnOk (tab m code cert X) f = true := by
  cases kind <;>
  simp only [accDecodersPF, accShiftedPF, accDecodeNote, Comments.Accumulator.decodePointPair,
    Comments.Accumulator.decodePointAndScalar, accIsPm1PF, accPackingPF, accCoordPF,
    accPointPF, accPointWordsPC, accPointCorePC, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, text_ok]

/-- A number in hexadecimal, in a comment. -/
theorem plain_hexText (n : Nat) : plain (hexText n) = true := by
  unfold hexText
  simp only [plain_append, plainLit, Bool.true_and]
  split
  · exact plain_hexDigits n
  · rw [plain_append, plain_hexDigits]; decide

/-- One tail of the accumulator: comments with numbers, and unrolled pairs. -/
theorem okL_accTail (P : AccPlan) (t base : Nat) (neg : Bool) :
    okL (tab m code cert X) true (accTailPC P t base neg) = true := by
  simp only [accTailPC, idxName, nextPairPC, plain_hexText, text_ok, ite_self]

/-- The function that checks the accumulator. -/
theorem fnOk_accValidate {P : AccPlan} (ht : m.thetaMptr = P.thetaMptr)
    (hi : m.instanceCptr = P.instanceCptr) (s : Nat) :
    fnOk (tab m code cert X) (accValidatePF P s) = true := by
  have hT : okL (tab m code cert X) true (accTailsPC P) = true := by
    unfold accTailsPC
    split
    · rfl
    · simp only [text_ok]
      exact fun t _ => okL_accTail P t _ _
  have hN : (accRhsNote P).all (triviaOk true) = true := by
    unfold accRhsNote
    split
    · simp only [text_ok]
    · split <;> simp only [text_ok]
  simp only [accValidatePF, accSetupPC, accLoadPC, accLhsMsmPC, accRhsPC, accRhsPairPC, accRhsMsmPC,
    nextPairPC, flagCallIfPC, AccPlan.lhs, AccPlan.rhs, accLhsSlot, accRhsSlot, thetaG1,
    String.reduceAppend, text_ok, hi, hT]
  cases P.kind <;> simp only [Comments.Accumulator.lhsLayoutPair,
    Comments.Accumulator.lhsLayoutFlag, text_ok, hN, LayoutPlan.slot, ThetaSlot.word, ht]

/-- **All functions for the accumulator**; there are none without one. -/
theorem fnOk_accHelpers {acc : Option AccPlan} (ht : ∀ P, acc = some P → m.thetaMptr = P.thetaMptr)
    (hi : ∀ P, acc = some P → m.instanceCptr = P.instanceCptr) :
    ∀ f ∈ accHelpersPF acc, fnOk (tab m code cert X) f = true := by
  cases acc with
  | none => exact fnOk_accDecoders _ _ _
  | some P =>
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact fnOk_accDecoders _ _ _ f hf
      · rw [List.mem_singleton.1 hf]; exact fnOk_accValidate (ht P rfl) (hi P rfl) 0

/-- The modulus and the flag `success`, after any harmless lines. -/
theorem okL_rAndSuccess {t : List Trivia} (ht : t.all (triviaOk true) = true) :
    okL (tab m code cert X) true (rAndSuccessPC t) = true := by
  simp only [rAndSuccessPC, text_ok, ht]
end Midfall.Proofs.Coverage.Text
