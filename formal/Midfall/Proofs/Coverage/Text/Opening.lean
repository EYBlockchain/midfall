import Midfall.Proofs.Coverage.Text.Transcript

/-!
# Midfall.Proofs.Coverage.Text.Opening: the opening passes the text test

## Purpose
The multi-point opening can be printed and read back, for every list of point sets. Layer: coverage
(SPEC §3).

## Main definitions
* `OpeningAgree`: the schedule has the memory map's addresses.

## Main statements
* `OpeningAgree.opening`: the block passes the test, around any good segment for `f_eval`.

## Proof strategy
One lemma for each builder of `Midfall/Ir/Blocks/Opening/`. All named words of the opening are at a
fixed distance from `THETA_MPTR`, so one case split over them (`OpeningAgree.adr`) settles their
addresses. Induction on the list of pairs of the last multi-scalar multiplication.

## Assumptions
`OpeningAgree`, proved for the planner's record in `Midfall.Proofs.Coverage.Text.Values`.

## Not covered
The segment that computes `f_eval`: `Midfall.Proofs.Coverage.Text.FEval`.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-- What the opening's schedule has to agree on with the memory map. -/
structure OpeningAgree (m : LayoutPlan) (S : OpeningSchedule) : Prop where
  vk : m.vkMptr = S.vkMptr
  theta : m.thetaMptr = S.thetaMptr
  limb : m.quotientLimbBase = S.limbMptr
  sel : m.selectorAccMptr = S.selMptr

namespace OpeningAgree
variable {S : OpeningSchedule} (A : OpeningAgree m S)
include A

/-- Each named word is at the address its name stands for. -/
theorem adr (w : OpeningWord) : pOk (tab m code cert X) true (S.adr w) = true := by
  have h := A.theta
  cases w <;> simp only [OpeningSchedule.adr, OpeningSchedule.at', OpeningWord.entry,
    LayoutPlan.slot, ThetaSlot.word, LayoutPlan.window, Window.word, h, text_ok]

/-- The words read or written through a name. -/
theorem ld (w : OpeningWord) : pOk (tab m code cert X) true (S.ld w) = true := by
  rw [OpeningSchedule.ld, pOk_load, A.adr]
/-- An entry of a named table has a good address. -/
theorem winA (w : OpeningWord) (i : Nat) :
    pOk (tab m code cert X) true (S.winA w i) = true := by
  simp only [OpeningSchedule.winA, text_ok, A.adr]
/-- So has a load from it. -/
theorem winLd (w : OpeningWord) (i : Nat) :
    pOk (tab m code cert X) true (S.winLd w i) = true := by
  rw [OpeningSchedule.winLd, pOk_load, A.winA]
/-- The address of an evaluation, in the proof or the one the verifier computes. -/
theorem evalAdr (e : EvalRef) : pOk (tab m code cert X) true (S.evalAdr e) = true := by
  cases e
  · rfl
  · exact A.adr _
/-- The load of an evaluation. -/
theorem evalLd (e : EvalRef) : pOk (tab m code cert X) true (S.evalLd e) = true := by
  rw [OpeningSchedule.evalLd, pOk_load, A.evalAdr]

/-- A rotated point is stored where the table says. -/
theorem storeRot (r : Int) : okL (tab m code cert X) true (S.storeRot r) = true := by
  unfold OpeningSchedule.storeRot
  split <;> simp only [OpeningSchedule.winSt, text_ok, A.winA]
/-- One step from a rotated point to the next. -/
theorem stepRot {w : String} (hw : varOk w = true) (r : Int) :
    okL (tab m code cert X) true (S.stepRot w r) = true := by
  simp only [OpeningSchedule.stepRot, text_ok, A.storeRot, hw]
/-- The segment with the rotated points. -/
theorem rotations : okL (tab m code cert X) true S.rotationsPC = true := by
  have h1 : varOk "omega" = true := by simp only [varLit]
  have h2 : varOk "omega_inv" = true := by simp only [varLit]
  simp only [OpeningSchedule.rotationsPC, OpeningSchedule.keyAdr, LayoutPlan.vkSlot, VkSlot.word,
    text_ok, A.ld, A.vk, A.storeRot, A.stepRot h1]
  split <;> simp only [text_ok, A.stepRot h2]

/-- The segment with the powers of `x1`. -/
theorem x1Powers : okL (tab m code cert X) true S.x1PowersPC = true := by
  simp only [OpeningSchedule.x1PowersPC, text_ok, A.ld, A.adr, ite_self]

/-- The start of a point set's sums. -/
theorem seed (P : OpeningSet) : okL (tab m code cert X) true (S.seedPC P) = true := by
  simp only [OpeningSchedule.seedPC, OpeningSchedule.qName, idxName, text_ok, A.evalLd]
/-- The sums of a point set are stored in their table. -/
theorem persist (s : Nat) (P : OpeningSet) :
    okL (tab m code cert X) true (S.persistPC s P) = true := by
  simp only [OpeningSchedule.persistPC, OpeningSchedule.winSt, OpeningSchedule.qName, idxName,
    text_ok, A.winA]
/-- The table of the evaluations' addresses, for a large set. -/
theorem stage (s : Nat) (P : OpeningSet) :
    okL (tab m code cert X) true (S.stagePC s P) = true := by
  simp only [OpeningSchedule.stagePC, text_ok, A.evalAdr]
omit A in
/-- One evaluation is added to its sum. -/
theorem addEval (k : Nat) (e pow : PExpr) : codeOk (tab m code cert X) true
    (OpeningSchedule.addEvalPC k e pow) =
      (pOk (tab m code cert X) true e && pOk (tab m code cert X) true pow) := by
  simp only [OpeningSchedule.addEvalPC, OpeningSchedule.qName, idxName, text_ok]

/-- The segment of one point set. -/
theorem evalSet (s : Nat) (P : OpeningSet) :
    okL (tab m code cert X) true (S.evalSetPC s P) = true := by
  unfold OpeningSchedule.evalSetPC
  split
  · simp only [OpeningSchedule.rolledPC, text_ok, A.stage, A.seed, A.persist, A.winA, addEval,
      ite_self]
  · simp only [OpeningSchedule.unrolledPC, text_ok, A.seed, A.persist, addEval, A.evalLd, A.winLd]

/-! ### The multi-scalar multiplication -/

omit A in
/-- The copy of a point into the frame of the multi-scalar multiplication. -/
theorem codeOk_copyPt (dst : PExpr) (r : RegionName) (i : Nat) (src : PExpr)
    (s : RegionName × Nat) : codeOk (tab m code cert X) true (copyPt dst r i src s) =
      (pOk (tab m code cert X) true dst && pOk (tab m code cert X) true src) := by
  simp only [copyPt, text_ok]
omit A in
/-- One pair, a point and its scalar. -/
theorem okL_pair (fr : MsmFrame) (k : Nat) (src : PExpr) (sl : RegionName × Nat) (e : PExpr) :
    okL (tab m code cert X) true (pairPC fr k src sl e) =
      (pOk (tab m code cert X) true src && pOk (tab m code cert X) true e) := by
  simp only [pairPC, codeOk_copyPt, text_ok]
/-- The scalar of a commitment. -/
theorem scalarOf (s i : Nat) : pOk (tab m code cert X) true (S.scalarOf s i) = true := by
  simp only [OpeningSchedule.scalarOf, idxName, text_ok, A.winLd, ite_self]
/-- The pair of a limb of the quotient, and the step to the next limb's scalar. -/
theorem limb' (fr : MsmFrame) (k j : Nat) :
    okL (tab m code cert X) true (S.limbPC fr k j) = true := by
  simp only [OpeningSchedule.limbPC, OpeningSchedule.linC, idxName, okL_pair, text_ok, A.limb,
    ite_self]
/-- The pair of a simple selector. -/
theorem selector (fr : MsmFrame) (k j a : Nat) :
    okL (tab m code cert X) true (S.selectorPC fr k j a) = true := by
  simp only [OpeningSchedule.selectorPC, OpeningSchedule.linQ, idxName, okL_pair, text_ok, A.sel]
/-- **All pairs**, by induction on their list. -/
theorem pairs (fr : MsmFrame) : ∀ (es : List (Nat × Nat × ComRef)) (k : Nat),
    okL (tab m code cert X) true (S.pairsPC fr k es) = true
  | [], _ => rfl
  | (s, i, c) :: es, k => by
      rw [OpeningSchedule.pairsPC, okL_append, pairs fr es, Bool.and_true]
      cases c with
      | point a => simp only [OpeningSchedule.comPairsPC, okL_pair, text_ok, A.scalarOf]
      | identity => rfl
      | linearization =>
          simp only [OpeningSchedule.comPairsPC, OpeningSchedule.linearizedPC,
            OpeningSchedule.linQ, OpeningSchedule.linC, idxName, text_ok, A.scalarOf, A.limb',
            A.selector]

omit A in
/-- The powers of `x4`. -/
theorem okL_x4Block (n : Nat) (trunc : Bool) {a : Nat} (h : m.slot .fEval = a) (r : RegionName)
    (i : Nat) : okL (tab m code cert X) true (x4BlockPC n trunc a r i) = true := by
  unfold x4BlockPC
  cases trunc
  · simp only [idxName, text_ok, h, Bool.false_eq_true, ite_false]
  · simp only [idxName, text_ok, h, ite_true]

/-- The segment with the last multi-scalar multiplication. -/
theorem finalMsm (site : Nat) (fr : MsmFrame) :
    okL (tab m code cert X) true (S.finalMsmPC site fr) = true := by
  have h4 : m.slot .x4 = S.at' .x4 := by rw [LayoutPlan.slot, A.theta]; rfl
  have hf : m.slot .fEval = S.at' .fEval := by rw [LayoutPlan.slot, A.theta]; rfl
  simp only [OpeningSchedule.finalMsmPC, x4GluePC, idxName, okL_pair, flagCallIfPC, text_ok, A.ld,
    A.winLd, A.adr, A.pairs, okL_x4Block _ _ hf, h4]

/-- The segment with the inputs of the pairing. -/
theorem pairingInputs (site : Nat) :
    okL (tab m code cert X) true (S.pairingInputsPC site) = true := by
  simp only [OpeningSchedule.pairingInputsPC, OpeningSchedule.mulCall, OpeningSchedule.addCall,
    OpeningSchedule.lowAdr, OpeningSchedule.keyAdr, flagCallIfPC, codeOk_copyPt, text_ok, A.ld,
    A.adr, LayoutPlan.vkSlot, VkSlot.word, A.vk]

/-- **The opening**, around the segment that computes `f_eval`. -/
theorem opening (site nf : Nat) {fEval : List PCode}
    (h : okL (tab m code cert X) true fEval = true) :
    codeOk (tab m code cert X) true (S.openingPC site nf fEval) = true := by
  have hb : ∀ b ∈ S.openingBodies site nf fEval, okL (tab m code cert X) true b = true := by
    intro b hb
    simp only [OpeningSchedule.openingBodies, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hb
    rcases hb with ((rfl | rfl) | ⟨q, -, rfl⟩) | rfl | rfl | rfl
    · exact A.rotations
    · exact A.x1Powers
    · exact A.evalSet _ _
    · exact h
    · exact A.finalMsm _ _
    · exact A.pairingInputs _
  simp only [OpeningSchedule.openingPC, openingBanner, subBlockPC, bar, text_ok]
  exact fun q hq => hb _ (List.fst_mem_of_mem_zipIdx hq)
end OpeningAgree

end Midfall.Proofs.Coverage.Text
