import Midfall.Proofs.Algebra.Stages.Garbage.Early
import Midfall.Proofs.Algebra.Stages.Opening.EvalLoop

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Late: what the Lagrange block and the opening write

## Purpose
The Lagrange block, the linearization and the sub-blocks of the opening have no `return`, and each
writes only the words of `data` that its builder names. `Middle.lean` uses the second fact. Layer:
algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `SectionsRetFree`: no section before the verdict has a `return`.

## Main statements
* `lagrange_only`, `lin_only`, `rotations_only`, `x1Powers_only`, `evalSet_only`, `fEval_only`,
  `finalMsm_only`, `pairingInputs_only`: the words written in `data`, for any set `S` that has
  them.
* `sections_retFree`: **no section before the verdict has a `return`.**

## Proof strategy
One lemma for each builder, computed by the tactic `only_in`. Each states the set `S` by its
elements: `S` holds on the words that the builder stores to. For `sections_retFree`, `S` is
everything; for `mid_slots` (`Middle.lean`) it is a window of the memory map.

## Assumptions
None: every plan, whatever its addresses. In particular two sections may write the same words.

## Not covered
The quotient's block (`QuotientWrites.lean`).

## References
`Ir/Blocks/Lagrange.lean`, `Ir/Blocks/BatchInvert.lean`, `Ir/Blocks/Linearization.lean`,
`Ir/Blocks/Opening/*.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Ir
open Midfall.Gen (Plan)

variable {S : ℕ → Prop}

/-! ### The Lagrange block -/

/-- The frame of a modular exponentiation is not in `data` when its region is not. -/
theorem modexpFrame_only {rs : RegionName} (hs : rs ≠ "data") (t : List Trivia) (q x : String)
    (j s : ℕ) : Only S (modexpFramePC t q x rs j s) := by
  simp only [modexpFramePC]; only_in

/-- **`batch_invert` writes its inputs**, and its scratch, which is in another region: for inputs in
    `data`, the `n` words from `b.i` on. -/
theorem batchInvert_only (b : BatchAt) (hs : b.rs ≠ "data") (hn : 2 ≤ b.n)
    (h : ∀ j < b.n, S (b.i + j)) : OnlyInL S (batchInvertI b) := by
  have hf := fun t q x j s => modexpFrame_only (S := S) hs t q x j s
  have h0 : S b.i := h 0 (by omega)
  have h1 : S (b.i + 1) := h 1 (by omega)
  have hb : ∀ t < b.fwd, S (b.i + (b.n - 1) - t) := fun t ht => by
    unfold BatchAt.fwd at ht
    have := h (b.n - 1 - t) (by omega)
    rwa [show b.i + (b.n - 1) - t = b.i + (b.n - 1 - t) by omega]
  have hone : Only S (batchOnePC b) := by
    simp only [batchOnePC, failLeavePC]; only_in
  have hfwd : ∀ t, Only S (batchFwdPC b t) := fun t => by simp only [batchFwdPC]; only_in
  have hbwd : ∀ t < b.fwd, Only S (batchBwdPC b t) := fun t ht => by
    have := hb t ht
    simp only [batchBwdPC]; only_in
  simp only [batchInvertI, batchInvertPF, failLeavePC]
  only_in
  exact hbwd

/-- **The Lagrange block writes its table and its six results**: words `0 … N` of the table, `N`
    being the number of denominators, and words `0 … 5`, where the results go. -/
theorem lagrange_only (P : LagrangePlan) (s : ℕ) (h : ∀ e ≤ max P.den 5, S (P.tab e)) :
    Only S (lagrangePC P s) := by
  have hd : 1 ≤ P.den := by unfold LagrangePlan.den; split <;> omega
  have hlt : ∀ e < P.den, S (P.tab e) := fun e he => h e (by omega)
  have hN : S (P.tab P.den) := h _ (by omega)
  have h1 : Only S (xPowPC P) := by simp only [xPowPC]; only_in
  have h2 : Only S (lagrangeValuesPC P) := by
    simp only [lagrangeValuesPC, overTablePC]; only_in
    exact fun e he => hlt e he
  have h3 : Only S (lBlindPC P) := by simp only [lBlindPC]; only_in
  have h4 : Only S (instanceEvalPC P) := by simp only [instanceEvalPC]; only_in
  have h5 : Only S (lagrangeResultsPC P) := by
    have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega)
    have := h 3 (by omega); have := h 4 (by omega); have := h 5 (by omega)
    simp only [lagrangeResultsPC]; only_in
  have h6 : OnlyInL S (batchInvertI (P.batchAt s)) :=
    batchInvert_only _ (by simp [LagrangePlan.batchAt]) (by simp only [LagrangePlan.batchAt]; omega)
      fun j hj => by
        simp only [LagrangePlan.batchAt] at hj ⊢
        have := h j (by omega)
        simpa [LagrangePlan.tab] using this
  have h7 : Only S (denominatorsPC P s) := by
    simp only [denominatorsPC, overTablePC]; only_in
    exact fun e he => hlt e he
  simp only [lagrangePC, lagrangeBlockPC, requireSuccess]
  only_in

/-- **The Lagrange block has no `return`**, for every plan of it. -/
theorem lagrange_any (P : LagrangePlan) (s : ℕ) : Only anyIx (lagrangePC P s) :=
  lagrange_only P s fun _ _ => any_ix _

/-! ### The linearization -/

/-- **The linearization writes the two words at `QUOTIENT_MPTR`.** -/
theorem lin_only (P : LinPlan) (h0 : S (dataIx P.dataBase P.quotMptr))
    (h1 : S (dataIx P.dataBase P.quotMptr + 1)) : OnlyIn S (linearizationPC P).toACode := by
  simp only [linearizationPC]; only_in

/-! ### The opening -/

section
variable (O : OpeningSchedule)

/-- Sub-block 1 writes one word for each distinct rotation. -/
theorem rotations_only (h : ∀ k < O.distinctRots.length, S (O.ix .rotPoints + k)) :
    Only S O.rotationsPC := by
  have hs : ∀ r, Only S (O.storeRot r) := fun r => by
    simp only [OpeningSchedule.storeRot, OpeningSchedule.winSt]
    split
    · rename_i k hk
      have := h k (List.findIdx?_eq_some_iff_getElem.mp hk).1
      only_in
    · exact only_nil
  simp only [OpeningSchedule.rotationsPC, OpeningSchedule.stepRot]
  only_in

/-- Sub-block 2 writes one word for each power of `x1`, and always the first. -/
theorem x1Powers_only (h : ∀ k < max 1 O.x1Count, S (O.ix .x1Powers + k)) :
    Only S O.x1PowersPC := by
  have h0 := h 0 (by omega)
  have h1 : ∀ j < O.x1Count - 1, S (O.ix .x1Powers + (j + 1)) := fun j hj => h _ (by omega)
  simp only [OpeningSchedule.x1PowersPC]
  only_in
  exact ⟨h0, fun _ => h1⟩

/-- Sub-block 3 for one point set: one word for each rotation. Its table of addresses is a region
    of its own. -/
theorem evalSet_only (s : ℕ) (P : OpeningSet)
    (h : ∀ k < P.rots.length, S (O.ix .qEvalSet + (O.evalOff s + k))) :
    Only S (O.evalSetPC s P) := by
  have ht := evalTab_ne_data s
  simp only [OpeningSchedule.evalSetPC, OpeningSchedule.rolledPC, OpeningSchedule.unrolledPC,
    OpeningSchedule.stagePC, OpeningSchedule.seedPC, OpeningSchedule.persistPC,
    OpeningSchedule.addEvalPC, OpeningSchedule.winSt]
  only_in
  exact ⟨fun _ => h, fun _ => h⟩

/-- `scalar_inv` writes its frame only. -/
theorem siCall_only (y x : String) (s A : ℕ) : OnlyIn S (siCallPC y x s A).toACode := by
  simp only [siCallPC, siI]; only_in

/-- One point set of the evaluation of `f` writes no word of `data`. -/
theorem fSet_only (P : FEvalPlan) (s off site : ℕ) (ix : List ℕ) :
    OnlyIn S (setPC P s off site ix).toACode := by
  have := siCall_only (S := S)
  have h0 : OnlyIn S hornerPC.toACode := by simp only [hornerPC]; only_in
  have h1 : Only S (dxPC ix) := by simp only [dxPC]; only_in
  have h2 : Only S (lbasisPC ix) := by simp only [lbasisPC, lbasisStepsPC]; only_in
  have h3 : Only S (prefixPC ix.length) := by simp only [prefixPC]; only_in
  have h4 : Only S (backPC ix.length) := by
    simp only [backPC]; only_in; intro i _; simp only [backStepPC]; only_in
  have h5 : Only S (denPC ix.length) := by simp only [denPC]; only_in
  have h6 : Only S (termsPC P s off ix.length) := by
    simp only [termsPC]; only_in; intro i _; simp only [termPC]; only_in
  simp only [setPC]
  split <;> simp only [onePC, manyPC] <;> only_in

/-- All point sets of the evaluation of `f`. -/
theorem fSets_only (P : FEvalPlan) : ∀ (l : List (List ℕ)) (s off site : ℕ),
    Only S (setsPC P s off site l)
  | [], _, _, _ => only_nil
  | ix :: l, s, off, site => by
      have := fSets_only P l
      have := fSet_only (S := S) P
      simp only [setsPC]
      only_in

/-- Sub-block 4 writes the word at `F_EVAL_MPTR`. -/
theorem fEval_only (P : FEvalPlan) (site : ℕ) (h : S (dataIx P.dataA P.fEvalA)) :
    Only S (fEvalBodyPC P site) := by
  have := fSets_only (S := S) P
  simp only [fEvalBodyPC, fHeadPC]
  only_in

/-- A pair of the last multiplication is in its frame. -/
theorem pair_only (fr : MsmFrame) (hf : fr.reg ≠ "data") (k : ℕ) (e : PExpr)
    (sl : RegionName × ℕ) (v : PExpr) : Only S (pairPC fr k e sl v) := by
  simp only [pairPC, copyPt]; only_in

/-- The pairs of all commitments are in the frame. -/
theorem pairs_only (fr : MsmFrame) (hf : fr.reg ≠ "data") :
    ∀ (es : List (ℕ × ℕ × ComRef)) (k : ℕ), Only S (O.pairsPC fr k es)
  | [], _ => only_nil
  | (s, i, c) :: es, k => by
      have := pairs_only fr hf es
      have := pair_only (S := S) fr hf
      have hl : ∀ k j, Only S (O.limbPC fr k j) := fun k j => by
        simp only [OpeningSchedule.limbPC]; only_in
      cases c <;> simp only [OpeningSchedule.pairsPC, OpeningSchedule.comPairsPC,
        OpeningSchedule.linearizedPC, OpeningSchedule.selectorPC] <;> only_in

/-- Sub-block 5 writes the final commitment and the final value. -/
theorem finalMsm_only (site : ℕ) (hc : ∀ j < 4, S (O.ix .finalCom + j)) (hv : S (O.ix .v)) :
    Only S (O.finalMsmPC site) := by
  have := pairs_only (S := S) O O.msmFrame (by simp [OpeningSchedule.msmFrame])
  have := pair_only (S := S) O.msmFrame (by simp [OpeningSchedule.msmFrame])
  have hx : ∀ n t a r i, Only S (x4BlockPC n t a r i) := fun n t a r i => by
    simp only [x4BlockPC]; only_in
  simp only [OpeningSchedule.finalMsmPC, x4GluePC, flagCallIfPC]
  only_in
  exact hc

/-- Sub-block 6 writes the two points of the pairing. -/
theorem pairingInputs_only (site : ℕ) (hl : ∀ j < 4, S (O.ix .pairingLhs + j))
    (hr : ∀ j < 4, S (O.ix .pairingRhs + j)) : Only S (O.pairingInputsPC site) := by
  simp only [OpeningSchedule.pairingInputsPC, OpeningSchedule.mulCall, OpeningSchedule.addCall,
    flagCallIfPC, copyPt]
  only_in
  exact ⟨hl, hr⟩

end

/-! ### No `return` -/

/-- **The opening writes only what its sub-blocks write.** -/
theorem opening_only (p : Plan) (site : ℕ) : OnlyInL anyIx (openingC p site) := by
  rw [openingC_eq]
  have h1 := rotations_only (S := anyIx) p.opening fun _ _ => any_ix _
  have h2 := x1Powers_only (S := anyIx) p.opening fun _ _ => any_ix _
  have h3 : ∀ s P, Only anyIx (p.opening.evalSetPC s P) := fun s P =>
    evalSet_only p.opening s P fun _ _ => any_ix _
  have h4 := fun s => fEval_only (S := anyIx) p.fEval s (any_ix _)
  have h5 := fun s => finalMsm_only (S := anyIx) p.opening s (fun _ _ => any_ix _) (any_ix _)
  have h6 := fun s => pairingInputs_only (S := anyIx) p.opening s (fun _ _ => any_ix _)
    fun _ _ => any_ix _
  have h7 : OnlyInL anyIx (evalSetsC p) := by
    unfold evalSetsC
    generalize p.opening.sets.zipIdx = l
    induction l with
    | nil => simp only [List.flatMap_nil, OnlyInL]
    | cons a l ih =>
        simp only [List.flatMap_cons, evalSetC, List.cons_append, List.nil_append, OnlyInL, OnlyIn,
          toACodeL_only, h3, true_and]
        exact ih
  simp only [OnlyInL, OnlyIn, onlyInL_append, rotationsC, x1PowersC, fEvalC, finalMsmC,
    pairingInputsC, toACodeL_only, h1, h2, h4, h5, h6, h7, and_self]

/-- No section before the verdict has a `return`, but for the quotient's part (`QuotOk.retFree`). -/
structure SectionsRetFree (p : Plan) (s : ℕ) : Prop where
  /-- The accumulator's check. -/
  acc : RetFreeL (accC p)
  /-- The transcript. -/
  transcript : RetFreeL (toACodeL (transcriptPC p.transcript))
  /-- The Lagrange block. -/
  lagrange : RetFreeL (toACodeL (lagrangePC p.lagrange s))
  /-- The linearization. -/
  lin : RetFreeL (toACodeL [linearizationPC p.lin])
  /-- The opening. -/
  opening : RetFreeL (openingC p s)
  /-- The batching. -/
  batch : RetFreeL (batchC p s)

/-- **No section before the verdict has a `return`.**

    In words: for every plan the code of the accumulator's check, the transcript, the Lagrange
    block, the linearization, the opening and the batching has no `return`. (For the quotient's part
    it is `QuotOk.retFree`.)

    Used by `accepted_facts`: a run that returns goes through each of these sections with a normal
    end. -/
theorem sections_retFree (p : Plan) (s : ℕ) : SectionsRetFree p s := by
  have hn : OnlyIn anyIx (linearizationPC p.lin).toACode := lin_only p.lin (any_ix _) (any_ix _)
  refine ⟨(acc_only p).retFree, transcript_retFree p.transcript,
    ((toACodeL_only _).2 (lagrange_any _ s)).retFree, OnlyInL.retFree (S := anyIx) ?_,
    (opening_only p s).retFree, OnlyInL.retFree (S := anyIx) ?_⟩
  · simp only [toACodeL, OnlyInL, and_true]; exact hn
  · unfold batchC
    split
    · simp only [OnlyInL, and_true]; exact accBatch_only _ _
    · simp only [OnlyInL]

end Midfall.Proofs.Algebra.Stages
