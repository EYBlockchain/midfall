import Midfall.Proofs.Coverage.Blocks.Opening
import Midfall.Proofs.Coverage.Sections.OfBuild
import Midfall.Proofs.Coverage.Sections.QuietQuotient
import Midfall.Proofs.Coverage.Sections.Direct.Accepted

/-!
# Midfall.Proofs.Coverage.Sections.Sites: the precompile calls are numbered in order

## Purpose
The soundness theorem names the answer of each precompile call of the main block by a number, so
the assembler refuses a block whose calls are not numbered `0, 1, 2, …` in program order. The
numbers are computed by `MainPlan` (`lagrangeSite`, `openingSite`, `pairingSite`) from the shape of
the plan. This file proves that they are right for every plan: field by field, the record
`SitesOk`. Layer: coverage (SPEC §3, §6).

## Main definitions
None.

## Main statements
* `accValidate_sites`, `lag_sites`, `opening_sites`, `pairing_sites`: how many calls each section
  makes, and that they are numbered in order.
* `sitesOk`: **`SitesOk M` for every main plan whose quotient makes no call.**
* `QuotientOf.sites`: the quotient of a plan makes none, for either option.
* `sitesOk_build`: **`SitesOk` of the main block of every successful `Plan.build`**.

## Proof strategy
The parts of a section between two calls make none (`Quiet`), so the count goes through them. What
is left is computed: a call has the number it is given, and the next part starts after it. The lists
whose length is the circuit's (point sets, pairs) are done by induction. The multi-open's lists of
lines are cut into numbered sub-blocks, which does not change the count (`subBlocks_sites`).

## Assumptions
None: `sitesOk_build` holds for the records of every successful `Plan.build`.

## Not covered
That the calls succeed, or what they return.

## References
`Midfall/Gen/Main.lean` (call numbers); `Midfall/Ir/Code.lean` (`ACode.sites`); SPEC §6;
`docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Proofs.Lowering

/-! ### The accumulator's check -/

/-- The copy of a point makes no call. -/
theorem copyTo_quiet (g : G1Slot) (dst : PExpr) (r : RegionName) (i k f : Nat) :
    (g.copyTo dst r i k f).toACode.Quiet := by simp only [G1Slot.copyTo]; quiet

/-- The decoder of a coordinate makes no call. -/
theorem accCoord_quiet (kind : AccKind) (n : Nat) : Quiet (accCoordPF kind n).body := by
  have h1 : Quiet (accPackingPF (coordWords n)).body := by simp only [accPackingPF]; quiet
  have h2 : Quiet (accShiftedPF kind n).body := by simp only [accShiftedPF]; quiet
  have h3 : Quiet accIsPm1PF.body := by simp only [accIsPm1PF]; quiet
  simp only [accCoordPF]
  quiet

/-- The decoder of a point makes no call. -/
theorem accPoint_quiet (kind : AccKind) (n i : Nat) : Quiet (accPointPF kind n i).body := by
  have := accCoord_quiet kind n
  cases kind <;> simp only [accPointPF, accPointCorePC, accPointWordsPC] <;> quiet

/-- The load of one side of the accumulator makes no call. -/
theorem accLoad_quiet (P : AccPlan) (side : String) (slot : G1Slot) (src : String) :
    Quiet (accLoadPC P side slot src) := by
  have := accPoint_quiet P.kind P.limbs slot.ix
  simp only [accLoadPC]
  quiet

/-- The pairs of the fixed bases make no call. -/
theorem accTails_quiet (P : AccPlan) : Quiet (accTailsPC P) := by
  simp only [accTailsPC, accTailPC, nextPairPC]
  quiet

/-- **The accumulator's validation makes two calls**, one multi-scalar multiplication for each side,
    numbered from `s`. The second is behind two conditions; the count does not depend on them. -/
theorem accValidate_sites (P : AccPlan) (s : Nat) : sitesL (accValidateI P s) s = some (s + 2) := by
  have h1 : Quiet (accSetupPC P) := by
    have := accLoad_quiet P
    simp only [accSetupPC]
    cases P.kind <;> quiet
  have h2 : Quiet (accRhsPC P) := by
    have := accLoad_quiet P
    simp only [accRhsPC]
    cases P.kind <;> quiet
  have h3 : ∀ n, (accRhsPairPC P).toACode.sites n = some n := by
    intro n
    refine ACode.Quiet.sites ?_ n
    have := copyTo_quiet
    simp only [accRhsPairPC, nextPairPC]
    cases P.kind <;> quiet
  have hl : (accLhsMsmPC P s).toACode.sites s = some (s + 1) := by
    have := fun g d r i k f => ACode.Quiet.sites (copyTo_quiet g d r i k f)
    simp only [accLhsMsmPC, flagCallIfPC]
    cases P.kind <;> simp [PCode.toACode, ACode.sites, toACodeL, sitesL, this]
  have hr : sitesL (toACodeL (accRhsMsmPC P (s + 1))) (s + 1) = some (s + 2) := by
    simp [accRhsMsmPC, PCode.toACode, ACode.sites, toACodeL, sitesL]
  simp only [accValidateI, accValidatePF, toACodeL_append, sitesL_append, Quiet.sites h1,
    Quiet.sites h2, Quiet.sites (accTails_quiet P), Option.bind_some, toACodeL, sitesL, hl,
    PCode.toACode, ACode.sites, h3, hr]

/-- **The accumulator's check makes the calls before the Lagrange section**: two with an
    accumulator, none without. -/
theorem acc_sites (M : MainPlan) : sitesL (sec M).acc 0 = some M.lagrangeSite := by
  simp only [sec, MainPlan.accPart, MainPlan.lagrangeSite]
  cases M.acc with
  | none => rfl
  | some A =>
      simp [accPrecheckPC, PCode.toACode, ACode.sites, toACodeL, sitesL, accValidate_sites,
        requireSuccess]


/-! ### The Lagrange section -/

/-- The modular exponentiation of `batch_invert` is one call. -/
theorem frame_sites (t : List Trivia) (p x : String) (rs : RegionName) (j s : Nat) :
    sitesL (toACodeL (modexpFramePC t p x rs j s)) s = some (s + 1) := by
  simp [modexpFramePC, PCode.toACode, ACode.sites, toACodeL, sitesL]

/-- **`batch_invert` has two calls in its text**: the one of the path for a single input, and the
    one of the general path. One of them runs. -/
theorem batch_sites (b : BatchAt) : sitesL (batchInvertI b) b.s = some (b.s + 2) := by
  have h1 : sitesL (toACodeL (batchOnePC b)) b.s = some (b.s + 1) := by
    simp [batchOnePC, toACodeL_append, sitesL_append, frame_sites, PCode.toACode, ACode.sites,
      toACodeL, sitesL, failLeavePC]
  have h2 : ∀ i n, sitesL (toACodeL (batchFwdPC b i)) n = some n := fun i => Quiet.sites (by
    simp only [batchFwdPC]; quiet)
  have h3 : ∀ i n, sitesL (toACodeL (batchBwdPC b i)) n = some n := fun i => Quiet.sites (by
    simp only [batchBwdPC]; quiet)
  have h4 : ∀ f : Nat → Nat → Option Nat, (∀ i n, f i n = some n) → ∀ k i n,
      loopSites f (fun _ n => some n) k i n = some n := fun f hf =>
    loopSites_id _ _ hf fun _ _ => rfl
  simp [batchInvertI, batchInvertPF, toACodeL_append, sitesL_append, frame_sites, PCode.toACode,
    ACode.sites, toACodeL, sitesL, failLeavePC, h1, h4 _ h2, h4 _ h3]

/-- **The Lagrange section makes two calls**, those of `batch_invert`. -/
theorem lag_sites (P : LagrangePlan) (s : Nat) :
    sitesL (toACodeL (lagrangePC P s)) s = some (s + 2) := by
  have h1 : Quiet (xPowPC P) := by simp only [xPowPC]; quiet
  have h2 : Quiet (lagrangeValuesPC P) := by simp only [lagrangeValuesPC, overTablePC]; quiet
  have h3 : Quiet (lBlindPC P) := by simp only [lBlindPC]; quiet
  have h4 : Quiet (instanceEvalPC P) := by simp only [instanceEvalPC]; quiet
  have h5 : Quiet (lagrangeResultsPC P) := by simp only [lagrangeResultsPC]; quiet
  have h6 : sitesL (toACodeL (denominatorsPC P s)) s = some (s + 2) := by
    have ht : ∀ f n, (∀ e, (f e).toACode.Quiet) →
        (overTablePC P f).toACode.sites n = some n := by
      intro f n hf
      refine ACode.Quiet.sites ?_ n
      simp only [overTablePC]; quiet
    have hq := fun n => ht (fun e => .store (pv "mptr") "data" (P.tab e)
      (.op3 .addmod (pv "x") (.op2 .sub (pv "r") (pv "pow_of_omega")) (pv "r"))) n fun _ => trivial
    have hb : sitesL (batchInvertI (P.batchAt s)) s = some (s + 2) := batch_sites (P.batchAt s)
    simp only [denominatorsPC, toACodeL_append, sitesL_append]
    by_cases hn : P.numInstances = 0 <;>
    simp [hn, PCode.toACode, ACode.sites, toACodeL, sitesL, hq, hb]
  simp [lagrangePC, lagrangeBlockPC, toACodeL_append, sitesL_append, PCode.toACode, ACode.sites,
    toACodeL, sitesL, Quiet.sites h1, Quiet.sites h2, Quiet.sites h3, Quiet.sites h4,
    Quiet.sites h5, h6, requireSuccess]

/-! ### The final pairing -/

/-- **The final pairing's calls are numbered in order**: with an accumulator the four of the
    batching, then the pairing; without, the pairing alone. -/
theorem pairing_sites (P : PairingPlan) (a : Bool) (s : Nat) :
    (sitesL (toACodeL (finalPairingPC P a s)) s).isSome := by
  have h1 : ∀ i j n, sitesL (ecPairingI P i j n) n = some (n + 1) := fun i j n => by
    simp [ecPairingI, ecPairingPF, PCode.toACode, ACode.sites, toACodeL, sitesL]
  have h2 : ∀ (g : G1Slot) (dst : PExpr) (r : RegionName) (i k f n : Nat),
    (g.copyTo dst r i k f).toACode.sites n = some n := fun g d r i k f =>
      ACode.Quiet.sites (copyTo_quiet g d r i k f)
  have h3 : ∀ b k a t n, sitesL (toACodeL (foldAccPC b k a t n)) n = some (n + 2) := by
    intro b k a t n
    simp [foldAccPC, flagCallIfPC, PCode.toACode, ACode.sites, toACodeL, sitesL, h2]
  cases a <;> simp [finalPairingPC, accBatchPC, requireSuccess, toACodeL_append, sitesL_append,
    PCode.toACode, ACode.sites, toACodeL, sitesL, h1, h2, h3]


/-! ### The multi-open -/

/-- The copy of a point in the multi-open makes no call. -/
theorem copyPt_sites (d : PExpr) (r : RegionName) (i : Nat) (e : PExpr) (q : RegionName × Nat)
    (n : Nat) : (copyPt d r i e q).toACode.sites n = some n := rfl

/-- **The evaluation of one point set makes one call**, the inversion, for a set of any size. -/
theorem set_sites (P : FEvalPlan) (s off site : Nat) (ix : List Nat) :
    (setPC P s off site ix).toACode.sites site = some (site + 1) := by
  have h0 : hornerPC.toACode.Quiet := by simp only [hornerPC]; quiet
  have h1 : Quiet (dxPC ix) := by simp only [dxPC]; quiet
  have h2 : Quiet (lbasisPC ix) := by simp only [lbasisPC, lbasisStepsPC]; quiet
  have h3 : Quiet (prefixPC ix.length) := by simp only [prefixPC]; quiet
  have h4 : Quiet (backPC ix.length) := by simp only [backPC]; quiet; simp only [backStepPC]; quiet
  have h5 : Quiet (denPC ix.length) := by simp only [denPC]; quiet
  have h6 : Quiet (termsPC P s off ix.length) := by
    simp only [termsPC]; quiet; simp only [termPC]; quiet
  have h7 := fun n => ACode.Quiet.sites h0 n
  simp only [setPC]
  split <;> simp [onePC, manyPC, toACodeL_append, sitesL_append, PCode.toACode, ACode.sites,
    toACodeL, sitesL, si_sites, h7, Quiet.sites h1, Quiet.sites h2, Quiet.sites h3,
    Quiet.sites h4, Quiet.sites h5, Quiet.sites h6]

/-- The evaluations of the point sets make one call each. They are printed from the last set to the
    first, and numbered in that order. -/
theorem sets_sites (P : FEvalPlan) : ∀ (l : List (List Nat)) (s off site : Nat),
    sitesL (toACodeL (setsPC P s off site l)) site = some (site + l.length)
  | [], _, _, _ => rfl
  | ix :: l, s, off, site => by
      simp [setsPC, toACodeL_append, sitesL_append, toACodeL, sitesL, sets_sites P l, set_sites]
      omega

/-- **The evaluation of `f` makes one call for each point set.** -/
theorem fEval_sites (P : FEvalPlan) (site : Nat) :
    sitesL (toACodeL (fEvalBodyPC P site)) site = some (site + P.sets.length) := by
  have h1 : Quiet (fHeadPC P) := by simp only [fHeadPC]; quiet
  simp [fEvalBodyPC, toACodeL_append, sitesL_append, toACodeL, sitesL, sets_sites, PCode.toACode,
    ACode.sites, Quiet.sites h1]

section
variable (S : OpeningSchedule)

/-- The store of a rotation's point makes no call. -/
theorem storeRot_quiet (r : Int) : Quiet (S.storeRot r) := by
  simp only [OpeningSchedule.storeRot, OpeningSchedule.winSt]
  split <;> quiet

/-- The sub-block of the rotations makes no call. -/
theorem rot_quiet : Quiet S.rotationsPC := by
  have := storeRot_quiet S
  simp only [OpeningSchedule.rotationsPC, OpeningSchedule.stepRot]
  quiet

/-- The sub-block of the powers of `x1` makes no call. -/
theorem x1_quiet : Quiet S.x1PowersPC := by
  simp only [OpeningSchedule.x1PowersPC]
  quiet

/-- The sub-block of a set's batched evaluations makes no call, in both forms. -/
theorem evalSet_quiet (s : Nat) (P : OpeningSet) : Quiet (S.evalSetPC s P) := by
  simp only [OpeningSchedule.evalSetPC, OpeningSchedule.rolledPC, OpeningSchedule.unrolledPC,
    OpeningSchedule.stagePC, OpeningSchedule.seedPC, OpeningSchedule.persistPC,
    OpeningSchedule.addEvalPC, OpeningSchedule.winSt]
  quiet

/-- A pair of the multi-scalar multiplication makes no call. -/
theorem pair_quiet (fr : MsmFrame) (k : Nat) (e : PExpr) (sl : RegionName × Nat) (v : PExpr) :
    Quiet (pairPC fr k e sl v) := by simp only [pairPC, copyPt]; quiet

/-- The pairs of the linearized commitment make no call. -/
theorem linearized_quiet (fr : MsmFrame) (k : Nat) (e : PExpr) : Quiet (S.linearizedPC fr k e) := by
  have := pair_quiet
  simp only [OpeningSchedule.linearizedPC, OpeningSchedule.selectorPC]
  quiet
  simp only [OpeningSchedule.limbPC]
  quiet

/-- The pairs of all commitments make no call. -/
theorem pairs_quiet (fr : MsmFrame) : ∀ (es : List (Nat × Nat × ComRef)) (k : Nat),
    Quiet (S.pairsPC fr k es)
  | [], _ => quiet_nil
  | (s, i, c) :: es, k => by
      have := pairs_quiet fr es
      have := pair_quiet
      have := linearized_quiet S
      cases c <;> simp only [OpeningSchedule.pairsPC, OpeningSchedule.comPairsPC] <;> quiet

/-- The powers of `x4` and the value `v` make no call. -/
theorem x4_quiet (n : Nat) (t : Bool) (a : Nat) (r : RegionName) (i : Nat) :
    Quiet (x4BlockPC n t a r i) := by
  simp only [x4BlockPC]; quiet

/-- The sub-block of the final commitment makes one call, the multi-scalar multiplication. -/
theorem msm_sites (site : Nat) : sitesL (toACodeL (S.finalMsmPC site)) site = some (site + 1) := by
  have h1 := pairs_quiet S S.msmFrame S.entries 0
  have h2 := x4_quiet
  have h3 := pair_quiet
  simp [OpeningSchedule.finalMsmPC, toACodeL_append, sitesL_append, toACodeL, sitesL,
    PCode.toACode, ACode.sites, x4GluePC, flagCallIfPC, Quiet.sites h1,
    Quiet.sites (h2 _ _ _ _ _), Quiet.sites (h3 _ _ _ _ _)]

/-- The sub-block of the pairing's inputs makes four calls: two multiplications by a scalar and two
    additions. -/
theorem inputs_sites (site : Nat) :
    sitesL (toACodeL (S.pairingInputsPC site)) site = some (site + 4) := by
  simp [OpeningSchedule.pairingInputsPC, OpeningSchedule.mulCall, OpeningSchedule.addCall,
    toACodeL, sitesL, PCode.toACode, ACode.sites, flagCallIfPC, copyPt_sites]

/-- Cutting a list of lines into numbered sub-blocks does not change the count. -/
theorem subBlocks_sites : ∀ (bs : List (List PCode)) (k n : Nat),
    sitesL (toACodeL ((bs.zipIdx k).map fun (b, i) => subBlockPC (i + 1) b)) n =
      sitesL (toACodeL bs.flatten) n
  | [], _, _ => rfl
  | b :: bs, k, n => by
      simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, toACodeL_append, sitesL_append,
        toACodeL, sitesL, subBlockPC, PCode.toACode, ACode.sites]
      cases sitesL (toACodeL b) n with
      | none => rfl
      | some m => exact subBlocks_sites bs (k + 1) m

/-- **The multi-open makes `nf + 5` calls**, for a body of the evaluation of `f` that makes `nf`:
    those, the multi-scalar multiplication, and the four of the pairing's inputs. -/
theorem opening_sites (site nf : Nat) (body : List PCode)
    (hb : sitesL (toACodeL body) site = some (site + nf)) :
    (S.openingPC site nf body).toACode.sites site = some (site + nf + 5) := by
  have h1 : Quiet ((S.sets.zipIdx.map fun (P, s) => S.evalSetPC s P).flatten) := by
    have := evalSet_quiet S
    rw [← List.flatMap_def]
    quiet
  simp only [OpeningSchedule.openingPC, PCode.toACode, ACode.sites]
  rw [subBlocks_sites]
  simp [OpeningSchedule.openingBodies, toACodeL_append, sitesL_append,
    Quiet.sites (rot_quiet S), Quiet.sites (x1_quiet S), Quiet.sites h1,
    hb, msm_sites, inputs_sites]
end

/-! ### The main block -/

/-- **The precompile calls of every main plan are numbered in order**, when its quotient makes none
    (`QuotientOf.sites` for the planner's, with either option). The other fields of the
    plan are arbitrary: nothing about addresses, sizes or the key is needed. -/
theorem sitesOk (M : MainPlan) (h : ∀ n, sitesL [M.quotient.code.toACode] n = some n) :
    SitesOk M where
  key n := by simp only [sec, sitesL, ACode.Quiet.sites (key_quiet M.key) n]
  acc := acc_sites M
  tr n := by simp only [sec, Quiet.sites (tr_quiet M.transcript) n]
  lag := by simp only [sec, MainPlan.openingSite, lag_sites]
  quot := h
  lin n := by simp only [sec, sitesL, ACode.Quiet.sites (lin_quiet M.lin) n]
  opening := by
    have ho := opening_sites M.opening _ _ _ (fEval_sites M.fEval M.openingSite)
    simp only [sec, sitesL, MainPlan.pairingSite, ho]
  pairing := by simp only [sec, pairing_sites]

/-- **The quotient of a plan makes no precompile call**, whichever way it is computed. -/
theorem _root_.Midfall.Proofs.QuotientOf.sites {H : Hash} {I : GenInput} {z : QuotientSizes}
    {p : Plan} {c : QuotientCode} {Q : QuotientSection} (h : QuotientOf H p c Q)
    (hp : Plan.of I z = .ok p) (n : Nat) : sitesL [Q.code.toACode] n = some n := by
  cases h with
  | vm _ hq hb =>
      obtain ⟨A, inl, nat, perm, ls, ts, tails, hq⟩ := compile_parts hq
      obtain ⟨prog, -, hb⟩ := bind_ok hb
      cases hb
      have := parts_quiet A inl nat perm ls ts tails
      rw [← hq] at this
      change sitesL [(Qvm.quotientBlockPC _ prog _).toACode] n = some n
      simp only [sitesL, quot_sites _ prog _ this n]
  | direct hd => exact direct_sites hp hd n

/-- **Task S12.** The precompile calls of the main block are numbered in order, for the records of
    every successful `Plan.build`. Reading guide:
    * Hypothesis: `Plan.build` returned the records `R` (no condition on the input).
    * Conclusion: one count per section (`SitesOk`), from which `main_sites` gives the numbering of
      the whole block, the test of the assembler.
    * It does not say that the sections are accepted. -/
theorem sitesOk_build {H : Hash} {I : GenInput} {R : Contracts} (h : Plan.build H I = .ok R) :
    SitesOk R.main := by
  obtain ⟨p₀, c, Q, h⟩ := build_inv h
  refine sitesOk _ ?_
  rw [h.main]
  exact h.quot.sites h.plan_of

end Midfall.Proofs.Coverage
