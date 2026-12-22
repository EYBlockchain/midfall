import Midfall.Proofs.Coverage.Sections.Opening.Rolled
import Midfall.Proofs.Coverage.Sections.Opening.FEvalBlock
import Midfall.Proofs.Coverage.Sections.Opening.FinalMsm
import Midfall.Proofs.Coverage.Sections.Opening.PairingInputs

/-!
# Midfall.Proofs.Coverage.Sections.Opening: the multi-open section is accepted

## Purpose
The triple of the multi-open section between its two cuts, for every plan with at most eight point
sets: the field `opening` of `SectionsOk`. The parts are in the folder `Opening/`. Layer: coverage
(SPEC §3, §11).

| Sub-block | Code | File |
| --- | --- | --- |
| 1, 2 | the rotation points; the powers of `x1` | `Opening/Setup.lean` |
| 3 … n+2 | the batched evaluations, one for each set | `Opening/EvalSets.lean`, `Rolled.lean` |
| n+3 | the evaluation of `f` | `Opening/FEval.lean`, `FEvalMany.lean`, `FEvalBlock.lean` |
| n+4 | the last multi-scalar multiplication | `Opening/Pairs.lean`, `FinalMsm.lean` |
| n+5 | the inputs of the pairing | `Opening/PairingInputs.lean` |

The names and the rules they use are in `Opening/Names.lean` and `Kit.lean`; the facts about the
plan are in `Opening/Room.lean`, and their proof in `Opening/PlanSets.lean` and `OfPlan.lean`, on
top of `Midfall/Proofs/Grouping/`.

## Main definitions
None here. `OpenFacts` is in `Opening/Room.lean`.

## Main statements
* `open_ok`: **the multi-open section takes the cut after the linearization to the cut before the
  final pairing.**

## Proof strategy
1. Up to the call of the last multiplication every sub-block keeps one clean lower bound of the cut:
   the names of the cut, the value of `r`, and the slots of `persD` with the selector sums.
2. That call and the three after it are not tested at once: `success` is 0 if one has failed. This
   is the second bound, and the form of the cut at the end.
3. Each sub-block is one block, so its names are gone after it and the next starts from the same
   bound. The number of sub-blocks depends on the plan; the sets are handled by an induction.

## Assumptions
`m.ok = true`, `OpenFacts`, and `hsi`: the helper `scalar_inv` has its signature in the table.

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec
open Open

variable {C : Ctx} {m : MainMap}

/-- The names in scope at the section's cut are names of the fixed list, with `r` and `success`. -/
theorem Open.scope_tNames (T : TranscriptPlan) : Scope (tNames T) :=
  ⟨fun _ hx => mem_allNames hx, List.mem_append_right _ (by decide),
    List.mem_append_right _ (by decide)⟩

/-- **S9. The multi-open section is accepted, for every plan**: from the cut after the linearization
    (everything tested, the selector sums written) to the cut before the final pairing (`success`
    not yet tested, the selector sums forgotten).

    In words: let the check start the section in any state at or above the first cut. It accepts
    every statement, whatever the number of point sets up to eight, of commitments and of rotations
    in them; the state after the section is at or above the second cut.

    Reading guide. `C` is the layout with the table of helpers, `m` the memory map, `M` the record
    of the main block. `cutS L ns sel clean` is the state with the names `ns` in scope, `r` known,
    the payload and `data` written, the selector sums too if `sel`; `clean` says whether all calls
    so far have been tested. `openingPC …` is the section's printed code with its annotations.

    Hypotheses: `h`, `hm`, the layout is the one of `m`, whose regions are in order; `hO`, the facts
    about the record, proved for every plan of at most eight point sets by `OpenFacts.of_plan`;
    `hsi`, the helper `scalar_inv` is in the table (`helpers_lookup`). Used for the field `opening`
    of `SectionsOk`. -/
theorem open_ok (h : IsMain C.L m) (hm : m.ok = true) (M : MainPlan) (hO : OpenFacts C.L m M)
    (hsi : C.F.lookup "scalar_inv" = some (scalarInvPF M.siA 0).sig.2) :
    Acc C none (cutS C.L (tNames M.transcript) true true)
      [(M.opening.openingPC M.openingSite M.fEval.sets.length
        (fEvalBodyPC M.fEval M.openingSite)).toACode]
      (cutS C.L (tNames M.transcript) false false) := by
  have hS := hO.sched h hm
  have hns := scope_tNames M.transcript
  have hsi' : C.F.lookup "scalar_inv" = some (scalarInvPF m.frame 0).sig.2 := hO.frame ▸ hsi
  generalize tNames M.transcript = ns at hns ⊢
  generalize M.openingSite = site
  generalize M.fEval.sets.length = nf
  rw [hO.fEvalEq]
  generalize M.opening = S at hS ⊢
  let cl := cst ns rK (persD C.L true)
  let fl := fst' ns rK (persD C.L true)
  -- the list of sub-blocks, without their comments and numbers
  have hcode : (S.openingPC site nf (fEvalBodyPC (fEvalOf S m.frame) site)).toACode =
      .block ((S.openingBodies site nf (fEvalBodyPC (fEvalOf S m.frame) site)).map fun b =>
        ACode.block (toACodeL b)) := by
    change ACode.block (toACodeL _) = _
    rw [toACodeL_map]
    congr 1
    generalize S.openingBodies site nf (fEvalBodyPC (fEvalOf S m.frame) site) = l
    have key : ∀ (l : List (List PCode)) (k : Nat),
        (l.zipIdx k).map (fun x => (subBlockPC (x.2 + 1) x.1).toACode) =
          l.map fun b => ACode.block (toACodeL b) := by
      intro l
      induction l with
      | nil => intro k; rfl
      | cons b l ih => intro k; rw [List.zipIdx_cons, List.map_cons, ih, List.map_cons]; rfl
    exact key l 0
  rw [hcode]
  have hsets : Acc C none cl ((S.sets.zipIdx.map fun (P, s) => S.evalSetPC s P).map fun b =>
      ACode.block (toACodeL b)) cl := by
    have key : ∀ l : List (List PCode), (∀ b ∈ l, Acc1 C none cl (.block (toACodeL b)) cl) →
        Acc C none cl (l.map fun b => ACode.block (toACodeL b)) cl := by
      intro l
      induction l with
      | nil => exact fun _ => Acc.nil (SLe.refl _ _)
      | cons b l ih =>
          intro h
          exact Acc.cons (h b List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine key _ fun b hb => ?_
    obtain ⟨⟨P, s⟩, hP, rfl⟩ := List.mem_map.mp hb
    exact evalSet_ok hS hns (zip_mem hP)
  have hbody : Acc C none cl ((S.openingBodies site nf (fEvalBodyPC (fEvalOf S m.frame) site)).map
      fun b => ACode.block (toACodeL b)) fl := by
    simp only [OpeningSchedule.openingBodies, List.map_append]
    refine Acc.append (Acc.append (Acc.cons (rotations_ok hS hns) (Acc.cons (x1Powers_ok hS hns)
      (Acc.nil (SLe.refl _ _)))) hsets) ?_
    exact Acc.cons (fEval_ok hS hsi' hns site) (Acc.cons (finalMsm_ok hS hns _)
      (Acc.cons (pairingInputs_ok hS hns _) (Acc.nil (SLe.refl _ _))))
  have hblock := blockF hbody rfl [] rfl hns.r hns.success rfl (DLe.refl _ (persD C.L true))
  exact Acc.cons hblock (Acc.nil (cutS_mono h hm ns true false))

end Midfall.Proofs.Coverage
