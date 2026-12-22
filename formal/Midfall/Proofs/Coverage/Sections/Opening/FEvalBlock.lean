import Midfall.Proofs.Coverage.Sections.Opening.FEvalMany
import Midfall.Proofs.Coverage.Sections.Opening.EvalSets

/-!
# Midfall.Proofs.Coverage.Sections.Opening.FEvalBlock: the evaluation of `f` is accepted

## Purpose
The triple of the sub-block that evaluates `f`, for every list of point sets that passes the
planner's test. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `fEval_sets`: every set of the plan is a list, not empty, of numbers of distinct rotations.
* `fEval_ok`: **the sub-block keeps the cut.**

## Proof strategy
The sets are printed last first, each in its own block, so all of them have the scope of the
sub-block and the same bound. The evaluations of a set follow those of the sets before it, and
all of them fit the window of 56 words.

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).
`hsi`: the helper `scalar_inv` has its signature in the table.

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/FEval.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-! ### The rotations' numbers -/

/-- The sets' sizes add up to where the evaluations end. -/
theorem sizes_sum (S : OpeningSchedule) (A : Nat) :
    ((fEvalOf S A).sets.map List.length).sum = S.evalOff S.sets.length := by
  simp [fEvalOf, rotIndices, OpeningSchedule.evalOff, Function.comp_def]

/-- **What the sets of the plan are**: not empty, and lists of numbers of distinct rotations. -/
theorem fEval_sets (hS : Sched C m S) {A : Nat} {ix : List Nat} (h : ix ∈ (fEvalOf S A).sets) :
    1 ≤ ix.length ∧ ∀ j < ix.length, ix.getD j 0 < S.distinctRots.length := by
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp h
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hrs
  obtain ⟨h0, -⟩ := set_facts hS hP
  refine ⟨by rw [List.length_map]; exact h0, fun j hj => ?_⟩
  rw [List.length_map] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  exact List.idxOf_lt_length_iff.mpr 
    (((distinctRots_spec S).2 _).mpr ⟨P, hP, List.getElem_mem hj⟩)

/-! ### The sets -/

/-- The scope at the end of a set's block is the scope around it with names in front. -/
theorem endNs_append (n : Nat) (hd : List String) : ∃ xs, endNs n hd = xs ++ hd := by
  obtain ⟨a, ha⟩ := fam_append "dx_" n hd
  obtain ⟨b, hb⟩ := fam_append "lbasis_" n (fam "dx_" n hd)
  obtain ⟨c, hc⟩ := fam_append "bp_" (2 * n) (fam "lbasis_" n (fam "dx_" n hd))
  obtain ⟨d, hd'⟩ := invNs_append n ("bq" :: preNs n hd) (2 * n)
  obtain ⟨e, he⟩ := fam_append "term_" n ("eval" :: "den_inv" :: bqNs n hd (2 * n))
  refine ⟨e ++ "eval" :: "den_inv" :: (d ++ "bq" :: (c ++ (b ++ a))), ?_⟩
  rw [endNs, he, bqNs, hd', preNs, hc, hb, ha]
  simp [List.append_assoc]

/-- **One set keeps the bound**, in either form. -/
theorem fset_ok (hS : Sched C m S)
    (hsi : C.F.lookup "scalar_inv" = some (scalarInvPF m.frame 0).sig.2)
    {R : Nat} {hd : List String} (hh : SetScope R hd) {ix : List Nat} (hn : 1 ≤ ix.length)
    (hix : ∀ j < ix.length, ix.getD j 0 < R) {s off site : Nat} (hoff : off + ix.length ≤ 56) :
    Acc1 C fs (cst hd rK (persD C.L true)) (setPC (fEvalOf S m.frame) s off site ix).toACode
      (cst hd rK (persD C.L true)) := by
  change Acc1 C fs _ (.block (toACodeL (if ix.length = 1 then _ else _))) _
  split
  · next h1 =>
    exact blockR (one_ok hS hsi hh (hix 0 (by omega)) (by omega)) ["eval", "dx0_inv", "dx0"] rfl
      hh.vars.1 rfl (DLe.refl _ _)
  · obtain ⟨xs, e⟩ := endNs_append ix.length hd
    exact blockR (many_ok hS hsi hh hn hix hoff) xs e hh.vars.1 rfl (DLe.refl _ _)

/-- **All sets keep the bound**, printed last first. `off` is the number of evaluations of the sets
    before the list. -/
theorem fsets_ok (hS : Sched C m S)
    (hsi : C.F.lookup "scalar_inv" = some (scalarInvPF m.frame 0).sig.2)
    {R : Nat} {hd : List String} (hh : SetScope R hd) (site : Nat) : ∀ (l : List (List Nat))
    (s off : Nat), (∀ ix ∈ l, 1 ≤ ix.length ∧ ∀ j < ix.length, ix.getD j 0 < R) →
      off + (l.map List.length).sum ≤ 56 →
      Acc C fs (cst hd rK (persD C.L true)) (toACodeL (setsPC (fEvalOf S m.frame) s off site l))
        (cst hd rK (persD C.L true))
  | [], _, _, _, _ => accNil
  | ix :: l, s, off, hl, ho => by
      rw [List.map_cons, List.sum_cons] at ho
      obtain ⟨h1, h2⟩ := hl ix List.mem_cons_self
      rw [setsPC_cons]
      exact accApp (fsets_ok hS hsi hh site l _ _ (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        (by omega)) (accOne (fset_ok hS hsi hh h1 h2 (by omega)))

/-! ### The whole sub-block -/

/-- **The evaluation of `f` keeps the cut**, for every list of point sets that passes the
    planner's test. -/
theorem fEval_ok (hS : Sched C m S)
    (hsi : C.F.lookup "scalar_inv" = some (scalarInvPF m.frame 0).sig.2)
    {ns : List String} (hns : Scope ns) (site : Nat) :
    Acc1 C fs (cst ns rK (persD C.L true))
      (.block (toACodeL (fEvalBodyPC (fEvalOf S m.frame) site)))
      (cst ns rK (persD C.L true)) := by
  have h := hS.main
  obtain ⟨-, -, h28, -, h56⟩ := (openingWf_iff S).mp hS.wf
  let P := fEvalOf S m.frame
  let s0 := "Q_EVAL_CPTR" :: "f_eval" :: "x3" :: "x2" :: ns
  let hd := headNs S.distinctRots.length ns
  have hh := headNs_scope hns S.distinctRots.length
  have hhead : Acc C fs (cst ns rK (persD C.L true)) (toACodeL (fHeadPC P))
      (cst hd rK (persD C.L true)) := by
    refine accApp (T1 := cst s0 rK (persD C.L true)) ?_ ?_
    · refine accCons (letR h (hS.ld_ok .x2 (by decide) (DLe.refl _ _)) hns.fresh hns.r (by decide))
        (accCons (letR h (hS.ld_ok .x3 (by decide) (DLe.refl _ _))
          (fresh_cons (by decide) hns.fresh) (by simp [hns.r]) (by decide))
        (accCons (letR h rfl (fresh_cons (by decide) (fresh_cons (by decide) hns.fresh))
          (by simp [hns.r]) (by decide))
        (accCons (letR h (hS.ld_ok .qEvalCptr (by decide) (DLe.refl _ _))
          (fresh_cons (by decide) (fresh_cons (by decide) (fresh_cons (by decide) hns.fresh)))
          (by simp [hns.r]) (by decide)) accNil)))
    · refine accRange (fun i => PCode.letE (rotV i) (S.winLd .rotPoints i))
        (fun i => cst (fam "rot_pt_" i s0) rK (persD C.L true)) S.distinctRots.length fun i hi => ?_
      refine letR h (hS.winLd_ok .rotPoints (by simp only [OpeningWord.entry]; omega)
        (DLe.refl _ _)) (fam_next ?_) (fam_sub _ (by simp [s0, hns.r])) (idxName_ne (by decide) _)
      exact FreshB.cons (by decide) (FreshB.cons (by decide) (FreshB.cons (by decide)
        (FreshB.cons (by decide) (hns.freshB (by decide))))) i
  obtain ⟨xs, hxs⟩ := fam_append "rot_pt_" S.distinctRots.length s0
  refine blockR (ns' := hd) (K' := rK) (accApp (accApp hhead (fsets_ok hS hsi hh site P.sets 0 0
    (fun ix hix => fEval_sets hS hix) ?_)) (accOne (hS.adrSt .fEval (by decide)
      (var_ok hh.vars.2.2.2.1)))) (xs ++ ["Q_EVAL_CPTR", "f_eval", "x3", "x2"])
    (by simp only [hd, headNs]; rw [hxs]; simp [s0]) hns.r rfl (DLe.refl _ _)
  rw [sizes_sum]; omega

end Midfall.Proofs.Coverage.Open
