import Midfall.Proofs.Code
import Midfall.Proofs.Coverage.Sections.Opening.Setup

/-!
# Midfall.Proofs.Coverage.Sections.Opening.EvalSets: the evaluations of a set, unrolled

## Purpose
The parts that both forms of a point set's sub-block share (the first evaluations, the stores of
the sums), and the straight-line form, for sets of at most three commitments. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `qNs n ns`: the scope after the `n` sums of a set are declared.

## Main statements
* `set_facts`: what the planner's test says of a set.
* `seed_ok`, `persist_ok`: the sums are declared, and stored in their window.
* `unrolled_ok`: the straight-line form keeps the cut.

## Proof strategy
The bound is the same between any two statements after the declarations. The window of the sums has
56 words, and the planner's test says that all sets together have at most 56 (`evalOff_lt`).

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes. The loop form is in `Opening/Rolled.lean`.

## References
`Midfall/Ir/Blocks/Opening/EvalSets.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-! ### Sizes -/

/-- **Evaluation `k` of set `s` is before the end of all evaluations**: the sets before it and its
    own `k + 1` are among all. -/
theorem evalOff_lt {s : Nat} {P : OpeningSet} (h : S.sets[s]? = some P) {k : Nat}
    (hk : k < P.rots.length) : S.evalOff s + k < S.evalOff S.sets.length := by
  have key : ∀ (l : List Nat) (s n : Nat), l[s]? = some n → (l.take s).sum + n ≤ l.sum := by
    intro l
    induction l with
    | nil => intro s n h; simp at h
    | cons a l ih =>
        intro s n h
        cases s with
        | zero => simp at h; subst h; simp
        | succ s =>
            have := ih s n (by simpa using h)
            simp only [List.take_succ_cons, List.sum_cons]; omega
  have := key (S.sets.map fun P => P.rots.length) s P.rots.length (by simp [h])
  simp only [OpeningSchedule.evalOff, List.take_length, List.map_take]
  omega

/-- A set has at most as many commitments as there are powers of `x1`. -/
theorem coms_le {P : OpeningSet} (h : P ∈ S.sets) : P.coms.length ≤ S.x1Count := by
  have key : ∀ (l : List Nat) (a n : Nat), n = a ∨ n ∈ l → n ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a n h; simp at h; simp [h]
    | cons b l ih =>
        intro a n h
        rw [List.foldl_cons]
        rcases h with rfl | h
        · exact Nat.le_trans (Nat.le_max_left _ b) (ih _ _ (Or.inl rfl))
        · rcases List.mem_cons.mp h with rfl | h
          · exact Nat.le_trans (Nat.le_max_right a _) (ih _ _ (Or.inl rfl))
          · exact ih _ _ (Or.inr h)
  exact key _ _ _ (Or.inr (List.mem_map.mpr ⟨P, h, rfl⟩))

/-- **What the planner's test says of a set**: it has a rotation; its first evaluations are those
    of one of its commitments; every commitment has one evaluation per rotation. -/
theorem set_facts (hS : Sched C m S) {P : OpeningSet} (hP : P ∈ S.sets) :
    0 < P.rots.length ∧ 0 < P.coms.length ∧ P.coms.length ≤ 65 ∧
      (∃ c ∈ P.coms, P.firstEvals = c.evals) ∧ P.firstEvals.length = P.rots.length ∧
      ∀ c ∈ P.coms, c.evals.length = P.rots.length := by
  obtain ⟨-, hw, -, hx, -⟩ := (openingWf_iff S).mp hS.wf
  obtain ⟨h1, h2, h3⟩ := hw P hP
  have h4 := coms_le hP
  cases hc : P.coms with
  | nil => exact absurd hc h2
  | cons c cs =>
      have hf : P.firstEvals = c.evals := by simp [OpeningSet.firstEvals, hc]
      refine ⟨List.length_pos_iff.mpr h1, by simp, by rw [← hc]; omega,
        ⟨c, by simp, hf⟩, by rw [hf]; exact h3 c (by simp [hc]), by rw [← hc]; exact h3⟩

/-! ### The parts of a set's block -/

/-- The scope after the sums of a set are declared: `n` names `q_eval_set_k`. -/
abbrev qNs (n : Nat) (ns : List String) : List String := fam "q_eval_set_" n ns

/-- **The sums start from the first commitment's evaluations.** The slots `D` are any that have
    `persD`'s. -/
theorem seed_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) {sel : Bool}
    {P : OpeningSet} (hP : P ∈ S.sets) {D : DSet} (hD : DLe C.L (persD C.L sel) D) :
    Acc C fs (cst ns rK D) (toACodeL (S.seedPC P)) (cst (qNs P.rots.length ns) rK D) := by
  obtain ⟨-, -, -, ⟨c, hc, he⟩, hl, -⟩ := set_facts hS hP
  have := accZip (C := C) (fs := fs)
    (fun x : EvalRef × Nat => PCode.letE (idxName "q_eval_set_" x.2) (S.evalLd x.1))
    (fun k => cst (qNs k ns) rK D) P.firstEvals 0 fun k e hk => by
      simp only [Nat.zero_add]
      refine letR hS.main (hS.evalLd_ok hP hc ?_ hD) (fam_next (hns.idxFresh _))
        (fam_sub _ hns.r) (idxName_ne (by decide) _)
      exact he ▸ List.mem_of_getElem? hk
  rw [Nat.zero_add, hl] at this
  exact this

/-- **The sums are stored after those of the sets before**, inside the window of 56 words. -/
theorem persist_ok (hS : Sched C m S) {ns : List String} {s : Nat}
    {P : OpeningSet} (hs : S.sets[s]? = some P) {D : DSet} {K : List (String × U256)}
    (hD : DLe C.L (persD C.L true) D) :
    Acc C fs (cst (qNs P.rots.length ns) K D) (toACodeL (S.persistPC s P))
      (cst (qNs P.rots.length ns) K (persD C.L true)) := by
  obtain ⟨-, -, -, -, he⟩ := (openingWf_iff S).mp hS.wf
  refine Acc.strengthen (accInv _ fun x hx => ?_) (sle_cst (KLe.refl _) hD)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have hk' := List.mem_range.mp hk
  have := evalOff_lt hs hk'
  exact hS.winSt .qEvalSet (by simp only [OpeningWord.entry]; omega)
    (by simp [PExpr.toAExpr, AExpr.ok, fam_idx ns hk'])

/-- `q_eval_set_k := addmod(q_eval_set_k, mulmod(e, pow, r), r)` keeps the bound when `e` and `pow`
    are accepted. -/
theorem addEval_ok (h : IsMain C.L m) {ns : List String} {K : List (String × U256)} {D : DSet}
    {k : Nat} {e pw : PExpr} (hk : idxName "q_eval_set_" k ∈ ns) (hr : "r" ∈ ns)
    (he : e.toAExpr.ok C.L (cst ns K D) = true) (hp : pw.toAExpr.ok C.L (cst ns K D) = true)
    (hK : look K (idxName "q_eval_set_" k) = none) :
    Acc1 C fs (cst ns K D) (OpeningSchedule.addEvalPC k e pw).toACode (cst ns K D) :=
  asgC (by simp [PExpr.toAExpr, AExpr.ok, hk, hr, he, hp]) hk
    (h.varFree (idxName_ne (by decide) _)) (KLe.kset_fresh _ hK)

/-- **The straight-line form keeps the cut**: every evaluation is a word of `data`, the power of
    commitment `i` is word `i < 65` of its window, and the sums are in scope. -/
theorem unrolled_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) {s : Nat}
    {P : OpeningSet} (hs : S.sets[s]? = some P) :
    Acc1 C fs (cst ns rK (persD C.L true)) (.block (toACodeL (S.unrolledPC s P)))
      (cst ns rK (persD C.L true)) := by
  have hP := List.mem_of_getElem? hs
  obtain ⟨-, -, h65, -, -, hlen⟩ := set_facts hS hP
  obtain ⟨xs, hxs⟩ := fam_append "q_eval_set_" P.rots.length ns
  refine blockR (K' := rK)
    (accApp (accApp (T1 := cst (qNs P.rots.length ns) rK (persD C.L true)) ?_ ?_)
    (persist_ok hS hs (DLe.refl _ _))) xs hxs hns.r rfl (DLe.refl _ _)
  · rw [toACodeL_withPre]; exact seed_ok hS hns hP (DLe.refl _ _)
  · refine accInvFlat _ _ fun x hx => accInv _ fun y hy => ?_
    obtain ⟨c, i⟩ := x
    obtain ⟨⟨e, k⟩, hek, rfl⟩ := List.mem_map.mp hy
    have hi := zip_mem (List.mem_of_mem_drop hx)
    have hc := List.mem_of_getElem? hi
    have hi' := (List.getElem?_eq_some_iff.mp hi).1
    have hek' := zip_mem hek
    have hk := (List.getElem?_eq_some_iff.mp hek').1
    rw [hlen c hc] at hk
    exact addEval_ok hS.main (fam_idx ns hk) (fam_sub _ hns.r)
      (hS.evalLd_ok hP hc (List.mem_of_getElem? hek') (DLe.refl _ _))
      (hS.winLd_ok .x1Powers (by simp only [OpeningWord.entry]; omega) (DLe.refl _ _))
      (by
        rw [look_cons, ite_eq_right (fun e => idxName_ne (b := "q_eval_set_") (s := "r")
          (by decide) k e.symm)]
        rfl)

end Midfall.Proofs.Coverage.Open
