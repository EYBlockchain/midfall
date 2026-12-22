import Midfall.Proofs.Coverage.Sections.Opening.Setup

/-!
# Midfall.Proofs.Coverage.Sections.Opening.FEval: scopes, and sets of one point

## Purpose
The names of the sub-block that evaluates `f` at `x3`, the forms of expression in it, and the block
of a set of one point. Layer: coverage (SPEC §3, §11).

## Main definitions
* `headNs R ns`: the names of the sub-block, with `R` rotation points.
* `preNs n hd`, `invNs n ns k`: the names of a set's block before its call, and after `k` steps
  back.
* `SetScope R hd`: what a set's block needs of the scope around it.

## Main statements
* `headNs_scope`: the sub-block's own names give that.
* `one_ok`: the block of a set of one point keeps the bound.

## Proof strategy
The names are families over the scope around them, so that freshness is a lemma of
`Opening/Names.lean`. Of the values only `r` is needed: no address in the block depends on another
variable, save the calldata position, which the check does not follow.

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

/-! ### The scopes -/

/-- The names of the whole block, `R` rotation points, around the scope `ns`. -/
def headNs (R : Nat) (ns : List String) : List String :=
  fam "rot_pt_" R ("Q_EVAL_CPTR" :: "f_eval" :: "x3" :: "x2" :: ns)

/-- The names of a set's block before the call of `scalar_inv`: the differences, the basis
    denominators, the prefix products. -/
def preNs (n : Nat) (hd : List String) : List String :=
  fam "bp_" (2 * n) (fam "lbasis_" n (fam "dx_" n hd))

/-- The names after `k` steps back: the inverses of the inputs `2n-1, …, 2n-k`, around `ns`. -/
def invNs (n : Nat) (ns : List String) : Nat → List String
  | 0 => ns
  | k + 1 => invV n (2 * n - 1 - k) :: invNs n ns k

/-- What is in scope after `k` steps back. -/
theorem mem_invNs {n : Nat} {ns : List String} {x : String} {k : Nat} :
    x ∈ invNs n ns k ↔ (∃ j < k, x = invV n (2 * n - 1 - j)) ∨ x ∈ ns := by
  induction k with
  | zero => simp [invNs]
  | succ k ih =>
      rw [invNs, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩ | h)
        · exact Or.inl ⟨k, by omega, rfl⟩
        · exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr h
      · rintro (⟨j, hj, rfl⟩ | h)
        · by_cases e : j = k
          · exact Or.inl (e ▸ rfl)
          · exact Or.inr (Or.inl ⟨j, by omega, rfl⟩)
        · exact Or.inr (Or.inr h)

/-- The inverses' names are different for different inputs. -/
theorem invV_inj {n i j : Nat} (h : invV n i = invV n j) : i = j := by
  unfold invV at h
  split at h <;> split at h
  · exact idxName_inj h
  · exact absurd h (idxName_apart (by decide) _ _)
  · exact absurd h (idxName_apart (by decide) _ _)
  · have := idxName_inj h; omega

/-- An inverse's name is fresh where neither of its two families has names. -/
theorem invV_fresh {n i : Nat} {ns : List String} (h1 : FreshB "dx_inv_" ns)
    (h2 : FreshB "lbasis_inv_" ns) : invV n i ∉ ns := by
  unfold invV
  split
  · exact h1 _
  · exact h2 _

/-- The name of an inverse is no name of the form `s` when neither family has it. -/
theorem invV_ne {n i : Nat} {s : String} (h1 : idxFree "dx_inv_" s = true)
    (h2 : idxFree "lbasis_inv_" s = true) : invV n i ≠ s := by
  unfold invV
  split
  · exact idxName_ne h1 _
  · exact idxName_ne h2 _

/-- The names around the inverses stay in scope. -/
theorem invNs_append (n : Nat) (ns : List String) (k : Nat) : ∃ xs, invNs n ns k = xs ++ ns := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih => obtain ⟨xs, e⟩ := ih; exact ⟨invV n (2 * n - 1 - k) :: xs, by rw [invNs, e]; rfl⟩

/-- `invNs` is fresh for a family that has none of its names. -/
theorem FreshB.inv {b : String} {n k : Nat} {ns : List String} (h1 : idxApart "dx_inv_" b = true)
    (h2 : idxApart "lbasis_inv_" b = true) (h : FreshB b ns) : FreshB b (invNs n ns k) := by
  intro j hj
  rcases mem_invNs.mp hj with ⟨i, -, e⟩ | hj
  · unfold invV at e
    split at e
    · exact idxName_apart h1 _ _ e.symm
    · exact idxName_apart h2 _ _ e.symm
  · exact h j hj

/-- **What a set's block needs of the scope around it**: the names it reads are there, the names it
    declares are not. -/
structure SetScope (R : Nat) (hd : List String) : Prop where
  /-- The rotation points. -/
  rot : ∀ i < R, rotV i ∈ hd
  /-- The names of the whole block. -/
  vars : "r" ∈ hd ∧ "x3" ∈ hd ∧ "x2" ∈ hd ∧ "f_eval" ∈ hd ∧ "Q_EVAL_CPTR" ∈ hd
  /-- No indexed name of a set's block. -/
  idx : FreshB "dx_" hd ∧ FreshB "lbasis_" hd ∧ FreshB "bp_" hd ∧ FreshB "dx_inv_" hd ∧
    FreshB "lbasis_inv_" hd ∧ FreshB "term_" hd
  /-- No other name of a set's block. -/
  one : "dx0" ∉ hd ∧ "dx0_inv" ∉ hd ∧ "eval" ∉ hd ∧ "bq" ∉ hd ∧ "den_inv" ∉ hd

/-- The scope of the whole block is as the sets need it. -/
theorem headNs_scope {ns : List String} (hns : Scope ns) (R : Nat) : SetScope R (headNs R ns) := by
  have hb : ∀ b : String, (allNames.all fun s => idxFree b s) = true →
      idxFree b "Q_EVAL_CPTR" = true →
      idxFree b "f_eval" = true → idxFree b "x3" = true → idxFree b "x2" = true →
      idxApart "rot_pt_" b = true → FreshB b (headNs R ns) := fun b h0 h1 h2 h3 h4 h5 =>
    ((((hns.freshB h0).cons h4).cons h3).cons h2 |>.cons h1).fam h5
  have ho : ∀ x : String, x ∉ allNames → x ≠ "Q_EVAL_CPTR" → x ≠ "f_eval" → x ≠ "x3" →
      x ≠ "x2" → idxFree "rot_pt_" x = true → x ∉ headNs R ns := fun x h0 h1 h2 h3 h4 h5 =>
    fam_fresh (idxName_ne h5) (fresh_cons h1 (fresh_cons h2 (fresh_cons h3 (fresh_cons h4
      fun h => h0 (hns.sub x h)))))
  refine ⟨fun i hi => fam_idx _ hi, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fam_sub _ (by simp [hns.r])
  · exact fam_sub _ (by simp)
  · exact fam_sub _ (by simp)
  · exact fam_sub _ (by simp)
  · exact fam_sub _ (by simp)
  · exact hb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hb _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ho _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ho _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ho _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ho _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ho _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Expressions -/

/-- `mulmod(a, b, r)` of accepted factors is accepted. -/
theorem mulr_ok {T : SState} {a b : PExpr} (hr : "r" ∈ T.ns) (ha : a.toAExpr.ok C.L T = true)
    (hb : b.toAExpr.ok C.L T = true) : (pmulr a b).toAExpr.ok C.L T = true := by
  simp [PExpr.toAExpr, AExpr.ok, ha, hb, hr]

/-- `addmod(a, sub(r, b), r)` of accepted terms is accepted. -/
theorem subr_ok {T : SState} {a b : PExpr} (hr : "r" ∈ T.ns) (ha : a.toAExpr.ok C.L T = true)
    (hb : b.toAExpr.ok C.L T = true) : (psubr a b).toAExpr.ok C.L T = true := by
  simp [PExpr.toAExpr, AExpr.ok, ha, hb, hr]

/-- A variable in scope is accepted. -/
theorem var_ok {T : SState} {x : String} (h : x ∈ T.ns) : (pv x).toAExpr.ok C.L T = true := by
  simp [PExpr.toAExpr, AExpr.ok, h]

/-- The proof's evaluation of set `s` is accepted. -/
theorem proofEval_ok {T : SState} (s : Nat) (h : "Q_EVAL_CPTR" ∈ T.ns) :
    (proofEvalP s).toAExpr.ok C.L T = true := by
  simp [PExpr.toAExpr, AExpr.ok, h]

/-- Evaluation `k < 56` of the window is accepted. -/
theorem setEval_ok (hS : Sched C m S) {A k : Nat} (hk : k < 56) {T : SState}
    (hD : DLe C.L (persD C.L true) T.D) :
    (setEvalP (fEvalOf S A) k).toAExpr.ok C.L T = true :=
  hS.winLd_ok .qEvalSet (by simp only [OpeningWord.entry]; omega) hD

/-- The Horner step keeps the bound. -/
theorem horner_ok (h : IsMain C.L m) {ns : List String} {D : DSet} (hr : "r" ∈ ns)
    (h2 : "x2" ∈ ns) (hf : "f_eval" ∈ ns) (he : "eval" ∈ ns) :
    Acc1 C fs (cst ns rK D) hornerPC.toACode (cst ns rK D) :=
  asgR h (by simp [PExpr.toAExpr, AExpr.ok, hr, h2, hf, he]) hf (by decide) (by decide)

/-! ### A set of one point -/

/-- **The block of a set of one point keeps the bound**: the only call is `scalar_inv(dx0)`. -/
theorem one_ok (hS : Sched C m S)
    (hsi : C.F.lookup "scalar_inv" = some (scalarInvPF m.frame 0).sig.2)
    {R : Nat} {hd : List String} (hh : SetScope R hd) {s off site i : Nat} (hi : i < R)
    (hoff : off < 56) :
    Acc C fs (cst hd rK (persD C.L true)) (toACodeL (onePC (fEvalOf S m.frame) s off site i))
      (cst ("eval" :: "dx0_inv" :: "dx0" :: hd) rK (persD C.L true)) := by
  have h := hS.main
  obtain ⟨hr, h3, h2, hf, hq⟩ := hh.vars
  obtain ⟨o1, o2, o3, -, -⟩ := hh.one
  refine accCons (letR h (subr_ok hr (var_ok h3) (var_ok (hh.rot i hi))) o1 hr (by decide))
    (accCons (siR h hS.ok rfl hsi List.mem_cons_self (fresh_cons (by decide) o2) (by simp [hr])
      (by decide) (by decide)) (accCons (letR h ?_ (fresh_cons (by decide) (fresh_cons (by decide)
      o3)) (by simp [hr]) (by decide)) (accCons (horner_ok h ?_ ?_ ?_ ?_) accNil)))
  · exact mulr_ok (by simp [hr]) (subr_ok (by simp [hr]) (proofEval_ok s (by simp [hq]))
      (setEval_ok hS hoff (DLe.refl _ _))) (var_ok (by simp))
  all_goals simp [hr, h2, hf]

end Midfall.Proofs.Coverage.Open
