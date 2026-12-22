import Midfall.Proofs.Coverage.Text.Code

/-!
# Midfall.Proofs.Coverage.Text.FEval: the segment for `f_eval` passes the text test

## Purpose
The segment of the opening that computes `f_eval` can be printed and read back, for every list of
point sets. Layer: coverage (SPEC §3).

## Main definitions
* `FEvalAgree`: the plan has the memory map's addresses.

## Main statements
* `okL_fEval`: the segment passes the test.

## Proof strategy
The variables have a prefix and an index (`names`). Induction on the list of point sets.

## Assumptions
`FEvalAgree`, proved for the planner's record in `Midfall.Proofs.Coverage.Text.Values`.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Spec.Text
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-- What the plan of `f_eval` has to agree on with the memory map. -/
structure FEvalAgree (m : LayoutPlan) (P : FEvalPlan) : Prop where
  x2 : m.slot .x2 = P.x2A
  x3 : m.slot .x3 = P.x3A
  qCptr : m.window .qEvalCptr = P.qCptrA
  rot : m.window .rotPoints = P.rotA
  evals : m.window .qEvalSet = P.evalsA
  fEval : m.slot .fEval = P.fEvalA

/-- The name of a value to invert. -/
@[text_ok] theorem varOk_inV (n i : Nat) : varOk (inV n i) = true := by
  unfold inV; split <;> simp only [dxV, lbV, idxName, text_ok]
/-- The name of an inverse. -/
@[text_ok] theorem varOk_invV (n i : Nat) : varOk (invV n i) = true := by
  unfold invV; split <;> simp only [dxiV, lbiV, idxName, text_ok]

/-- The names with an index. -/
theorem names (j : Nat) : (varOk (rotV j) = true ∧ varOk (dxV j) = true ∧ varOk (lbV j) = true) ∧
    varOk (bpV j) = true ∧ varOk (dxiV j) = true ∧ varOk (lbiV j) = true ∧
      varOk (termV j) = true := by
  simp only [rotV, dxV, lbV, bpV, dxiV, lbiV, termV, idxName, text_ok]

/-- A point set with several rotations. -/
theorem okL_setMany {P : FEvalPlan} (h : m.window .qEvalSet = P.evalsA) (s off site : Nat)
    (ix : List Nat) : okL (tab m code cert X) true (manyPC P s off site ix) = true := by
  simp only [manyPC, dxPC, lbasisPC, lbasisStepsPC, prefixPC, backPC, backStepPC, denPC, termsPC,
    termPC, setEvalP, hornerPC, siCallPC, names, text_ok, h]

/-- All point sets, by induction on their list. -/
theorem okL_sets {P : FEvalPlan} (h : m.window .qEvalSet = P.evalsA) (site : Nat) :
    ∀ (ls : List (List Nat)) (s off : Nat),
      okL (tab m code cert X) true (setsPC P s off site ls) = true
  | [], _, _ => rfl
  | ix :: rest, s, off => by
      have h1 : okL (tab m code cert X) true
          (onePC P s off (site + rest.length) (ix.getD 0 0)) = true := by
        simp only [onePC, siCallPC, hornerPC, setEvalP, names, text_ok, h]
      simp only [setsPC_cons, setPC, okL_sets h site rest, okL_setMany h, h1, text_ok, ite_self]

/-- **The segment that computes `f_eval`.** -/
theorem okL_fEval {P : FEvalPlan} (A : FEvalAgree m P) (site : Nat) :
    okL (tab m code cert X) true (fEvalBodyPC P site) = true := by
  simp only [fEvalBodyPC, fHeadPC, dataP, okL_sets A.evals, names, text_ok, A.x2, A.x3,
    A.qCptr, A.rot, A.fEval]

end Midfall.Proofs.Coverage.Text
