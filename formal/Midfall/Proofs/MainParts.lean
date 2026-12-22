import Midfall.Gen.Main

/-!
# Midfall.Proofs.MainParts: the parts of a main block that come from the quotient

## Purpose
A main block is a list of parts (`MainPlan.parts`): groups of functions, statements, comments. The
quotient gives some of them (`QuotientSection`): groups of functions before all statements, more
functions and one block between the Lagrange section and the linearization. This file says what the
groups are for the code and for the table of functions, for every quotient. Layer: common to the
lowering, the algebra and coverage.

## Main definitions
* `earlyParts`: the parts for the groups of functions before all statements.

## Main statements
* `earlyParts_code`: these parts have no statement.
* `mainFns_eq`: **the table of functions of a main block is that of the first helpers, then the
  quotient's functions.**
* `mainCode_eq`: **the code of a main block is that of its sections**, one after the other.
* `rAndSuccess_code`: the lines after the groups are not code.

## Proof strategy
Unfold the list of parts; induction on the list of groups.

## Assumptions
None.

## Not covered
That a function is found in the table: `Coverage/Sections/HelperTable.lean`.

## References
`Midfall/Gen/Main.lean`; PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs
open Midfall.Ir Midfall.Gen

/-- The parts of the main block for the groups of functions before all statements. -/
def earlyParts (es : List (List Trivia × List PFn)) : List MainPart :=
  es.map fun g => .fns g.1 g.2 none

/-- Groups of functions have no statement. -/
theorem earlyParts_code (es : List (List Trivia × List PFn)) :
    (earlyParts es).flatMap MainPart.acode = [] := by
  induction es with
  | nil => rfl
  | cons g es ih => exact ih

/-- The table of functions of the groups has the functions of all groups in order. -/
theorem earlyParts_table (es : List (List Trivia × List PFn)) :
    (earlyParts es).flatMap MainPart.table = (es.flatMap (·.2)).map PFn.sig := by
  induction es with
  | nil => rfl
  | cons g es ih =>
      rw [List.flatMap_cons, List.map_append, ← ih]
      rfl

/-- The comments in the lines of `r` and `success` are not code. -/
theorem rAndSuccess_code (t : List Trivia) :
    toACodeL (rAndSuccessPC t) = toACodeL rAndSuccessPC := rfl

/-- **The table of functions of a main block**: the first helpers and the accumulator's, then the
    quotient's functions in the order of the text. -/
theorem mainFns_eq (M : MainPlan) :
    partsFns M.parts = partsFns M.helperParts ++ M.quotient.fns.map PFn.sig := by
  have h := earlyParts_table M.quotient.early
  simp only [earlyParts] at h
  simp only [partsFns, MainPlan.parts, List.cons_append, List.flatMap_cons, List.flatMap_append,
    List.flatMap_nil, MainPart.table, List.nil_append, List.append_nil, h, QuotientSection.fns,
    List.map_append, List.append_assoc]

/-- **The code of a main block**: the layout guard, then the sections in order. The groups of
    functions have none. -/
theorem mainCode_eq (M : MainPlan) :
    partsCode M.parts = toACodeL (guardPC M.mode) ++ (toACodeL rAndSuccessPC ++
      ((vkLoadPC M.key).toACode :: (toACodeL M.accPart ++ (toACodeL (transcriptPC M.transcript) ++
        (toACodeL (lagrangePC M.lagrange M.lagrangeSite) ++ (M.quotient.code.toACode ::
          ((linearizationPC M.lin).toACode ::
            ((M.opening.openingPC M.openingSite M.fEval.sets.length
              (fEvalBodyPC M.fEval M.openingSite)).toACode ::
                (toACodeL (finalPairingPC M.pairing M.acc.isSome M.pairingSite) ++
                  toACodeL (finalPC M.pairing.lowMptr)))))))))) := by
  have h := earlyParts_code M.quotient.early
  simp only [earlyParts] at h
  simp only [partsCode, MainPlan.parts, MainPlan.helperParts, List.cons_append, List.flatMap_cons,
    List.flatMap_append, List.flatMap_nil, MainPart.acode, List.nil_append, List.append_nil, h,
    toACodeL, rAndSuccess_code]

end Midfall.Proofs
