import Midfall.Gen.Plan.Direct.Recognize
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Plan

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectMoved: the direct quotient's program has no
address

## Purpose
The generator makes the program of the direct quotient twice: first for its sizes, then at the final
addresses, which are all some bytes higher. This file proves that both runs give the same program,
because a program names evaluations and never says where they are. Layer: coverage, half C2
(SPEC §5.7); also used to read off the steps of a successful `Plan.build`.

## Main definitions
None.

## Main statements
* `recognize_up`: the first pass gives the same for an expression and the moved expression.
* `program_up`: **the program is the same at moved addresses**, or both runs fail with the same
  error.

## Proof strategy
Induction on the expression, function by function in the order of `Gen/Plan/Direct/Recognize.lean`:
each of them drops the address of a column.

## Assumptions
None.

## Not covered
The addresses of the program, and the sizes of the areas, which depend on them
(`QuotientPlan/DirectSizes.lean`).

## References
PLAN §3, decision 107; ADR 0009; `Midfall/Gen/Plan/Build.lean` (`Plan.completeDirect`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Gen.Direct Midfall.Proofs.Quotient

section
variable {F : Type} [CommRing F] [DecidableEq F] {d : Nat}

/-- A shifted column is recognised by its number and rotation. -/
theorem shiftedLimb_up (e : NExpr) : shiftedLimb (e.up d) = shiftedLimb e := by
  cases e with
  | sum a b =>
      cases a with
      | col k c rot w => cases k <;> cases b <;> rfl
      | _ => rfl
  | _ => rfl

/-- The terms of a moved sum are the moved terms. -/
theorem chainTerms_up (e : NExpr) :
    chainTerms (e.up d) = (chainTerms e).map (NExpr.up d) := by
  induction e with
  | sum a b iha _ =>
      have h := shiftedLimb_up (d := d) (.sum a b)
      simp only [NExpr.up] at h
      simp only [NExpr.up, chainTerms, h, iha]
      split
      · rfl
      · rw [List.map_append]; rfl
  | _ => rfl

omit [DecidableEq F] in
/-- A moved term without its coefficient is the same term. -/
theorem classifyInner_up (c : F) (e : NExpr) :
    classifyInner c (e.up d) = classifyInner c e := by
  cases e with
  | col k => cases k <;> rfl
  | prod a b =>
      cases a with
      | col k => cases k <;> [(cases b with
          | col k => cases k <;> rfl
          | _ => rfl); rfl; rfl; rfl]
      | _ => rfl
  | sum a b =>
      have h := shiftedLimb_up (d := d) (.sum a b)
      simp only [NExpr.up] at h
      simp only [NExpr.up, classifyInner, h]
  | _ => rfl

omit [DecidableEq F] in
/-- A moved term is the same term. -/
theorem classify_up (e : NExpr) : classify (F := F) (e.up d) = classify e := by
  cases e with
  | prod a b =>
      cases a with
      | const c => exact classifyInner_up _ b
      | col k c rot w => exact classifyInner_up (d := d) 1 (.prod (.col k c rot w) b)
      | neg a => exact classifyInner_up (d := d) 1 (.prod (.neg a) b)
      | sum a a' => exact classifyInner_up (d := d) 1 (.prod (.sum a a') b)
      | prod a a' => exact classifyInner_up (d := d) 1 (.prod (.prod a a') b)
      | scaled a c => exact classifyInner_up (d := d) 1 (.prod (.scaled a c) b)
      | selector i => exact classifyInner_up (d := d) 1 (.prod (.selector i) b)
  | col k c rot w => exact classifyInner_up (d := d) 1 (.col k c rot w)
  | neg a => exact classifyInner_up (d := d) 1 (.neg a)
  | sum a b => exact classifyInner_up (d := d) 1 (.sum a b)
  | scaled a c => exact classifyInner_up (d := d) 1 (.scaled a c)
  | const c => rfl
  | selector i => rfl

omit [DecidableEq F] in
/-- The terms of a moved sum, read. -/
theorem sumTerms_up (e : NExpr) : sumTerms (F := F) (e.up d) = sumTerms e := by
  have h : ∀ l : List NExpr, (l.map (NExpr.up d)).mapM (classify (F := F)) = l.mapM classify := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, classify_up, ih]
  simp only [sumTerms, chainTerms_up, List.length_map, h]

omit [DecidableEq F] in
/-- The spans that a moved expression suggests. -/
theorem suggested_up (e : NExpr) : suggested F (e.up d) = suggested F e := by
  induction e with
  | sum a b iha ihb =>
      have h := sumTerms_up (F := F) (d := d) (.sum a b)
      simp only [NExpr.up] at h
      simp only [NExpr.up, suggested, h, iha, ihb]
  | prod a b iha ihb => simp only [NExpr.up, suggested, iha, ihb]
  | neg a ih | scaled a c ih => simp only [NExpr.up, suggested, ih]
  | _ => rfl

/-- **The first pass gives the same for a moved expression.** -/
theorem recognize_up (bs : List (Limbs F)) (e : NExpr) :
    recognize bs (e.up d) = recognize bs e := by
  induction e with
  | sum a b iha ihb =>
      have h := sumTerms_up (F := F) (d := d) (.sum a b)
      simp only [NExpr.up] at h
      simp only [NExpr.up, recognize, matchSum, h, iha, ihb]
  | prod a b iha ihb => simp only [NExpr.up, recognize, iha, ihb]
  | neg a ih | scaled a c ih => simp only [NExpr.up, recognize, ih]
  | _ => rfl

end

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {L L' : QLayout} {d : Nat}

/-- A gate polynomial with its numbers, moved. -/
def polyUp (d : Nat) (g : Nat × Nat × Gate (Fr p) × Target × NExpr) :
    Nat × Nat × Gate (Fr p) × Target × NExpr := (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.up d)

/-- The gate polynomials with the moved table are the moved polynomials. -/
theorem gatePolys_up (h : MovedQ d L L') :
    gatePolys cs L' = (gatePolys cs L).map (List.map (polyUp d)) := by
  unfold gatePolys
  generalize hf : (fun g : Gate (Fr p) × Nat => (do
    let t ← targetOf (selectorCols cs) g.1
    g.1.polys.toList.zipIdx.mapM fun e => do
      .ok (g.2, e.2, g.1, t, ← liftQ (lowerN cs L e.1)) : Except CError _)) = f
  generalize hf' : (fun g : Gate (Fr p) × Nat => (do
    let t ← targetOf (selectorCols cs) g.1
    g.1.polys.toList.zipIdx.mapM fun e => do
      .ok (g.2, e.2, g.1, t, ← liftQ (lowerN cs L' e.1)) : Except CError _)) = f'
  have key : ∀ g, f' g = (f g).map (List.map (polyUp d)) := fun g => by
    subst hf hf'
    simp only [bind, Except.bind]
    cases targetOf (selectorCols cs) g.1 with
    | error e => rfl
    | ok t =>
        refine mapM_up (polyUp d) (fun e => ?_) _
        rw [lowerN_up h]
        cases lowerN cs L e.1 <;> rfl
  rw [mapM_up (List.map (polyUp d)) key]
  cases List.mapM f cs.gates.toList.zipIdx with
  | error e => rfl
  | ok gs => exact congrArg Except.ok (List.map_flatten ..).symm

/-- **The program is the same at moved addresses.**

    In words: when the table `L'` of addresses is `L` with every address `d` bytes higher, the
    compiler of the direct quotient returns the same result for both, a program or an error.

    What it does not say: that it succeeds; anything about where the program's vectors are.

    Used by `directOf` (`QuotientPlan/DirectSizes.lean`): the second run of the planner. -/
theorem program_up (h : MovedQ d L L') (deg : Nat) :
    program cs L' deg = program cs L deg := by
  unfold program
  rw [gatePolys_up h]
  cases gatePolys cs L with
  | error e => rfl
  | ok gs =>
      have hs : ((gs.map (polyUp d)).map (·.2.2.2.2)).map (suggested (Fr p)) =
          (gs.map (·.2.2.2.2)).map (suggested (Fr p)) := by
        simp only [List.map_map]
        exact List.map_congr_left fun g _ => suggested_up _
      have hb : ∀ q, bases (Fr p) q ((gs.map (polyUp d)).map (·.2.2.2.2)) =
          bases (Fr p) q (gs.map (·.2.2.2.2)) := fun q => by simp only [bases, hs]
      simp only [Except.map, bind, Except.bind, hb]
      cases countsOf cs deg with
      | error e => rfl
      | ok n =>
          simp only [Except.ok.injEq, DProgram.mk.injEq, and_true, List.map_map]
          refine List.map_congr_left fun g _ => ?_
          simp only [Function.comp, polyUp, recognize_up]

end

end Midfall.Proofs.Coverage.QuotientPlan
