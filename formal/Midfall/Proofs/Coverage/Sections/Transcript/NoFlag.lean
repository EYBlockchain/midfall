import Midfall.Proofs.Coverage.Flags
import Midfall.Ir.Blocks.Transcript.Segment

/-!
# Midfall.Proofs.Coverage.Sections.Transcript.NoFlag: the transcript makes no flag call

## Purpose
The transcript section reports failures through the variable `success` and by reverting, never
through a call that returns a flag. This file proves it for every plan, so that the triple of the
section, proved from a lower bound without flags, holds between clean cuts (`Acc.clean`). Layer:
coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `g1Loop_noFlag`, `frLoop_noFlag`, `g1Read_noFlag`, `sqCall_noFlag`: the parts, for every
  parameter.
* `phases_noFlag`, `lookups_noFlag`: the two lists built by recursion.
* `tr_noFlag`: **the whole section makes no flag call**, for every plan.

## Proof strategy
Evaluation of `noFlag` on the builders; induction on the list of phases and on the list of lookups;
the option for the mask and the optional sections by cases.

## Assumptions
None.

## References
SPEC §11; `docs/COVERAGE.md` §3; the builders `Midfall/Ir/Blocks/Transcript/*.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall Midfall.Ir

/-- A loop over points makes no flag call. -/
theorem g1Loop_noFlag (pre : List Trivia) (wk : String) (r : RegionName) (note : List Trivia)
    (n t a : Nat) : (g1LoopPC pre wk r note n t a).toACode.noFlag = true := by
  simp [g1LoopPC_toACode, g1LoopP, g1BodyP, ACode.noFlag, noFlagL, g1I, rangeI]

/-- A loop over scalars makes no flag call. -/
theorem frLoop_noFlag (chk : List Trivia) (spill : Bool) (n t e : Nat) (ev : RegionName) :
    (frLoopPC chk spill n t e ev).toACode.noFlag = true := by
  cases spill <;>
    simp [frLoopPC, frBodyPC, PCode.toACode, toACodeL, ACode.noFlag, noFlagL, cwI]

/-- The read of one point makes no flag call. -/
theorem g1Read_noFlag (pre note : List Trivia) (dst : PExpr) (wk : Option String)
    (r : RegionName) (t a : Nat) : noFlagL (toACodeL (g1ReadPC pre note dst wk r t a)) = true := by
  cases wk <;> simp [g1ReadPC, PCode.toACode, toACodeL, ACode.noFlag, noFlagL, g1I, rangeI]

/-- A squeeze makes no flag call. -/
theorem sqCall_noFlag (a : PExpr) (tm w ic : Nat) (rc : RegionName) :
    (sqCallPC a tm w ic rc).toACode.noFlag = true := by
  simp [sqCallPC, PCode.toACode, ACode.noFlag, noFlagL, squeezeI]

/-- The user phases make no flag call. -/
theorem phases_noFlag (T : TranscriptPlan) : ∀ (us : List UserPhase) (k w a : Nat),
    noFlagL (toACodeL (phasesPC T k w a us)) = true
  | [], _, _, _ => rfl
  | u :: us, k, w, a => by
      rw [phasesPC, List.cons_append, toACodeL, toACodeL_append, toACodeL_map, noFlagL,
        noFlagL_append, phases_noFlag T us, noFlagL_rangeMap _ fun j => by
          simp only [userSqPC, PCode.toACode]; exact sqCall_noFlag _ _ _ _ _]
      simp [advLoopPC, g1Loop_noFlag]

/-- The lookups make no flag call. -/
theorem lookups_noFlag : ∀ (us : List Nat) (k w a z : Nat),
    noFlagL (toACodeL (lookupsPC k w a z us)) = true
  | [], _, _, _, _ => rfl
  | n :: us, k, w, a, z => by
      rw [lookupsPC, List.cons_append, toACodeL, toACodeL_append, noFlagL, noFlagL_append,
        lookups_noFlag us, g1Read_noFlag, g1Loop_noFlag]; rfl

/-- **The transcript section makes no flag call**, for every plan. -/
theorem tr_noFlag (T : TranscriptPlan) : noFlagL (toACodeL (transcriptPC T)) = true := by
  have hq : ∀ (cn : String) (k w : Nat), (namedSqPC T cn k w).toACode.noFlag = true :=
    fun _ _ _ => sqCall_noFlag _ _ _ _ _
  have h1 : ∀ (c : Prop) [Decidable c] (a b : List PCode),
      noFlagL (toACodeL (if c then a else b)) =
        if c then noFlagL (toACodeL a) else noFlagL (toACodeL b) := by
    intro c _ a b; split <;> rfl
  simp [transcriptPC, toACodeL_append, noFlagL_append, phases_noFlag, lookups_noFlag,
    g1Read_noFlag, h1, toACodeL, PCode.toACode, noFlagL, ACode.noFlag, hq, g1Loop_noFlag,
    frLoop_noFlag, headPC, idAbsorbPC, instBlockPC, proofCursorPC, closePC, withPre, x3MaskPC,
    tiI, cwI]

end Midfall.Proofs.Coverage
