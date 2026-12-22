import Midfall.Gen.Plan.Quotient.Parts

/-!
# Midfall.Proofs.Code: lists of statements

## Purpose
Facts about lists of the generator's statements that `Coverage/` and `Algebra/` both use: comments
and indentation have no meaning, and what a list of statements calls. Layer: all.

## Main definitions
None.

## Main statements
* `toACodeL_withPre`, `toACodeL_flush`: comments in front and indentation do not change the code.
* `callsL_append`, `callsL_mem`: the functions that a list of statements calls.

## Proof strategy
Induction on the list.

## Assumptions
None.

## References
`Midfall/Ir/PCode.lean` (`toACodeL`), `Midfall/Ir/Blocks/Transcript/Segment.lean` (`withPre`),
`Midfall/Gen/Plan/Quotient/Parts.lean` (`callsL`).
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall.Ir Midfall.Gen.Quotient

/-- Comments before the first statement do not change the code. -/
theorem toACodeL_withPre (t : List Trivia) (cs : List PCode) :
    toACodeL (withPre t cs) = toACodeL cs := by cases cs <;> rfl

/-- The indentation of a list of statements has no meaning. -/
theorem toACodeL_flush : ∀ cs : List PCode, toACodeL (cs.map .flush) = toACodeL cs
  | [] => rfl
  | c :: cs => by simp only [List.map_cons, toACodeL, PCode.toACode, toACodeL_flush cs]

/-- The functions that two pieces of code call. -/
theorem callsL_append (a b : List PCode) : callsL (a ++ b) = callsL a ++ callsL b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append, callsL, ih, List.append_assoc]

/-- What a statement of the code calls, the code calls. -/
theorem callsL_mem {c : PCode} {l : List PCode} (h : c ∈ l) {f : String} (hf : f ∈ callsP c) :
    f ∈ callsL l := by
  induction l with
  | nil => cases h
  | cons d l ih =>
    rw [callsL, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hf
    · exact .inr (ih h)

end Midfall.Proofs
