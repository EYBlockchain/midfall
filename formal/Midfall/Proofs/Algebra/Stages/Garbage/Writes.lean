import Midfall.Proofs.Algebra.Stages.GarbageCode

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Writes: which words of `data` a piece of code can write

## Purpose
The proof of `garbage` asks two things of the code of every section before the verdict: it has no
`return` (so an accepting run can be cut after it), and it does not write over a point of the proof.
Both are read off the code, so one pass over a builder gives both: this file defines the property
and the rules that compute it on code built from a plan. Layer: algebra (SPEC §10), part 1, group W0
of docs/STAGES.md.

## Main definitions
* `OnlyIn S`, `OnlyInL S`: the statement, or the list, has no `return`, and every word of the region
  `data` that it names as written is in the set `S`.
* `Only S`: the same of decorated lines.
* The tactic `only_in`: computes `Only` of a list built with `++`, `map`, `flatMap`, `if`.

## Main statements
* `OnlyInL.retFree`: such code has no `return` (`RetFreeL`).
* `OnlyInL.writes`: the words of `data` that `slotsWL` lists are in `S`.

## Proof strategy
Two structural recursions. The property of decorated lines has a quantifier over the lines, so that
Lean never computes the code of a section (as `Quiet`, `Proofs/Coverage/Sections/Quiet.lean`).

## Assumptions
None.

## Not covered
Writes to other regions: the points are in `data`, and the code after the transcript reads the
other regions only for values that Garbage does not speak of.

## References
`Midfall/Proofs/Algebra/Stages/Garbage.lean` (`slotsWL`), `GarbageCode.lean` (`RetFreeL`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Ir

/-! ### The property -/

mutual
/-- **No `return`, and in `data` only words of `S` are written**, in every branch and round. The
    copy of the program into memory is excluded: only the key's load has it. -/
def OnlyIn (S : ℕ → Prop) : ACode → Prop
  | .ret .. | .codeCopy .. => False
  | .store _ reg i _ => reg = "data" → S i
  | .copyCd _ reg i _ w | .copyM _ reg i _ _ _ w => reg = "data" → ∀ j < w, S (i + j)
  | .callRevert _ io | .callFlag _ _ io => io.outR = "data" → ∀ j < io.outW, S (io.outI + j)
  | .block b | .ifNZ _ b | .call _ _ _ _ b | .withCall _ _ _ _ _ _ b =>
      OnlyInL S b
  | .forN n init _ post body =>
      OnlyInL S init ∧ (∀ j < n, OnlyInL S (body j)) ∧ ∀ j < n, OnlyInL S (post j)
  | .switch _ n _ arm => ∀ j ≤ n, OnlyInL S (arm j)
  | _ => True
/-- The same for a list of statements. -/
def OnlyInL (S : ℕ → Prop) : List ACode → Prop
  | [] => True
  | c :: cs => OnlyIn S c ∧ OnlyInL S cs
end

-- Lean must not compute the property of a whole section when it only compares two statements.
attribute [irreducible] OnlyIn OnlyInL

unseal RetFree RetFreeL in
mutual
/-- A statement with the property has no `return`. -/
theorem OnlyIn.retFree {S : ℕ → Prop} : ∀ {c : ACode}, OnlyIn S c → RetFree c
  | .ret .., h | .codeCopy .., h => by simp only [OnlyIn] at h
  | .store .., _ | .copyCd .., _ | .copyM .., _ | .callRevert .., _ | .callFlag .., _
  | .letE .., _ | .let0 _, _ | .assign .., _ | .pop .., _ | .leave, _ | .revert0, _ => by
      simp only [RetFree]
  | .block b, h | .ifNZ _ b, h | .call _ _ _ _ b, h
  | .withCall _ _ _ _ _ _ b, h => by
      simp only [OnlyIn] at h
      simp only [RetFree]
      exact OnlyInL.retFree h
  | .forN n init _ post body, h => by
      simp only [OnlyIn] at h
      simp only [RetFree]
      exact ⟨OnlyInL.retFree h.1,
        fun j hj => ⟨OnlyInL.retFree (h.2.1 j hj), OnlyInL.retFree (h.2.2 j hj)⟩⟩
  | .switch _ n _ arm, h => by
      simp only [OnlyIn] at h
      simp only [RetFree]
      exact fun j hj => OnlyInL.retFree (h j hj)
/-- **Code with the property has no `return`.** -/
theorem OnlyInL.retFree {S : ℕ → Prop} : ∀ {cs : List ACode}, OnlyInL S cs → RetFreeL cs
  | [], _ => by simp only [RetFreeL]
  | c :: cs, h => by
      simp only [OnlyInL] at h
      simp only [RetFreeL]
      exact ⟨OnlyIn.retFree h.1, OnlyInL.retFree h.2⟩
end

/-- A word of `data` among the written cells is in `S`. -/
private theorem cells_data {S : ℕ → Prop} {reg : RegionName} {i n q : ℕ}
    (h : reg = "data" → ∀ j < n, S (i + j)) (hc : cells reg i n (.mem "data" q)) : S q := by
  obtain ⟨j, hj, e⟩ := hc
  simp only [Slot.mem.injEq] at e
  exact e.2 ▸ h e.1.symm j hj

mutual
/-- A statement with the property writes no other word of `data`. -/
theorem OnlyIn.writes {S : ℕ → Prop} {q : ℕ} : ∀ {c : ACode}, OnlyIn S c →
    slotsW c (.mem "data" q) → S q
  | .ret .., h, _ | .codeCopy .., h, _ => by simp only [OnlyIn] at h
  | .letE .., _, h | .let0 _, _, h | .assign .., _, h | .pop .., _, h | .leave, _, h
  | .revert0, _, h => by
      simp only [slotsW] at h
  | .store .., h, hw => by
      simp only [OnlyIn] at h
      simp only [slotsW, Slot.mem.injEq] at hw
      exact hw.2 ▸ h hw.1.symm
  | .copyCd .., h, hw | .copyM .., h, hw | .callRevert .., h, hw => by
      simp only [OnlyIn] at h
      simp only [slotsW] at hw
      exact cells_data h hw
  | .callFlag .., h, hw => by
      simp only [OnlyIn] at h
      simp only [slotsW, ghost, reduceCtorEq, false_or] at hw
      exact cells_data h hw
  | .block b, h, hw | .ifNZ _ b, h, hw | .call _ _ _ _ b, h, hw
  | .withCall _ _ _ _ _ _ b, h, hw => by
      simp only [OnlyIn] at h
      simp only [slotsW] at hw
      exact OnlyInL.writes h hw
  | .forN n init _ post body, h, hw => by
      simp only [OnlyIn] at h
      simp only [slotsW] at hw
      rcases hw with hw | ⟨j, hj, hw | hw⟩
      · exact OnlyInL.writes h.1 hw
      · exact OnlyInL.writes (h.2.1 j hj) hw
      · exact OnlyInL.writes (h.2.2 j hj) hw
  | .switch _ n _ arm, h, hw => by
      simp only [OnlyIn] at h
      simp only [slotsW] at hw
      obtain ⟨j, hj, hw⟩ := hw
      exact OnlyInL.writes (h j hj) hw
/-- **Code with the property writes no other word of `data`.** -/
theorem OnlyInL.writes {S : ℕ → Prop} {q : ℕ} : ∀ {cs : List ACode}, OnlyInL S cs →
    slotsWL cs (.mem "data" q) → S q
  | [], _, h => by simp only [slotsWL] at h
  | c :: cs, h, hw => by
      simp only [OnlyInL] at h
      simp only [slotsWL] at hw
      exact hw.elim (OnlyIn.writes h.1) (OnlyInL.writes h.2)
end

/-- Two lists after each other. -/
theorem onlyInL_append {S : ℕ → Prop} (a b : List ACode) :
    OnlyInL S (a ++ b) ↔ OnlyInL S a ∧ OnlyInL S b := by
  induction a with
  | nil => simp [OnlyInL]
  | cons c a ih => simp [OnlyInL, ih, and_assoc]

/-! ### Decorated lines -/

/-- **The decorated lines have no `return` and write only words of `S` in `data`.** -/
def Only (S : ℕ → Prop) (cs : List PCode) : Prop := ∀ c ∈ cs, OnlyIn S c.toACode

section Rules
variable {S : ℕ → Prop}

/-- The property does not depend on the decorations. -/
theorem toACodeL_only (a : List PCode) : OnlyInL S (toACodeL a) ↔ Only S a := by
  induction a with
  | nil => simp [Only, toACodeL, OnlyInL]
  | cons c a ih => simp [Only, toACodeL, OnlyInL, ih]

/-- No line. -/
theorem only_nil : Only S [] := by simp [Only]
/-- The first line and the others. -/
theorem only_cons (c : PCode) (cs : List PCode) :
    Only S (c :: cs) ↔ OnlyIn S c.toACode ∧ Only S cs := by simp [Only]
/-- Two lists after each other. -/
theorem only_append (a b : List PCode) : Only S (a ++ b) ↔ Only S a ∧ Only S b := by
  simp [Only, or_imp, forall_and]
/-- One line for each element. -/
theorem only_map {α : Type} (f : α → PCode) (l : List α) :
    Only S (l.map f) ↔ ∀ a ∈ l, OnlyIn S (f a).toACode := by simp [Only]
/-- Several lines for each element. -/
theorem only_flatMap {α : Type} (f : α → List PCode) (l : List α) :
    Only S (l.flatMap f) ↔ ∀ a ∈ l, Only S (f a) := by
  simp only [Only, List.mem_flatMap]; aesop
/-- Lines that are printed on a condition. -/
theorem only_ite (c : Prop) [Decidable c] (a b : List PCode) :
    Only S (if c then a else b) ↔ (c → Only S a) ∧ (¬ c → Only S b) := by split <;> simp_all
/-- A comment before the first line (transcript, opening). -/
theorem only_withPre (t : List Trivia) (a : List PCode) : Only S (withPre t a) ↔ Only S a := by
  cases a <;> simp [withPre, only_cons, PCode.toACode]
/-- A comment before the first line (quotient). -/
theorem only_prePC (t : List Trivia) (a : List PCode) : Only S (Qvm.prePC t a) ↔ Only S a := by
  cases a <;> simp [Qvm.prePC, only_cons, PCode.toACode]
/-- Another indentation. -/
theorem only_flush (a : List PCode) : Only S (a.map .flush) ↔ Only S a := by
  simp [Only, PCode.toACode]

end Rules

/-- Computes `Only` of a list of lines, and `OnlyIn` of a line, from the rules above and the
    hypotheses in the context. Unfold the builder first (`simp only [builder]`). -/
macro "only_in" : tactic => `(tactic| simp [only_nil, only_cons, only_append, only_map,
  only_flatMap, only_ite, only_withPre, only_prePC, only_flush, toACodeL_only,
  PCode.toACode, PCallIO.toCallIO, OnlyIn, OnlyInL, *])

end Midfall.Proofs.Algebra.Stages
