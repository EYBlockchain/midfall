import Midfall.Proofs.Addresses
import Midfall.Proofs.Coverage.Sections.Quotient.PlanGates
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Plan

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.PlanWords: the planner's addresses are data words

## Purpose
The block's triples ask that every word a generated line reads is a word of the region `data`
(`DataAt`). This file proves it for the addresses that a plan gives to the quotient: the named
scalars, the challenges and the evaluations. Layer: coverage (SPEC §3).

## Main definitions
* `DataFits m R`: the data words of the room `R` are those of the memory map `m`. `InMap`
  (`Midfall.Proofs.Quotient.Total`) says "a word of `data`" in terms of the memory map.

## Main statements
* `checkMap_ok`: what the planner's test of the memory map says (`MapFits`, room for the stack).
* `InMap.dataAt`: a data word of the map is one of the code's room.
* `namesFit_plan`: **a column's name stands for a data word** (`NamesFit`).
* `namedWf_plan`: the words read by name are data words (`NamedWf`).
* `all_plan`: a polynomial that the planner read has data words, each under its column's name.

## Proof strategy
That every address of a plan is in `data` is a fact about the plan (`slot_in`, `evalAt_in`,
`places_plan` in `Midfall/Proofs/Addresses.lean`). Here it is carried to the room of
the code (`InMap.dataAt`), field by field: the interpreter's, or that of the memory map itself for
the direct quotient.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Blocks.lean`, `Midfall/Gen/MemoryMap.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient (InMap Places EvalName evalNaming)

/-! ### The test of the memory map -/

/-- **What the planner's test of the memory map says**: the regions are where the interpreter has
    them, and the stack has room for the program's stack and for the scratch. -/
theorem checkMap_ok {cfg : QCfg} {prog : List QInstr} {len : Nat} {s : QuotientSizes}
    {A : QuotientMap} (h : checkMap cfg len s A = .ok ()) (hl : len = qlen prog) :
    MapFits cfg prog A.toMainMap ∧ A.stack + 32 * s.stack ≤ A.top := by
  subst hl
  unfold checkMap at h
  split at h <;> [cases h; skip]
  next hf =>
  split at h <;> [skip; cases h]
  next hr =>
  simp only [List.find?_eq_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hf
  obtain ⟨m1, m2, m3, m4, m5⟩ := hf
  exact ⟨⟨m1.symm, m2.symm, m3.symm, m4.symm, m5.symm⟩, hr⟩

/-- **The data words of `R` are those of the memory map `m`**: the region begins at `m.dataBase`
    and ends at the buckets. -/
def DataFits (m : MainMap) (R : Room) : Prop :=
  R.base = m.dataBase ∧ m.sel = m.dataBase + 32 * R.nd

/-- The interpreter's configuration has the map's data words. -/
theorem MapFits.data {cfg : QCfg} {prog : List QInstr} {m : MainMap} (h : MapFits cfg prog m) :
    DataFits m (room cfg prog) := by
  have e1 := h.dat
  have e2 := h.sel
  rw [QCfg.selAddr, ← e1] at e2
  exact ⟨e1.symm, e2⟩

/-- So has the room that is read off the map itself, when the map's regions are in order and start
    at words (`MainMap.ok`). -/
theorem mainRoom_data {m : MainMap} (hm : m.ok = true) : DataFits m (mainRoom m) := by
  have h := (MainMap.ok_iff m).mp hm
  exact ⟨rfl, by simp only [mainRoom]; omega⟩

/-- A data word of the memory map is one of `R`'s. -/
theorem _root_.Midfall.Proofs.Quotient.InMap.dataAt {R : Room} {A : QuotientMap}
    (hm : DataFits A.toMainMap R) {a : Nat} (h : InMap A a) : DataAt R a := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := hm.2
  rw [DataAt, hm.1, dataIx]
  omega

/-! ### The words of a plan -/

section
variable (p : Plan)

/-- **The word of a column's evaluation is in `data`.** -/
theorem evalWord_in {P : ℕ} {cs : ConstraintSystem (Fr P)} {k : ColKind} {i : Nat} {rot : Int}
    {w : EvalWord} (h : evalWord cs p.qWords.toQLayout k i rot = .ok (some w)) :
    InMap p.quotientMap w.addr := by
  have hL := places_plan p
  cases k with
  | advice =>
    simp only [evalWord] at h
    split at h <;> cases h
    exact hL.advice _ _ _ ‹_›
  | fixed =>
    simp only [evalWord] at h
    split at h; · cases h
    split at h <;> cases h
    exact hL.fixed _ _ _ ‹_›
  | «instance» =>
    simp only [evalWord] at h
    split at h
    · split at h <;> cases h
      exact hL.committed _ _ _ ‹_›
    · cases h; exact slot_in p .instanceEval
  | challenge =>
    simp only [evalWord] at h
    split at h <;> cases h
    exact hL.challenge _ _ ‹_›

variable {p}

/-- **A column's name stands for a data word**, the one of its evaluation. -/
theorem namesFit_plan {R : Room} (hm : DataFits p.quotientMap.toMainMap R) {P : ℕ}
    [Fact (Nat.Prime P)] (cs : ConstraintSystem (Fr P)) :
    NamesFit R (EvalName cs p.qWords.toQLayout) where
  one := evalNaming.one
  var := evalNaming.var
  name := by rintro x w ⟨k, i, rot, rfl, -⟩; exact stepName_colVar k i rot
  dat := by rintro x w ⟨k, i, rot, -, h⟩; exact (evalWord_in p h).dataAt hm

/-- **The words that the native bodies read by name are data words.** -/
theorem namedWf_plan {R : Room} (hm : DataFits p.quotientMap.toMainMap R) :
    NamedWf R p.quotientMap.toNativePlan where
  theta := (slot_in p .theta).dataAt hm
  beta := (slot_in p .beta).dataAt hm
  gamma := (slot_in p .gamma).dataAt hm
  x := (slot_in p .x).dataAt hm
  l0 := (slot_in p .l0).dataAt hm
  lLast := (slot_in p .lLast).dataAt hm
  lBlind := (slot_in p .lBlind).dataAt hm

/-- **A polynomial that the planner read has data words**, each under its column's name. -/
theorem all_plan {P : ℕ} [Fact (Nat.Prime P)] (hP : P = frMod) {cs : ConstraintSystem (Fr P)}
    {e : Expression (Fr P)} {x : NExpr} (h : lowerN cs p.qWords.toQLayout e = .ok x) :
    x.All fun k i rot w => EvalName cs p.qWords.toQLayout (colVar k i rot) w := by
  have h1 := (Midfall.Proofs.Quotient.lowerN_lower hP h).2
  clear h
  induction x with
  | col k i rot w => exact ⟨k, i, rot, rfl, h1.1⟩
  | neg a ih => exact ih h1
  | scaled a c ih => exact ⟨ih h1.1, h1.2⟩
  | sum a b iha ihb => exact ⟨iha h1.1, ihb h1.2⟩
  | prod a b iha ihb => exact ⟨iha h1.1, ihb h1.2⟩
  | _ => exact h1

end

end Midfall.Proofs.Coverage.Qvm
