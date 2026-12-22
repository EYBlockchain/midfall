import Midfall.Gen.Plan.Quotient.Condition
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Program

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Condition: the first compilation succeeds

## Purpose
Shows that the first compilation of a quotient succeeds under the condition `QuotientOk`
(`Midfall/Gen/Plan/Quotient/Condition.lean`), and that the condition of the compiler alone,
`compilable`, does not suffice. Layer: coverage (SPEC §3, §11).

## Main definitions
* `trashCs`: a constraint system that is `compilable` and is refused.

## Main statements
* `quotientProgram_total`: the first compilation succeeds.
* `compilable_not_enough`: `compilable` without the condition's field `others` is not enough.

## Proof strategy
`compile_total` for the compiler. For the choice of the forms, each gate must have code of its own
(`emits`) and an index of its bucket below 256 (`compilable`).

## Assumptions
`p < 2^256`; the gates' addresses are at least `0x100` (`hlow`, proved for a plan in `Plan.lean`).

## Not covered
The second compilation: `Program.lean`, `Plan.lean`.

## References
`Midfall/Gen/Plan/Quotient/Condition.lean`, `Choice.lean`, `Parts.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords}

/-- A step whose result is there succeeds. -/
theorem isSome_ok {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | error e => cases h

/-- **The first compilation succeeds.** `hlow`: the evaluations are above `0x100`. -/
theorem quotientProgram_total [Fact (Nat.Prime p)] (hp : p < 2 ^ 256) (h : QuotientOk cs deg W)
    (hlow : ∀ a ∈ (listOf (gateExprs cs W)).flatMap NExpr.addrs, 0x100 ≤ a) :
    ∃ P fs prog, quotientProgram cs deg W = .ok (P, fs) ∧ toQL P.code = some prog ∧
      fs = (formsFor cs W).zip (listOf (gateExprs cs W)) := by
  obtain ⟨P, prog, hc, hq⟩ := compile_total hp h.compiles
  obtain ⟨gs, hg, -⟩ := bind_ok hc
  obtain ⟨es, he⟩ := gateExprs_total hg
  have hsel : (selectorCols cs).length ≤ 256 := by
    have := h.compiles
    unfold compilable at this
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.1.2
    · cases this
  have h1 : gatesInRange es = .ok () := gatesInRange_iff.2 fun a ha => by
    have h1 := h.range a (by rw [he]; exact ha)
    exact ⟨hlow a (by rw [he]; exact ha), by omega⟩
  have h2 : ∃ ns, chooseNative gs es = .ok ns := by
    have : ∃ c, allCandidates gs es = .ok c := mapM_total fun x hx => by
      have hm : x.1.1 ∈ gs.drop inlineGates := by
        have h1 := List.mem_map_of_mem (f := Prod.fst) hx
        rw [List.map_drop, List.zipIdx_map_fst, List.zip_eq_zipWith, List.drop_zipWith,
          ← List.zip_eq_zipWith] at h1
        exact (List.of_mem_zip h1).1
      obtain ⟨⟨c, T⟩, hr⟩ := isSome_ok (h.emits x.1.1 (by rw [hg]; exact hm))
      have hf : ∃ i, foldI x.1.1.target (some 0) = .ok i := by
        cases ht : x.1.1.target with
        | main => exact ⟨_, rfl⟩
        | sel s =>
          have := gateIds_sel hg x.1.1 (List.mem_of_mem_drop hm) s ht
          exact ⟨_, by simp only [foldI]; rw [ite_eq_right (by omega), ite_eq_right (by simp)]⟩
      obtain ⟨i, hf⟩ := hf
      have hi : identityC x.1.1 (some 0) [] = .ok (c ++ [i], T) := by
        simp only [identityC, seqC, hr, hf, bind, Except.bind]
      rw [candidateOf_eq, hi]
      exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := this
    unfold chooseNative; rw [hc]; exact ⟨_, rfl⟩
  obtain ⟨ns, hn⟩ := h2
  have hfm : formsFor cs W = formsOf gs.length ns := by
    simp only [formsFor, hg, he, listOf, hn]
  refine ⟨P, (formsFor cs W).zip es, prog, ?_, hq, by rw [he]; rfl⟩
  unfold quotientProgram
  rw [hfm] at hc ⊢
  rw [he, hg]
  simp only [bind, Except.bind, h1, hn, hc]

end

/-! ### The compiler's condition is not enough -/

section
/-- 17 is prime. -/
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A table that has every fixed evaluation at `0x200`, and one trash argument. -/
def trashWords : QWords where
  fixed := fun _ _ => some 0x200
  advice := fun _ _ => none
  committed := fun _ _ => none
  challenge := fun _ => none
  token := fun _ => 0
  numCommitted := 1
  sigmas := []
  zs := []
  lookups := []
  trash := [0x220]

/-- A constraint system with one trash argument, whose selector is a virtual selector. (Rust
    replaces the virtual selectors by fixed columns when it makes the key.) -/
def trashCs : ConstraintSystem (Fr 17) :=
  { ConstraintSystem.default (F := Fr 17) with
    trashcans := #[⟨"t", .selector ⟨0, false⟩, #[]⟩] }

/-- **`compilable` does not imply that the planner succeeds**: this system is `compilable`, and the
    plan of its trash argument is refused. The field `others` of `QuotientOk` excludes it. -/
theorem compilable_not_enough :
    compilable trashCs 3 trashWords.toQLayout (formsFor trashCs trashWords) = true ∧
      (trashTerms trashCs trashWords).toOption.isSome = false := by decide

end

end Midfall.Proofs.Coverage.QuotientPlan
