import Midfall.Gen.Plan.Direct.Parts
import Midfall.Gen.Plan.Quotient.Condition

/-!
# Midfall.Gen.Plan.Direct.Condition: the keys whose quotient the direct compiler takes

## Purpose
The condition under which the generator makes a contract with the direct quotient. It is the
counterpart of `Midfall.Gen.Plan.Quotient.Condition`, and shorter, because there is no program with
limits of its own. Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `viewWords`: the words that all vectors and tables have together.
* `DirectOk`: **the condition**, for the addresses of a plan. It is decidable.
* `Compilable`: the condition for an input, with the addresses of its plan.

## Main statements
None here. The coverage proofs show that the generator has a contract for every such key.

## Proof strategy
The condition runs the compiler's first two passes. The program does not contain addresses, so it is
the same for the first plan and for the final one.

## Assumptions
None.

## Not covered
Nothing.

## References
Rust: `src/lowering/quotient_numerator/direct/mod.rs` (what `lower` refuses) on the branch
`quotient-hybrid`, commit `d5a7e306`. PLAN §3, decision 107;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Gen.Quotient

/-- **The words that all vectors and tables of a program have together.** A vector that is read in
    the evaluation table is counted as well. -/
def viewWords {F : Type} [DecidableEq F] (P : DProgram F) : Nat :=
  (P.vectors.map (·.len)).sum + (P.tables.map fun t => t.2.1.len + t.2.2.len).sum

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- **The condition on the direct quotient**: what a key must satisfy, besides the planner's other
    checks. `W` are the addresses of the first plan. -/
structure DirectOk : Prop where
  /-- **Every gate polynomial can be read**: it has no virtual selector, and each query is one that
      the key lists. -/
  lowers : (program cs W.toQLayout deg).toOption.isSome = true
  /-- The table of constants and the vectors are small. No recorded circuit has more than some
      hundred words. The bound is for the proof that memory ends below `2^32`. -/
  room : ∀ P, program cs W.toQLayout deg = .ok P →
    P.tableWords.length ≤ 2 ^ 16 ∧ viewWords P ≤ 2 ^ 16
  /-- The polynomials of the lookups and the trash arguments can be read. -/
  others : ∀ e ∈ otherPolys cs deg, (lowerN cs W.toQLayout e).toOption.isSome = true
  /-- Every column of the permutation has its evaluation in the current row. -/
  columns : ∀ c ∈ cs.permutation.columns.toList,
    (evalWord cs W.toQLayout (colKind c) c.index 0).toOption.isSome = true

/-- The first two conditions as one test, which runs the compiler once. -/
def fits : Bool :=
  match program cs W.toQLayout deg with
  | .ok P => decide (P.tableWords.length ≤ 2 ^ 16 ∧ viewWords P ≤ 2 ^ 16)
  | .error _ => false

/-- The test says what it should. -/
theorem fits_iff : fits cs deg W = true ↔
    (program cs W.toQLayout deg).toOption.isSome = true ∧
      ∀ P, program cs W.toQLayout deg = .ok P →
        P.tableWords.length ≤ 2 ^ 16 ∧ viewWords P ≤ 2 ^ 16 := by
  unfold fits
  cases h : program cs W.toQLayout deg with
  | error e => simp [Except.toOption]
  | ok P => simp [Except.toOption]

/-- The condition can be computed for a key. -/
instance : Decidable (DirectOk cs deg W) :=
  decidable_of_iff
    (fits cs deg W = true ∧
      (∀ e ∈ otherPolys cs deg, (lowerN cs W.toQLayout e).toOption.isSome = true) ∧
      ∀ c ∈ cs.permutation.columns.toList,
        (evalWord cs W.toQLayout (colKind c) c.index 0).toOption.isSome = true)
    ⟨fun ⟨a, b, c⟩ => ⟨((fits_iff cs deg W).1 a).1, ((fits_iff cs deg W).1 a).2, b, c⟩,
      fun ⟨a, b, c, d⟩ => ⟨(fits_iff cs deg W).2 ⟨a, b⟩, c, d⟩⟩

end

/-! ### The condition on an input -/

/-- **The condition on the quotient of an input**: `DirectOk` for the addresses that the plan of the
    key has before it knows the sizes of the quotient. -/
def Compilable (I : GenInput) : Prop :=
  ∀ p, Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p → DirectOk I.vk.cs I.vk.csDegree p.qWords

/-- The condition as a test. -/
def compilableCheck (I : GenInput) : Bool :=
  match Plan.of I ⟨0, 0, 0, 0, 0⟩ with
  | .ok p => decide (DirectOk I.vk.cs I.vk.csDegree p.qWords)
  | .error _ => true

/-- The test is the condition. -/
theorem compilableCheck_iff (I : GenInput) : compilableCheck I = true ↔ Compilable I := by
  unfold compilableCheck Compilable
  cases Plan.of I ⟨0, 0, 0, 0, 0⟩ with
  | error e => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | ok p =>
    exact decide_eq_true_iff.trans ⟨fun h _ h' => (by cases h'; exact h), fun h => h p rfl⟩

end Midfall.Gen.Direct

namespace Midfall.Gen

/-- **The quotient compiler that the input asks for takes its gates, lookups and trash arguments.**
    The supported inputs satisfy it, by their fields `quotient` and `compiler`
    (`QuotientInput.quotientSupported_of`). -/
def QuotientSupported (I : Midfall.Spec.GenInput) : Prop :=
  match I.render.quotientLowering with
  | .vm => Quotient.Compilable I
  | .direct => Direct.Compilable I

/-- The condition as a test. -/
def quotientSupportedCheck (I : Midfall.Spec.GenInput) : Bool :=
  match I.render.quotientLowering with
  | .vm => Quotient.compilableCheck I
  | .direct => Direct.compilableCheck I

/-- The test is the condition. -/
theorem quotientSupportedCheck_iff (I : Midfall.Spec.GenInput) :
    quotientSupportedCheck I = true ↔ QuotientSupported I := by
  unfold quotientSupportedCheck QuotientSupported
  cases I.render.quotientLowering with
  | vm => exact Quotient.compilableCheck_iff I
  | direct => exact Direct.compilableCheck_iff I

end Midfall.Gen
