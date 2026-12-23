import Midfall.Gen.Plan.Direct.Condition

/-!
# Midfall.Gen.Plan.Compiler: what the quotient compilers need beyond the readable conditions

## Purpose
The part of the supported class that is not a condition on the expressions of the key: the tests
that only the quotient compiler can make. It is the field `compiler` of `Midfall.Spec.Supported`,
the one field of the class that runs the generator. Layer 3 (`Gen`) of SPEC §5.3.

The readable conditions (`Midfall.Spec.QuotientReadable`, and the other fields of `Supported`) give
the rest of the generator's condition on the quotient (`QuotientOk`, `DirectOk`): that the
polynomials can be lowered, that every gate has its target, that the identities can be counted, and
that the permutation's columns have their evaluations. What is left is here:

* For the interpreter (`.vm`), six tests on the gate polynomials. The first three are about the
  polynomials that the program holds (`programGates`): those after the first four that the gas
  heuristic does not make native (`formsFor`, `chooseNative`). Which ones these are depends on the
  addresses of the evaluations, which the planner chooses.
  - `selector`: each one in the program is of a gate with a simple selector. The interpreter's
    instruction for a polynomial without one, `fold_main`, is not proved.
  - `proved`: each one in the program, compiled alone, uses proved instructions only. Which
    instructions the compiler chooses depends on the shapes it recognizes (seven products of limbs,
    terms over words 32 bytes apart, runs of four or more terms with constants), and these depend
    on the addresses. No condition on the expressions alone says it.
  - `consts`: those in the program have at most 256 different constants in the tables that the
    compiler builds for them (`constsOf`).
  - `emits`: each one after the first four, in the program or native, can be compiled alone: the
    planner does so to estimate its gas.
  - `names`: the lines of each one that is printed as Yul (the first four and the native ones) read
    only names that are bound. The replacement of seven products by one call can remove a line
    that a later one reads (`docs/contract-improvements.md`, F20).
  - `range`: the addresses of the evaluations stay below `0x10000` when the constants and the
    program are put in front of them.
* For the direct quotient (`.direct`), one test, `room`: its table of constants and its vectors have
  at most `2^16` words. Their lengths depend on how the compiler merges spans of columns.

The six are the generator's own tests (`QuotientOk`), on the same polynomials. The second plan,
made with the size of the program, chooses the same native gates (`quotientProgram_up`), so the
tests at the first plan are enough. All recorded circuits with a plan pass them.

## Main definitions
* `Quotient.programGates`: the gate polynomials that the interpreter's program holds.
* `Quotient.CompilerOk`, `Direct.RoomOk`: the tests, for the addresses of a plan.
* `CompilerAccepts`: **the tests for an input**, at the addresses of its first plan.
* `compilerAcceptsCheck`, `Direct.roomCheck`: the same as tests.

## Main statements
* `compilerAcceptsCheck_iff`, `Direct.roomCheck_iff`: the tests are the conditions.

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
Why the instructions that are refused are refused: their proofs are not written
(`Midfall/Gen/Plan/Quotient/Instr.lean`, `refusal`).

## References
`Midfall/Gen/Plan/Quotient/Condition.lean` (`QuotientOk`), `Midfall/Gen/Plan/Direct/Condition.lean`
(`DirectOk`); `Midfall/Proofs/Coverage/Sections/QuotientInput.lean` (the proof that the two parts
give them).
-/
set_option autoImplicit false

namespace Midfall.Gen

open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Spec Midfall.Reference Midfall.Assumptions

namespace Quotient

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- **The gate polynomials that the program holds**, lowered: those after the first four that the
    gas heuristic leaves to the program, in the forms that the planner chooses (`formsFor`). -/
def programGates : List (GateId p) := inCode (formsFor cs W) (listOf (gateIds cs W.toQLayout))

/-- **What the interpreter's compiler needs beyond the readable conditions**, at the addresses `W`
    of the first plan. -/
structure CompilerOk : Prop where
  /-- Each polynomial in the program is of a gate with a simple selector: its value goes to the
      selector's bucket, not to the main accumulator. (Version 1's: the instruction for the main
      accumulator, `fold_main`, is not proved. A polynomial without a selector is accepted
      before the loop or as native code. In three recorded circuits some polynomials have none;
      all of them are among the first four.) -/
  selector : ∀ g ∈ programGates cs W, g.target ≠ .main
  /-- Each polynomial in the program, compiled alone, uses proved instructions only. -/
  proved : ∀ g ∈ programGates cs W, provedForm g.expr = true
  /-- These polynomials have at most 256 different constants, as the compiler counts them. -/
  consts : ((programGates cs W).flatMap fun g => constsOf g.expr).toFinset.card ≤ 256
  /-- Each polynomial after the first four, compiled alone, has code: the planner compiles each one
      to estimate its gas (`candidateOf`), also those that it then makes native. -/
  emits : ∀ g ∈ (listOf (gateIds cs W.toQLayout)).drop inlineGates,
    (emitC (emitFuel g.expr) g.expr []).toOption.isSome = true
  /-- The lines of each polynomial that is printed as Yul, before the loop or native, read names
      that are bound (`boundIdent`). -/
  names : ∀ x ∈ (formsFor cs W).zip (listOf (gateExprs cs W)), x.1 ≠ .bytecode →
    unbound (gateIdent x.2 .main none).res [] (gateIdent x.2 .main none).steps = none
  /-- The gates' addresses stay below `0x10000` when the constants and the program are put in front
      of them (`gatesInRange`). The growth is that of the program the planner compiles. -/
  range : ∀ a ∈ (listOf (gateExprs cs W)).flatMap NExpr.addrs, a + growth cs deg W < 0x10000

/-- The condition can be computed for a key. -/
instance : Decidable (CompilerOk cs deg W) :=
  decidable_of_iff
    ((∀ g ∈ programGates cs W, g.target ≠ .main) ∧
      (∀ g ∈ programGates cs W, provedForm g.expr = true) ∧
      ((programGates cs W).flatMap fun g => constsOf g.expr).toFinset.card ≤ 256 ∧
      (∀ g ∈ (listOf (gateIds cs W.toQLayout)).drop inlineGates,
        (emitC (emitFuel g.expr) g.expr []).toOption.isSome = true) ∧
      (∀ x ∈ (formsFor cs W).zip (listOf (gateExprs cs W)), x.1 ≠ .bytecode →
        unbound (gateIdent x.2 .main none).res [] (gateIdent x.2 .main none).steps = none) ∧
      addrsBelow (growth cs deg W) ((listOf (gateExprs cs W)).flatMap NExpr.addrs) = true)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, addrsBelow_iff.1 f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, addrsBelow_iff.2 f⟩⟩

end

end Quotient

namespace Direct

open Midfall.Gen.Quotient

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- **What the direct compiler needs beyond the readable conditions**: its table of constants and
    its vectors are small. The bound is for the proof that memory ends below `2^32`. -/
structure RoomOk : Prop where
  /-- The table and the vectors have at most `2^16` words each. -/
  room : ∀ P, program cs W.toQLayout deg = .ok P →
    P.tableWords.length ≤ 2 ^ 16 ∧ viewWords P ≤ 2 ^ 16

/-- The condition as a test: the program is computed once. -/
def roomCheck : Bool :=
  match program cs W.toQLayout deg with
  | .ok P => decide (P.tableWords.length ≤ 2 ^ 16 ∧ viewWords P ≤ 2 ^ 16)
  | .error _ => true

/-- The test is the condition. -/
theorem roomCheck_iff : roomCheck cs deg W = true ↔ RoomOk cs deg W := by
  unfold roomCheck
  constructor
  · intro h
    refine ⟨fun P hP => ?_⟩
    rw [hP] at h
    exact of_decide_eq_true h
  · intro ⟨h⟩
    cases hP : program cs W.toQLayout deg with
    | ok P => exact decide_eq_true (h P hP)
    | error e => rfl

/-- The condition can be computed for a key. -/
instance : Decidable (RoomOk cs deg W) := decidable_of_iff _ (roomCheck_iff cs deg W)

end

end Direct

/-- **What the quotient compiler that the input asks for needs beyond the readable conditions**, at
    the addresses of the plan that the planner makes before it knows the size of the program, and
    for the native gates that it chooses there. It is the field `compiler` of the supported
    inputs. -/
def CompilerAccepts (I : Midfall.Spec.GenInput) : Prop :=
  ∀ p, Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p →
    match I.render.quotientLowering with
    | .vm => Quotient.CompilerOk I.vk.cs I.vk.csDegree p.qWords
    | .direct => Direct.RoomOk I.vk.cs I.vk.csDegree p.qWords

/-- The condition as a test. -/
def compilerAcceptsCheck (I : Midfall.Spec.GenInput) : Bool :=
  match Plan.of I ⟨0, 0, 0, 0, 0⟩ with
  | .ok p =>
      match I.render.quotientLowering with
      | .vm => decide (Quotient.CompilerOk I.vk.cs I.vk.csDegree p.qWords)
      | .direct => decide (Direct.RoomOk I.vk.cs I.vk.csDegree p.qWords)
  | .error _ => true

/-- The test is the condition. -/
theorem compilerAcceptsCheck_iff (I : Midfall.Spec.GenInput) :
    compilerAcceptsCheck I = true ↔ CompilerAccepts I := by
  unfold compilerAcceptsCheck CompilerAccepts
  cases Plan.of I ⟨0, 0, 0, 0, 0⟩ with
  | error e => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | ok p =>
    cases I.render.quotientLowering with
    | vm =>
      exact decide_eq_true_iff.trans ⟨fun h _ h' => (by cases h'; exact h), fun h => h p rfl⟩
    | direct =>
      exact decide_eq_true_iff.trans ⟨fun h _ h' => (by cases h'; exact h), fun h => h p rfl⟩

end Midfall.Gen
