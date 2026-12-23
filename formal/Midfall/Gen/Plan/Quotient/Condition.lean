import Midfall.Gen.Plan.Quotient.Compilable
import Midfall.Gen.Plan.Quotient.Parts

/-!
# Midfall.Gen.Plan.Quotient.Condition: for which keys the planner compiles the quotient

## Purpose
The planner's condition on the quotient: the hypothesis of the proof that it compiles the quotient
(`QuotientPlan.build_of_plan`). `compilable`, the condition of the compiler alone, does not
suffice: the planner also estimates every gate, generates lines, compiles a second time at higher
addresses, and reads the polynomials of the lookups and trash arguments. The class
`Midfall.Spec.Supported` does not state this condition: it states a readable part
(`Midfall.Spec.QuotientReadable`) and the compiler's own tests (`Midfall/Gen/Plan/Compiler.lean`),
which give it (`QuotientInput.quotientSupported_of`). Layer 3 (`Gen`) of SPEC §5.3; no other
definition of the generator uses this file.

## Main definitions
* `formsFor`, `growth`, `otherPolys`: the forms that the planner chooses, the distance between the
  two compilations, and the polynomials outside the gates.
* `QuotientOk`: **the condition**, six decidable tests on the key and the first compilation.
* `Compilable`: the condition for an input; `compilableCheck` computes it.

## Main statements
* `compilableCheck_iff`: the test is the condition. That the planner then succeeds is
  `QuotientPlan.build_of_plan` (`Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
That the condition is necessary. Each field is a test that the planner makes, but this is by
reading, not by proof.

## References
`Compilable.lean`, `Choice.lean`, `Parts.lean` in this folder; `docs/COVERAGE.md` §6.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Spec Midfall.Reference Midfall.Assumptions

/-! ### The condition -/

/-- The list a step returns, empty when it fails. -/
def listOf {ε α : Type} : Except ε (List α) → List α
  | .ok l => l
  | .error _ => []

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- **The forms of the gates that the generator chooses**: the first four before the loop, the
    native ones by the numbers of `chooseNative`. -/
def formsFor : List Form :=
  let gs := listOf (gateIds cs W.toQLayout)
  formsOf gs.length (listOf (chooseNative gs (listOf (gateExprs cs W))))

/-- **The bytes by which the addresses grow** when the quotient's constants and its program are put
    in the key's payload, in front of the evaluations. -/
def growth : Nat :=
  match quotientSizes cs deg W with
  | .ok s => 32 * (s.consts + s.programWords)
  | .error _ => 0

/-- The polynomials of the lookups and the trash arguments. -/
def otherPolys : List (Expression (Fr p)) :=
  cs.lookups.toList.flatMap (fun l => match l.chunkByDegree deg with
    | .ok c => c.inputExpressionChunks.toList.flatMap (fun ins => ins.toList.flatMap (·.toList)) ++
        (c.selector :: c.tableExpressions.toList)
    | .error _ => []) ++
  cs.trashcans.toList.flatMap fun t => t.selector :: t.constraintExpressions.toList

/-- **The condition on the quotient**: what a key must satisfy, besides the planner's other checks,
    for the planner to compile its quotient. `W` are the addresses of the first compilation, when
    the plan has no program yet. Six tests, all decidable, all on the first compilation. The
    second one, the memory map, the certificate and the key contract follow (`complete_ok`,
    `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`).

    Only `compiles` is the compiler's own condition. The others are steps of the planner that
    `compilable` does not look at. -/
structure QuotientOk : Prop where
  /-- The compiler's condition, for the forms that the planner chooses: the constants fit in 256
      slots, there are at most 65536 identities and 256 buckets, and each gate in the program has a
      form whose instructions are proved. -/
  compiles : compilable cs deg W.toQLayout (formsFor cs W) = true
  /-- **Every gate after the first four has code of its own**, also one that is then written as Yul:
      the planner compiles each of them alone, to estimate the gas it would cost
      (`candidateOf`). -/
  emits : ∀ g ∈ (listOf (gateIds cs W.toQLayout)).drop inlineGates,
    (emitC (emitFuel g.expr) g.expr []).toOption.isSome = true
  /-- **The lines of every inline and native gate read names that are bound.** The planner tests
      this (`boundIdent`), because the replacement of seven products by one call removes lines, and
      a later line may read a name bound in one of them. -/
  names : ∀ x ∈ (formsFor cs W).zip (listOf (gateExprs cs W)), x.1 ≠ .bytecode →
    unbound (gateIdent x.2 .main none).res [] (gateIdent x.2 .main none).steps = none
  /-- **The gates' addresses stay below `0x10000`** when the constants and the program are put in
      front of them: the planner tests the range in both compilations (`gatesInRange`). -/
  range : ∀ a ∈ (listOf (gateExprs cs W)).flatMap NExpr.addrs, a + growth cs deg W < 0x10000
  /-- **The polynomials of the lookups and the trash arguments can be read**: they have no virtual
      selector, and each query is the one that the key lists. `compilable` only counts these
      arguments; see `compilable_not_enough`. -/
  others : ∀ e ∈ otherPolys cs deg, (lowerN cs W.toQLayout e).toOption.isSome = true
  /-- **Every column of the permutation has its evaluation** in the current row. -/
  columns : ∀ c ∈ cs.permutation.columns.toList,
    (evalWord cs W.toQLayout (colKind c) c.index 0).toOption.isSome = true

/-- All addresses stay below `0x10000` when they grow by `g`. A function of the number `g`, so that
    the test of the condition compiles the quotient once and not once for each address. -/
def addrsBelow (g : Nat) (as : List Nat) : Bool := as.all fun a => a + g < 0x10000

/-- The test says what it should. -/
theorem addrsBelow_iff {g : Nat} {as : List Nat} :
    addrsBelow g as = true ↔ ∀ a ∈ as, a + g < 0x10000 := by simp [addrsBelow]

/-- The condition can be computed for a key. -/
instance : Decidable (QuotientOk cs deg W) :=
  decidable_of_iff
    (compilable cs deg W.toQLayout (formsFor cs W) = true ∧
      (∀ g ∈ (listOf (gateIds cs W.toQLayout)).drop inlineGates,
        (emitC (emitFuel g.expr) g.expr []).toOption.isSome = true) ∧
      (∀ x ∈ (formsFor cs W).zip (listOf (gateExprs cs W)), x.1 ≠ .bytecode →
        unbound (gateIdent x.2 .main none).res [] (gateIdent x.2 .main none).steps = none) ∧
      addrsBelow (growth cs deg W) ((listOf (gateExprs cs W)).flatMap NExpr.addrs) = true ∧
      (∀ e ∈ otherPolys cs deg, (lowerN cs W.toQLayout e).toOption.isSome = true) ∧
      ∀ c ∈ cs.permutation.columns.toList,
        (evalWord cs W.toQLayout (colKind c) c.index 0).toOption.isSome = true)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, addrsBelow_iff.1 d, e, f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, addrsBelow_iff.2 d, e, f⟩⟩

end

/-! ### The condition on an input -/

/-- **The condition on the quotient of an input**: `QuotientOk` for the addresses that the plan of
    the key has before it knows the size of the program. The supported inputs satisfy it, by their
    fields `quotient` and `compiler` (`QuotientInput.quotientSupported_of`). -/
def Compilable (I : GenInput) : Prop :=
  ∀ p, Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p → QuotientOk I.vk.cs I.vk.csDegree p.qWords

/-- The condition as a test. -/
def compilableCheck (I : GenInput) : Bool :=
  match Plan.of I ⟨0, 0, 0, 0, 0⟩ with
  | .ok p => decide (QuotientOk I.vk.cs I.vk.csDegree p.qWords)
  | .error _ => true

/-- The test is the condition. -/
theorem compilableCheck_iff (I : GenInput) : compilableCheck I = true ↔ Compilable I := by
  unfold compilableCheck Compilable
  cases Plan.of I ⟨0, 0, 0, 0, 0⟩ with
  | error e => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | ok p =>
    exact decide_eq_true_iff.trans ⟨fun h _ h' => (by cases h'; exact h), fun h => h p rfl⟩

end Midfall.Gen.Quotient
