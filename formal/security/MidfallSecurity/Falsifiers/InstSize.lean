import MidfallSecurity.Core.Key
import MidfallSecurity.Abstract.Formulas
import Midfall.Reference.Exec.Domain
import Midfall.Reference.Exec.Arith

/-!
# Falsifiers.InstSize: the bound `inst.size ≤ n` cannot be dropped (SPEC §8 V3, §10.7)

## What this file is
The falsifier for the hypothesis `inst.size ≤ C.n` of T3 (`Statements.SoundCore`,
`SoundCoreReference`) and `ni ≤ C.n` of T7 (`ContractSoundCore`). SPEC §10.7: the pinned
verifier accepts any number of public inputs and evaluates the public-input column as
`Σ_j inst[j] · L_j(x)`, where `L_j` is computed from `ω^j`; for `j ≥ n`, `ω^j = ω^(j mod n)`, so
input `j` lands on row `j mod n`. The relation (Core's `instCol`) reads `inst[r]` on row `r`
and ignores every input past `n`.

The example, over `Fr 17` with `n = 8` rows (`ω = 2`):
* `instC`: one fixed column (`1` on row 0, `0` elsewhere) and one gate `fixed₀ · instance₁`,
  that is "the public input of row 0 is `0`". It meets the conditions of `KeyOf` that are
  about the circuit alone (`instC_keyConditions`).
* `inst₁ = [1, 0, 0, 0, 0, 0, 0, 0, 16]`, nine inputs (`n + 1`); `inst₀`, eight zeros.
* The public-input value the verifier computes, by the Reference's own `lIRange` and
  `computeInnerProduct` in the window `readAlgebra` uses (`pubEval`), is `0` for both, at every
  `x` (`pubEval_alias`); so is layer A's own formula `instanceEvalsOf` (`instanceEvalsOf_alias`).
  Input 8 lands on row 0, and `1 + 16 = 0`.
* The relation separates them: every table satisfies `instC` at `inst₀`, none at `inst₁`
  (`instC_falsifier`), because the relation reads `inst₁[0] = 1`.

So the verifier's algebraic checks receive the same public-input value for a true and a false
statement. The challenges differ (the transcript absorbs `inst₁` itself), but a prover simply runs
the honest prover of `inst₀` (the empty witness) with the transcript of `inst₁`: every identity
the verifier checks is then the honest one.

## What it is for
SPEC §8 rule V3 (mandatory falsifier `inst.size ≤ n`); chapter `docs/security/V3-falsifiers.md`.

## Where it sits
Imports Core's `Key` (the circuit conditions), layer A's `Formulas` (the formula M2) and the
Reference's `Domain`, `Arith`. Imported by nothing; the main session adds it to the root module.

## How to read it
Every finite fact is decided by `decide` or `decide +kernel` (never `native_decide`): the field has
17 elements, so "at every `x`" is a check of 17 values.

## What it does not do
No run of `Reference.verify` (so not T3 itself: chapter §3 says what the lift needs).
`pubEval` mirrors `readAlgebra`'s computation for a key with one instance query (column 1,
rotation 0) and is not proved equal to it; layer A's `instanceEvalsOf` is the second witness.
-/

set_option autoImplicit false

namespace Midfall.Security.Falsifiers

open Midfall Midfall.Halo2

section InstSize

/-- `17` is prime, so that `Fr 17` is a field. -/
local instance fact_prime_seventeen_inst : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The query of fixed column 0 at the current row (query 0 of the key). -/
def instFixedQuery : FixedQuery := ⟨some 0, 0, .cur⟩

/-- The query of instance column 1 (the public inputs) at the current row (query 0). -/
def instPubQuery : InstanceQuery := ⟨some 0, 1, .cur⟩

/-- The gate `fixed₀ · instance₁`: on the row where the fixed column is `1`, the public input
    is `0`. No selector. -/
def instGate : Gate (Fr 17) :=
  { name := "pub", constraintNames := #["c"],
    polys := #[.product (.fixed instFixedQuery) (.instance instPubQuery)],
    queriedSelectors := #[], queriedCells := #[] }

/-- The constraint system: one fixed column, the committed and the public instance column, the
    two queries, the gate. -/
def instCs : ConstraintSystem (Fr 17) :=
  { ConstraintSystem.default with
    numFixedColumns := 1
    numInstanceColumns := 2
    fixedQueries := #[(⟨0, .fixed⟩, .cur)]
    instanceQueries := #[(⟨1, .instance⟩, .cur)]
    gates := #[instGate] }

/-- **The circuit**: eight rows (`ω = 2`, of order 8 in `Fr 17`), `δ = 3`, the fixed column `1`
    on row 0 and `0` elsewhere, no permutation. The relation says: `inst[0] = 0`. -/
def instC : Circuit (Fr 17) where
  cs := instCs
  k := 3
  ω := 2
  δ := 3
  fixed := fun _ r => if r = 0 then 1 else 0
  σ := id

/-- The domain record of `instC`: `n = 8`, `ω = 2`, `ω⁻¹ = 2⁻¹` (that is `9`), `1/n = 8⁻¹`. The
    fields `DomainOk` does not constrain are placeholders. -/
def instDom : EvaluationDomain (Fr 17) where
  n := 8
  k := 3
  extendedK := 3
  omega := 2
  omegaInv := (2 : Fr 17)⁻¹
  extendedOmega := 2
  extendedOmegaInv := (2 : Fr 17)⁻¹
  gCoset := 1
  gCosetInv := 1
  quotientPolyDegree := 1
  ifftDivisor := ((2 ^ 3 : ℕ) : Fr 17)⁻¹
  extendedIfftDivisor := ((2 ^ 3 : ℕ) : Fr 17)⁻¹
  tEvaluations := #[]
  barycentricWeight := ((2 ^ 3 : ℕ) : Fr 17)⁻¹

/-- Nine public inputs (`n + 1`): `1` on index 0, `16 = -1` on index 8, `0` between. -/
def inst₁ : Array (Fr 17) := #[1, 0, 0, 0, 0, 0, 0, 0, 16]

/-- Eight public inputs, all `0`: what `inst₁` folds to modulo `n`. -/
def inst₀ : Array (Fr 17) := #[0, 0, 0, 0, 0, 0, 0, 0]

/-- **The public-input value the verifier computes at `x`**, for a key whose instance queries
    are one query of column 1 at rotation 0 (as `instCs`): `readAlgebra`
    (`Exec/Verifier.lean`, Rust `plonk/verifier.rs:329-377`) takes the rotation window
    `0, …, inst.size - 1` (minimum and maximum rotation `0`), the Lagrange values `lIRange` at
    `x` and `xⁿ = x^(n-1) · x`, the slice from offset `0` of length `inst.size`, and the inner
    product with the inputs. A mirror of that code, not proved equal to it. -/
def pubEval (d : EvaluationDomain (Fr 17)) (inst : Array (Fr 17)) (x : Fr 17) :
    Except Fault (Fr 17) :=
  computeInnerProduct inst
    ((d.lIRange x (powVartime x (d.n - 1) * x) ((List.range inst.size).map Int.ofNat)).toList.take
      inst.size).toArray

/-- An `Except` whose `toOption` is `some a` is `.ok a`. Used to read `decide`'s answer, stated on
    `Option`, as an equation in `Except`. -/
theorem eq_ok_of_toOption {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) :
    e = .ok a := by
  -- Two cases; the error case has `toOption = none`.
  cases e <;> simp_all [Except.toOption]

/-- **The verifier sees the same public-input value for `inst₁` and `inst₀`, at every `x`.**
    * In words: for each of the 17 values of `x`, the Reference's computation of the
      public-input evaluation returns `0` on the nine inputs `inst₁` and on the eight zeros
      `inst₀`: input 8 lands on row 0 (`ω^8 = 1`) and cancels input 0.
    * Hypotheses: none.
    * Does not say: that `pubEval` is `readAlgebra` (it mirrors it; see its docstring).
    * Proof: `decide +kernel` over the 17 elements (the inverses in `lIRange` are evaluated by
      the kernel). -/
theorem pubEval_alias (x : Fr 17) :
    pubEval instDom inst₁ x = .ok 0 ∧ pubEval instDom inst₀ x = .ok 0 := by
  -- Decide the statement on `Option` for every `x`, then read it back in `Except`.
  have h : ∀ y : Fr 17, (pubEval instDom inst₁ y).toOption = some 0 ∧
      (pubEval instDom inst₀ y).toOption = some 0 := by
    decide +kernel
  exact ⟨eq_ok_of_toOption (h x).1, eq_ok_of_toOption (h x).2⟩

/-- **Control: the first eight inputs of `inst₁` alone give a non-zero value.** At `x = 3` the
    public-input evaluation of `[1, 0, …, 0]` (eight inputs, the ones the relation reads) is not
    `0`: the cancellation comes from input 8, not from the evaluation being blind.
    Proof: `decide +kernel`. -/
theorem pubEval_control : (pubEval instDom #[1, 0, 0, 0, 0, 0, 0, 0] 3).toOption ≠ some 0 := by
  -- One evaluation.
  decide +kernel

/-- **Layer A's own formula agrees** (`Abstract.Formulas.instanceEvalsOf`, row M2): at every
    `x`, the instance values of `instCs` are the same list for `inst₁` and for `inst₀`.
    Proof: `decide +kernel` over the 17 elements. -/
theorem instanceEvalsOf_alias (x : Fr 17) :
    Abstract.Formulas.instanceEvalsOf instCs instDom inst₁ x [] =
      Abstract.Formulas.instanceEvalsOf instCs instDom inst₀ x [] := by
  -- Decided for every `x`, then instantiated.
  have h : ∀ y : Fr 17, Abstract.Formulas.instanceEvalsOf instCs instDom inst₁ y [] =
      Abstract.Formulas.instanceEvalsOf instCs instDom inst₀ y [] := by
    decide +kernel
  exact h x

/-- **`instC` meets the conditions of `KeyOf` that are about the circuit alone**: the domain
    (`DomainOk`), `SelectorsLinear`, `QueriesConsistent`, `LookupSelectorsBoolean`,
    `PermutationOk`, and `inst₁` has `n + 1` inputs. So the falsifier drops `inst.size ≤ n`
    and nothing about the circuit.
    * Does not say: anything about a verifying key (`KeyShape`, the commitments; chapter §3).
    * Proof: `ω = 2` has order 8 (`IsPrimitiveRoot.mk_of_lt`, powers decided); the gate queries
      no simple selector (there is none); the two queries name the key's queries; no lookup; no
      permutation column. -/
theorem instC_keyConditions :
    DomainOk instDom instC.k instC.ω ∧ SelectorsLinear instC ∧ QueriesConsistent instC.cs ∧
      LookupSelectorsBoolean instC ∧ PermutationOk instC ∧ inst₁.size = instC.n + 1 := by
  -- Strategy: field by field, as in `CoreExamples.small_*`.
  refine ⟨⟨rfl, rfl, rfl, ?_, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, rfl⟩
  · -- `2 ^ 8 = 1` and no smaller positive power is `1`.
    refine IsPrimitiveRoot.mk_of_lt (2 : Fr 17) (by decide) (by decide) ?_
    intro l hl0 hl8
    have hl : l < 8 := hl8
    interval_cases l <;> decide
  · intro g hg P hP
    simp only [instC, instCs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    simp only [instGate, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hP
    subst hP
    -- The gate queries no selector, so its polynomial must query no simple-selector column.
    rw [show Midfall.Spec.firstSimple instGate = none from rfl]
    decide
  · intro L hL
    simp [instC, instCs, ConstraintSystem.default] at hL
  · intro T hT
    simp [instC, instCs, ConstraintSystem.default] at hT
  · intro e he
    simp only [instC, instCs, instGate, Midfall.Spec.quotientPolys, ConstraintSystem.default] at he
    simp at he
    subst he
    decide
  · intro L hL
    simp [instC, instCs, ConstraintSystem.default] at hL
  · exact
      { bij := Set.bijOn_id _
        delta_ne_zero := by decide
        cosets := by
          intro i _ hi
          simp [instC, instCs, ConstraintSystem.default, PermutationArgument.new] at hi
        noSelector := by
          intro col hcol
          simp [instC, instCs, ConstraintSystem.default, PermutationArgument.new] at hcol }

/-- The value of the gate on row `i`: the fixed value times the public input of row `i`. -/
theorem instC_denote_gate (chal inst : Array (Fr 17)) (w : Assignment (Fr 17)) (i : ℕ)
    (hi : i < instC.n) :
    instC.denote chal inst w i (.product (.fixed instFixedQuery) (.instance instPubQuery)) =
      (if i = 0 then 1 else 0) * inst.getD i 0 := by
  -- A rotation by `0` of a row below `n` is the row itself.
  have hn : instC.n = 8 := rfl
  have hrot : instC.rotRow i .cur = i := by
    simp only [Circuit.rotRow, hn, show Rotation.cur.int = 0 from rfl, add_zero]
    omega
  simp only [Circuit.denote, instFixedQuery, instPubQuery]
  rw [hrot]
  simp [instCol, instC]

/-- **Falsifier of `inst.size ≤ n`, at the level of the relation.**
    * In words: at every challenge vector, every table satisfies `instC` with the public inputs
      `inst₀`, and no table satisfies it with `inst₁`; yet the verifier's public-input value is
      `0` for both at every `x` (`pubEval_alias`, `instanceEvalsOf_alias`), and `instC` meets
      the circuit conditions of `KeyOf` (`instC_keyConditions`). With `inst.size ≤ n` dropped,
      T3's first disjunct fails for every extracted table on any accepted run for `inst₁`.
    * Hypotheses: none.
    * Does not say: that such a run is accepted by `Reference.verify` (chapter §3).
    * Proof: the one gate reads `(if i = 0 then 1 else 0) · inst[i]` on row `i`
      (`instC_denote_gate`): `0` on every row for `inst₀`, `1` on row 0 for `inst₁`; no
      permutation, lookup or trash argument. -/
theorem instC_falsifier (chal : Array (Fr 17)) :
    (∀ w : Assignment (Fr 17), instC.Satisfied chal inst₀ w) ∧
      ∀ w : Assignment (Fr 17), ¬ instC.Satisfied chal inst₁ w := by
  -- Strategy: as in the docstring.
  have hgate : ∀ g ∈ instC.cs.gates, ∀ P ∈ g.polys,
      P = .product (.fixed instFixedQuery) (.instance instPubQuery) := by
    intro g hg P hP
    simp only [instC, instCs, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    simpa [instGate] using hP
  refine ⟨fun w => ⟨?_, ?_, ?_, ?_⟩, fun w h => ?_⟩
  · intro g hg P hP i hi
    rw [hgate g hg P hP, instC_denote_gate _ _ _ _ hi]
    have : inst₀.getD i 0 = 0 := by
      have hi8 : i < 8 := hi
      interval_cases i <;> rfl
    rw [this, mul_zero]
  · intro c hc
    simp [Circuit.permCells, instC, instCs, ConstraintSystem.default,
      PermutationArgument.new] at hc
  · intro L hL
    simp [instC, instCs, ConstraintSystem.default] at hL
  · intro T hT
    simp [instC, instCs, ConstraintSystem.default] at hT
  · have h0 := h.gates instGate (by simp [instC, instCs])
      (.product (.fixed instFixedQuery) (.instance instPubQuery)) (by simp [instGate]) 0
      (by decide)
    rw [instC_denote_gate _ _ _ _ (by decide)] at h0
    exact absurd h0 (by decide)

end InstSize

end Midfall.Security.Falsifiers
