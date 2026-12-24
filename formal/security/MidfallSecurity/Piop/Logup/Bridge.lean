import Midfall.Proofs.Algebra.Stages.QuotientV.Lookup

/-!
# Midfall.Security.Logup (Bridge): the Reference's lookup identities as polynomials at `x`

## What this file is
Crude skeleton (2026-12-24) of items 7 and 8 (completeness) of layer D: the identities of one lookup
as polynomials (`lookupPolys`), the statement that the values the verifier computes at `x`
(`lookupVals`, proved equal to the Reference's by `lookup_run`) are their evaluations, and the
completeness of the lookup block with its exclusion (a zero denominator at `x`).

## What it is for
Soundness: from `Reference.verify = ok` the lookup block is `lookupVals` (`lookup_run`, first
branch); the quotient layer (B) turns "the folded values vanish at `x`" into "the polynomials vanish
on the domain", which `Sound.lean` reads as `RowIdentities`. Completeness: the converse.

## Where it sits
Imports the main package's `Midfall.Proofs.Algebra.Stages.QuotientV.Lookup` (`lookup_run`,
`lookup_zeroSafe`, `lookupVals`, `ZeroDen`). Independent of `Sound.lean`.

## The main declarations
* `lookupPolys`: `lookupVals` written over polynomials.
* `lookupVals_eq_map_eval`: the values are the evaluations at `x`.
* `lookup_block_complete`: no zero denominator ⟹ `Logup.expressions = ok (lookupVals)`.
* `lookup_block_error_iff`: the Reference fails exactly on a zero denominator (exclusion A1).
* `lookup_block_zeroSafe`: the zero-safe verifier never fails here (decision S4).

## How to read it
`P e` is the polynomial of expression `e` (a query `(column, rotation r)` read as
`column.comp (C (ω^r) * X)`); layer B or Core will define it. Here it is a parameter.

## What it does not do
No row reading of the polynomials on the domain (that needs Core's `denote` and the Lagrange facts).
-/

set_option autoImplicit false

open Polynomial

namespace Midfall.Security.Logup

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Proofs.Algebra.Stages

variable {q : ℕ} [Fact (Nat.Prime q)]

/-- The compression of a list of expressions, over polynomials. -/
noncomputable def compP (P : Expression (Fr q) → (Fr q)[X]) (θ : Fr q)
    (es : Array (Expression (Fr q))) : (Fr q)[X] :=
  es.toList.foldl (fun s e => s * C θ + P e) 0

/-- The denominators of a chunk, over polynomials. -/
noncomputable def densP (P : Expression (Fr q) → (Fr q)[X]) (θ β : Fr q)
    (chunk : Array (Array (Expression (Fr q)))) : List (Fr q)[X] :=
  chunk.toList.map fun es => compP P θ es + C β

/-- **The identity polynomials of one lookup**, in the order of `lookupVals`: boundary, one helper
    per chunk, accumulator. `Zω` is `Z(ωX)`, `hs` the helper polynomials. -/
noncomputable def lookupPolys (P : Expression (Fr q) → (Fr q)[X]) (θ β : Fr q)
    (l0 lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X]) (l : LogupChunkedArgument (Fr q)) :
    List (Fr q)[X] :=
  let pairs := l.inputExpressionChunks.toList.zip hs
  [(l0 + lLast) * Z] ++
  pairs.map (fun c => c.2 * (densP P θ β c.1).prod - othersSum (densP P θ β c.1)) ++
  [((Zω - Z - P l.selector * (pairs.map (·.2)).sum) * (compP P θ l.tableExpressions + C β) + m) *
    (1 - (lLast + lBlind))]

/-- **The verifier's lookup values at `x` are the evaluations of the identity polynomials**, when
    every value read is the evaluation at `x` of the polynomial it stands for. -/
theorem lookupVals_eq_map_eval (a : IdIn (Fr q)) (ev : Logup.Evals (Fr q))
    (l : LogupChunkedArgument (Fr q)) (P : Expression (Fr q) → (Fr q)[X])
    (l0 lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X])
    (hexpr : ∀ e, exprT a e = (P e).eval a.x)
    (hl0 : a.l0 = l0.eval a.x) (hlLast : a.lLast = lLast.eval a.x)
    (hlBlind : a.lBlind = lBlind.eval a.x)
    (hZ : ev.accumulatorEval = Z.eval a.x) (hZω : ev.accumulatorNextEval = Zω.eval a.x)
    (hm : ev.multiplicitiesEval = m.eval a.x) (hh : ev.helperEvals.toList = hs.map (eval a.x)) :
    lookupVals a ev l
      = (lookupPolys P a.theta a.beta l0 lLast lBlind Z Zω m hs l).map (eval a.x) := by
  -- strategy: unfold; `eval` is a ring hom: `eval_mul`, `eval_sub`, `eval_add`, `List.prod` and
  -- `othersSum` commute with it (induction on the list), `compT = eval ∘ compP` (induction on the
  -- fold); `List.zip_map_right` for the helper pairs
  sorry

/-- **Completeness of the lookup block**: with every expression evaluable and no zero denominator
    at `x`, `Logup.expressions` succeeds with the values `lookupVals`. -/
theorem lookup_block_complete {a : IdIn (Fr q)} {ev : Logup.Evals (Fr q)}
    {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e))
    (hnz : ¬ ZeroDen a ev l) :
    ∃ es, Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
        a.chal = .ok es ∧ es.toList = lookupVals a ev l := by
  -- `lookup_run`, then rule out the error branch with `hnz`
  have h := lookup_run (ev := ev) hv
  split at h
  · exact ⟨_, ‹_›, h.1⟩
  · exact absurd h.2 hnz

/-- **The exclusion cannot be removed**: the Reference fails on the lookup block exactly when a
    denominator vanishes at `x` (event A1). -/
theorem lookup_block_error_iff {a : IdIn (Fr q)} {ev : Logup.Evals (Fr q)}
    {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    (∃ f, Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
        a.chal = .error f) ↔ ZeroDen a ev l := by
  -- the two branches of `lookup_run`
  have h := lookup_run (ev := ev) hv
  constructor
  · rintro ⟨f, hf⟩
    rw [hf] at h
    exact h.2
  · intro hz
    split at h
    · exact absurd hz h.2
    · exact ⟨_, ‹_›⟩

/-- **The zero-safe verifier has the same values and never fails here** (decision S4): soundness
    stated on `lookupVals` covers both verifiers. -/
theorem lookup_block_zeroSafe {a : IdIn (Fr q)} {ev : Logup.Evals (Fr q)}
    {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    ∃ es, lookupExpressionsVia zeroSafePartials ev a.l0 a.lLast a.lBlind a.theta a.beta l
        a.advice a.fixed a.inst a.chal = .ok es ∧ es.toList = lookupVals a ev l :=
  -- the existing lemma
  lookup_zeroSafe hv

end Midfall.Security.Logup
