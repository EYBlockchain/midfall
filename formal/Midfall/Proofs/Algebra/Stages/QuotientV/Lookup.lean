import Midfall.Proofs.Algebra.Stages.QuotientEval

/-!
# Midfall.Proofs.Algebra.Stages.QuotientV.Lookup: one lookup, in the Reference and in the contract

## Purpose
The Reference verifier computes the identities of a lookup with one field inversion for each
compressed input (`plonk/logup.rs:447-467`): the sum of the inverses of the denominators. The
contract does not invert: it computes the sum, over the inputs, of the product of all other
denominators (`othersSum`). This file proves that the two agree when no denominator is 0, and that
a denominator 0 stops the Reference with its panic at `logup.rs:460`. This is the only failure of
the Reference's linearization that a planned key does not exclude (exclusion A1 of the headline
statement, docs/SPEC.md §2.5). Layer: algebra (SPEC §10), part 2, group V4 of docs/STAGES.md.

## Main definitions
* `lkStep`: one round of the Reference's loop over the chunks of a lookup, word for word.

## Main statements
* `mapExceptArray_map`, `mapExceptArray_error`: the Reference's walk over an array, when every
  element succeeds, and when some fail, all with one fault.
* `othersSum_inv`: the sum of the products of the others is the product times the sum of the
  inverses.
* `lookup_run`: **the Reference's identities of a lookup are `lookupVals`, or it stops with the
  panic of the inversion**, for every prime. `lookup_ok`: the same at the group order `r`.

## Proof strategy
Everything is stated for a general prime `q`, not for the group order `r`: at `r` Lean finds two
field structures on `Fr r` in two ways, and a word-for-word copy of the Reference's code written at
`r` picks the other one, so that `rfl` fails. `lookup_ok` is the case `q = r`.

The loop over the chunks is an induction with `lkStep_ok` as step. In `lkStep_ok` the walk that
inverts either meets a denominator 0, which gives the panic (`mapExceptArray_error`), or none; then
its results add up to `othersSum` (`othersSum_inv`).

## Assumptions
None. The hypothesis of `lookup_run`, that every expression of the lookup has a value, is proved for
planned keys in `QuotientV/Identities.lean`.

## Not covered
Which keys can be cut into chunks (`chunkByDegree`), the loop over the lookups, and how probable a
denominator 0 is.

## References
Rust: `proofs/src/plonk/logup.rs:382-483`. Reference: `Midfall/Reference/Exec/Logup.lean`
(`expressions`). Typed stage: `Midfall/Proofs/Algebra/Stages/Quotient.lean` (`lookupVals`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Proofs.Quotient

/-! ### Walks over an array -/

/-- **The Reference's walk over an array, when every element succeeds.**

    In words: if `f` gives `g x` for every element `x` of `xs`, then `mapExceptArray f xs` gives the
    image of `xs` under `g`. The same as `mapExceptArray_ok`, with the results as a function. Used
    in this file and in `QuotientV/Identities.lean`. -/
theorem mapExceptArray_map {α β : Type} {f : α → Except Fault β} {xs : Array α} {g : α → β}
    (h : ∀ x ∈ xs, f x = .ok (g x)) : mapExceptArray f xs = .ok (xs.map g) := by
  rw [mapExceptArray_ok (ys := xs.toList.map g) (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun x hx => h x (Array.mem_toList_iff.1 hx)))]
  exact congrArg Except.ok (Array.ext' (by simp))

/-- **The Reference's walk over an array fails with the only possible fault**, when some element
    fails.

    In words: if every element succeeds or fails with the fault `e` (`h`), and one element does
    fail (`hx`), then the whole walk fails with `e`. Rust stops at the first failure; because all
    failures are the same, it does not matter which one is first. Used by `lkStep_ok`, for the
    inversions. -/
theorem mapExceptArray_error {α β : Type} {f : α → Except Fault β} {xs : Array α} {e : Fault}
    (h : ∀ x ∈ xs, (∃ y, f x = .ok y) ∨ f x = .error e) (hx : ∃ x ∈ xs, f x = .error e) :
    mapExceptArray f xs = .error e := by
  unfold mapExceptArray
  obtain ⟨l⟩ := xs
  simp only [List.mem_toArray] at h hx
  generalize (#[] : Array β) = acc
  induction l generalizing acc with
  | nil => simp at hx
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    unfold mapExceptArray.go
    rcases h1 with ⟨y, h1⟩ | h1
    · rw [h1]
      refine ih h2 ?_ _
      obtain ⟨z, hz, he⟩ := hx
      rcases List.mem_cons.1 hz with rfl | hz
      · rw [h1] at he; cases he
      · exact ⟨z, hz, he⟩
    · rw [h1]; rfl

/-! ### Sums of inverses -/

/-- **For non-zero elements, `othersSum` is the product times the sum of the inverses.**

    In words: let no element of `fs` be 0. Then the sum over the elements of the product of all
    others is `prod fs · (1/f_1 + 1/f_2 + …)`. The factor `c` on both sides is for the induction;
    `lkStep_ok` uses the statement with `c = 1`. This equality is why the contract needs no
    inversion. -/
theorem othersSum_inv {F : Type} [Field F] {fs : List F} (h : ∀ f ∈ fs, f ≠ 0) (c : F) :
    c * othersSum fs = (fs.map fun f => c * fs.prod * f⁻¹).sum := by
  induction fs generalizing c with
  | nil => simp [othersSum]
  | cons f fs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [othersSum, mul_add, ← mul_assoc, ih h2 (c * f), List.map_cons, List.sum_cons,
      List.prod_cons]
    congr 1
    · field_simp
    · exact congrArg _ (List.map_congr_left fun g _ => by ring)

section
variable {q : ℕ} [Fact (Nat.Prime q)] {a : IdIn (Fr q)}

/-! ### One chunk -/

/-- **The Reference's compression of a list of expressions** (`logup.rs:435-439`) is `compT`.

    The hypothesis: each of the expressions has a value (`exprT`) in the Reference's evaluator. The
    left side is word for word the code of the two closures `evaluate_expressions` and
    `compress_expressions`. Used for the inputs of a chunk (`lkStep_ok`) and for the table
    (`lookup_run`). -/
theorem compress_ok {es : Array (Expression (Fr q))}
    (h : ∀ e ∈ es, Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
      .ok (exprT a e)) :
    (do
      let vs ← mapExceptArray (fun e => Expression.evaluate
        (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e) es
      pure (Array.foldl (fun acc v => acc * a.theta + v) 0 vs) : Except Fault (Fr q)) =
    .ok (compT a a.theta es) := by
  rw [mapExceptArray_map h]
  change Except.ok _ = _
  rw [compT, ← Array.foldl_toList, Array.toList_map, List.foldl_map]

/-- The name of the panic at the inversion of a denominator, as the port writes it: the line of
    `product * f.invert().unwrap()` in the Rust source. Only this file and the two that carry the
    failure on (`Identities.lean`, `Linearize.lean`) use it; no statement of the project does. -/
def lookupInvertSite : String := "proofs/src/plonk/logup.rs:460"

/-- **One chunk of a lookup in the Reference** (`logup.rs:447-467`), word for word from
    `Logup.expressions`: `x` is the chunk with its helper's evaluation, `s` the sum of the helpers
    and the identities so far. -/
def lkStep (a : IdIn (Fr q)) (x : Array (Array (Expression (Fr q))) × Fr q)
    (s : Fr q × Array (Fr q)) : Except Fault (ForInStep (Fr q × Array (Fr q))) := do
  let withBeta ← mapExceptArray (fun input => do
      let v ← (do
        let vs ← mapExceptArray (fun e => Expression.evaluate
          (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e) input
        pure (Array.foldl (fun acc v => acc * a.theta + v) 0 vs) : Except Fault (Fr q))
      pure (v + a.beta)) x.1
  let partials ← mapExceptArray (fun f => match invert f with
    | none => Except.error (Fault.panic "proofs/src/plonk/logup.rs:460")
    | some fi => Except.ok (Array.foldl (fun a b => a * b) 1 withBeta * fi)) withBeta
  pure (ForInStep.yield (s.1 + x.2, s.2.push
    (x.2 * Array.foldl (fun a b => a * b) 1 withBeta - Array.foldl (fun a b => a + b) 0 partials)))

/-- **One chunk**: the Reference's step adds the helper and the helper's identity as the contract
    computes it, or a denominator is 0.

    In words: let every input expression of the chunk have a value, and let `D` be the chunk's
    denominators (`densT`). If one of them is 0, the round of the loop stops with the panic at the
    inversion (`lookupInvertSite`). If none is, it adds the helper's evaluation to the sum and
    appends `helper · prod D - othersSum D`. Used by `lookup_run`. -/
theorem lkStep_ok {x : Array (Array (Expression (Fr q))) × Fr q}
    (hv : ∀ es ∈ x.1, ∀ e ∈ es, Expression.evaluate
      (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok (exprT a e))
    (s : Fr q × Array (Fr q)) :
    (0 ∈ densT a x.1 ∧ lkStep a x s = .error (.panic lookupInvertSite)) ∨
      (0 ∉ densT a x.1 ∧ lkStep a x s = .ok (.yield (s.1 + x.2,
        s.2.push (x.2 * (densT a x.1).prod - othersSum (densT a x.1))))) := by
  have h1 : mapExceptArray (fun input => do
      let v ← (do
        let vs ← mapExceptArray (fun e => Expression.evaluate
          (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e) input
        pure (Array.foldl (fun acc v => acc * a.theta + v) 0 vs) : Except Fault (Fr q))
      pure (v + a.beta)) x.1 = .ok (densT a x.1).toArray := by
    rw [mapExceptArray_map (g := fun es => compT a a.theta es + a.beta) fun es hes => by
      rw [compress_ok (hv es hes)]; rfl]
    simp [densT, ← Array.toList_map]
  have h2 : (densT a x.1).toArray.foldl (fun a b => a * b) 1 = (densT a x.1).prod := by
    rw [← Array.foldl_toList, List.prod_eq_foldl]
  unfold lkStep
  rw [h1]
  change (_ ∧ (mapExceptArray _ _ >>= _) = _) ∨ (_ ∧ (mapExceptArray _ _ >>= _) = _)
  rw [h2]
  by_cases h0 : (0 : Fr q) ∈ densT a x.1
  · refine .inl ⟨h0, ?_⟩
    rw [mapExceptArray_error (e := .panic lookupInvertSite) (fun f _ => ?_)
      ⟨0, by simpa using h0, by simp [invert]; rfl⟩]
    · rfl
    · by_cases hf : f = 0
      · exact .inr (by simp [invert, hf]; rfl)
      · exact .inl ⟨_, by simp [invert, hf]; rfl⟩
  · refine .inr ⟨h0, ?_⟩
    have h3 : ∀ f ∈ densT a x.1, f ≠ 0 := fun f hf h => h0 (h ▸ hf)
    rw [mapExceptArray_map (g := fun f => (densT a x.1).prod * f⁻¹) fun f hf => by
      simp [invert, h3 f (by simpa using hf)]]
    change Except.ok _ = _
    have := othersSum_inv h3 1
    simp only [one_mul] at this
    rw [this, ← Array.foldl_toList, List.sum_eq_foldl]
    simp

/-! ### The lookup -/

/-- **A denominator of the lookup is 0**: some input of some chunk that has a helper evaluation,
    compressed by `theta`, plus `beta`. `ev` are the lookup's evaluations, `l` the lookup cut into
    chunks. The Reference pairs chunks and helpers and leaves out what has no partner. -/
def ZeroDen (a : IdIn (Fr q)) (ev : Logup.Evals (Fr q)) (l : LogupChunkedArgument (Fr q)) : Prop :=
  ∃ c ∈ l.inputExpressionChunks.toList.zip ev.helperEvals.toList, (0 : Fr q) ∈ densT a c.1

/-- **A lookup's identities: the Reference inverts, the contract does not.**

    In words: let every expression of the lookup have a value in the Reference's evaluator (`hv`;
    for a planned key that is `lookups_lowered` with `evaluate_ok`). Then either
    * no denominator is 0 (`ZeroDen`), the Reference succeeds, and its identities are those of the
      contract (`lookupVals`): the boundary identity, one identity for each chunk, the identity of
      the running sum; or
    * a denominator is 0, and it stops with the panic at the inversion (`lookupInvertSite`), which
      is exclusion A1 of the headline statement.

    Here `a` are the values of the proof, `ev` the evaluations of this lookup, `l` the lookup after
    it was cut into chunks. If there are more chunks than helper evaluations, or fewer, both sides
    use as many as there are of both.

    Strategy: the loop over the chunks is an induction with `lkStep_ok`; the rest of the function is
    straight code.

    Used by `lookup_ok` and `partially_ok` (`QuotientV/Identities.lean`). -/
theorem lookup_run {ev : Logup.Evals (Fr q)}
    {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    match Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal with
    | .ok es => es.toList = lookupVals a ev l ∧ ¬ ZeroDen a ev l
    | .error e => e = .panic lookupInvertSite ∧ ZeroDen a ev l := by
  -- the loop over the chunks
  have hloop : ∀ (ps : List (Array (Array (Expression (Fr q))) × Fr q)) (s : Fr q × Array (Fr q)),
      (∀ p ∈ ps, p.1 ∈ l.inputExpressionChunks) →
      ((∃ c ∈ ps, 0 ∈ densT a c.1) ∧
        forIn ps s (lkStep a) = .error (.panic lookupInvertSite)) ∨
      ((¬ ∃ c ∈ ps, 0 ∈ densT a c.1) ∧ forIn ps s (lkStep a) = .ok (s.1 + (ps.map (·.2)).sum, s.2 ++
        (ps.map fun c => c.2 * (densT a c.1).prod - othersSum (densT a c.1)).toArray)) := by
    intro ps
    induction ps with
    | nil => intro s _; exact .inr ⟨by simp, by simp; rfl⟩
    | cons p ps ih =>
      intro s hp
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hp
      rw [List.forIn_cons]
      rcases lkStep_ok (fun es hes e he => hv e (.inr (.inr ⟨_, h1, es, hes, he⟩))) s with
        ⟨h0, h⟩ | ⟨h0, h⟩
      · exact .inl ⟨⟨p, List.mem_cons_self, h0⟩, by rw [h]; rfl⟩
      · rw [h]
        refine (ih _ h2).imp (fun ⟨⟨c, hc, h0⟩, h⟩ => ⟨⟨c, List.mem_cons_of_mem _ hc, h0⟩, h⟩)
          fun ⟨h3, h⟩ => ⟨?_, h.trans ?_⟩
        · rintro ⟨c, hc, hz⟩
          rcases List.mem_cons.1 hc with rfl | hc
          · exact h0 hz
          · exact h3 ⟨c, hc, hz⟩
        · simp [add_assoc]
  -- the function is this loop with straight code around it
  have hrun : Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal = (do
        let s ← forIn (l.inputExpressionChunks.toList.zip ev.helperEvals.toList) (0, #[]) (lkStep a)
        pure (#[(a.l0 + a.lLast) * ev.accumulatorEval] ++ s.2 ++
          #[((ev.accumulatorNextEval - ev.accumulatorEval - exprT a l.selector * s.1) *
            (compT a a.theta l.tableExpressions + a.beta) + ev.multiplicitiesEval) *
              (1 - (a.lLast + a.lBlind))])) := by
    unfold Logup.expressions
    dsimp only
    rw [compress_ok fun e he => hv e (.inr (.inl he)), mapExceptArray_map (g := exprT a)
      fun e he => hv e (.inl (by simpa using he)), Array.map_singleton]
    rfl
  rw [hrun]
  rcases hloop (l.inputExpressionChunks.toList.zip ev.helperEvals.toList) (0, #[]) fun p hp =>
    Array.mem_toList_iff.1 (List.of_mem_zip hp).1 with ⟨hz, h⟩ | ⟨hz, h⟩
  · rw [h]; exact ⟨rfl, hz⟩
  · rw [h]
    refine ⟨?_, hz⟩
    simp [lookupVals, bind, Except.bind, pure, Except.pure]
end

/-- **`lookup_run` at the group order `r`.**

    In words: let every expression of the lookup have a value (`hv`). If the Reference has values
    for the lookup's identities, they are the contract's. If not, it stopped at the inversion of a
    denominator. `partially_ok` uses `lookup_run`, whose form its list lemma needs;
    this one is for readers and for uses at `r`. -/
theorem lookup_ok {a : IdIn (Fr r)} {ev : Logup.Evals (Fr r)}
    {l : LogupChunkedArgument (Fr r)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    match Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal with
    | .ok es => es.toList = lookupVals a ev l ∧ ¬ ZeroDen a ev l
    | .error e => e = .panic lookupInvertSite ∧ ZeroDen a ev l := by
  have := lookup_run (ev := ev) hv
  cases h : Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal with
  | ok es => rw [h] at this; exact this
  | error e => rw [h] at this; exact this

end Midfall.Proofs.Algebra.Stages
