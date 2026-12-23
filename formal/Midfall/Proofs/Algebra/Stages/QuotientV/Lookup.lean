import Midfall.Proofs.Algebra.Stages.QuotientEval
import Midfall.Proofs.ZeroSafe.Ties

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

/-! ### Two ways to compute the products of the others -/

/-- **How a way to compute the partial products of a chunk behaves** (`ChunkPartials`,
    `Midfall/Reference/ZeroSafe.lean`): when `Fails` is true of the chunk's denominators it stops
    with the fault `f`; otherwise it returns values whose sum is the sum of the products of the
    others (`othersSum`), which is all that the verifier uses of them.

    The comparison of a lookup is proved once, for every way of this kind. The two instances are
    `rustPartials_like`, which fails on a denominator 0, and `zeroSafePartials_like`, which never
    fails. -/
def PartialsLike (cp : ChunkPartials q) (Fails : List (Fr q) → Prop) (f : Fault) : Prop :=
  ∀ ds : List (Fr q), (Fails ds ∧ cp ds.toArray = .error f) ∨
    (¬ Fails ds ∧ ∃ ps, cp ds.toArray = .ok ps ∧ ps.foldl (fun a b => a + b) 0 = othersSum ds)

/-- **Rust's way fails exactly on a denominator 0**, by the panic at the inversion.

    Strategy: the walk that inverts either meets a denominator 0, which gives the panic
    (`mapExceptArray_error`), or none; then its results add up to `othersSum` (`othersSum_inv`). -/
theorem rustPartials_like :
    PartialsLike (rustPartials (p := q)) (fun ds => 0 ∈ ds) (.panic lookupInvertSite) := by
  intro ds
  have h2 : ds.toArray.foldl (fun a b => a * b) 1 = ds.prod := by
    rw [← Array.foldl_toList, List.prod_eq_foldl]
  unfold rustPartials
  rw [h2]
  by_cases h0 : (0 : Fr q) ∈ ds
  · refine .inl ⟨h0, ?_⟩
    refine mapExceptArray_error (e := .panic lookupInvertSite) (fun f _ => ?_)
      ⟨0, by simpa using h0, by simp [invert]; rfl⟩
    by_cases hf : f = 0
    · exact .inr (by simp [invert, hf]; rfl)
    · exact .inl ⟨_, by simp [invert, hf]; rfl⟩
  · refine .inr ⟨h0, ds.toArray.map fun f => ds.prod * f⁻¹, ?_, ?_⟩
    · exact mapExceptArray_map (g := fun f => ds.prod * f⁻¹) fun f hf => by
        have : f ≠ 0 := fun h => h0 (h ▸ by simpa using hf)
        simp [invert, this]
    · have := othersSum_inv (fun f hf h => h0 (h ▸ hf)) 1 (fs := ds)
      simp only [one_mul] at this
      rw [this, ← Array.foldl_toList, List.sum_eq_foldl]
      simp

/-- **The sum of the products `∏_{k ≠ j}` is `othersSum`**: the definition of `zeroSafePartials`,
    by places, and that of `othersSum`, by recursion, are the same sum. Induction on the list: the
    first place gives the product of the rest, every other one has the first element as a factor. -/
theorem sum_prod_erase {F : Type} [CommSemiring F] : ∀ fs : List F,
    ∑ j : Fin fs.length, ∏ k ∈ Finset.univ.erase j, fs[k] = othersSum fs
  | [] => by simp [othersSum]
  | f :: fs => by
    have h : ∀ {n : ℕ} (g : Fin n → F) (j : Fin n),
        ∏ k ∈ Finset.univ.erase j, g k = ∏ k, if k = j then 1 else g k := fun g j => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul]
      exact Finset.prod_congr rfl fun k hk => (ite_eq_right (Finset.ne_of_mem_erase hk)).symm
    have ih := sum_prod_erase fs
    simp only [h] at ih
    rw [othersSum, ← ih, Finset.mul_sum]
    simp only [h]
    change (∑ x : Fin (fs.length + 1), ∏ k : Fin (fs.length + 1), if k = x then 1 else (f :: fs)[k])
      = _
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero, Fin.prod_univ_getElem]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_succ]
      simp [(Fin.succ_ne_zero _).symm]

/-- **The zero-safe way never fails**: `Fails` is false of every list, and the fault is any. -/
theorem zeroSafePartials_like (f : Fault) :
    PartialsLike (zeroSafePartials (p := q)) (fun _ => False) f := by
  intro ds
  refine .inr ⟨id, _, rfl, ?_⟩
  rw [← sum_prod_erase ds, ← Array.foldl_toList, ← List.sum_eq_foldl, Array.toList_ofFn,
    List.sum_ofFn]
  rfl

/-- **One chunk of a lookup in the Reference** (`logup.rs:447-467`), word for word from
    `lookupExpressionsVia`, so with the way `cp` to compute the partial products: `x` is the chunk
    with its helper's evaluation, `s` the sum of the helpers and the identities so far. -/
def lkStep (cp : ChunkPartials q) (a : IdIn (Fr q)) (x : Array (Array (Expression (Fr q))) × Fr q)
    (s : Fr q × Array (Fr q)) : Except Fault (ForInStep (Fr q × Array (Fr q))) := do
  let withBeta ← mapExceptArray (fun input => do
      let v ← (do
        let vs ← mapExceptArray (fun e => Expression.evaluate
          (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e) input
        pure (Array.foldl (fun acc v => acc * a.theta + v) 0 vs) : Except Fault (Fr q))
      pure (v + a.beta)) x.1
  let partials ← cp withBeta
  pure (ForInStep.yield (s.1 + x.2, s.2.push
    (x.2 * Array.foldl (fun a b => a * b) 1 withBeta - Array.foldl (fun a b => a + b) 0 partials)))

variable {cp : ChunkPartials q} {Fails : List (Fr q) → Prop} {f : Fault}

/-- **One chunk**: the Reference's step adds the helper and the helper's identity as the contract
    computes it, or the partial products fail.

    In words: let every input expression of the chunk have a value, and let `D` be the chunk's
    denominators (`densT`). If `Fails` is true of `D` (for Rust: one of them is 0), the round of the
    loop stops with the fault `f` (for Rust: the panic at the inversion). If not, it adds the
    helper's evaluation to the sum and appends `helper · prod D - othersSum D`. Used by
    `lookupVia_run`. -/
theorem lkStep_ok (hcp : PartialsLike cp Fails f) {x : Array (Array (Expression (Fr q))) × Fr q}
    (hv : ∀ es ∈ x.1, ∀ e ∈ es, Expression.evaluate
      (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok (exprT a e))
    (s : Fr q × Array (Fr q)) :
    (Fails (densT a x.1) ∧ lkStep cp a x s = .error f) ∨
      (¬ Fails (densT a x.1) ∧ lkStep cp a x s = .ok (.yield (s.1 + x.2,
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
  change (_ ∧ (cp _ >>= _) = _) ∨ (_ ∧ (cp _ >>= _) = _)
  rw [h2]
  rcases hcp (densT a x.1) with ⟨h0, h⟩ | ⟨h0, ps, h, hs⟩
  · exact .inl ⟨h0, by rw [h]; rfl⟩
  · refine .inr ⟨h0, ?_⟩
    rw [h, ← hs]
    rfl

/-! ### The lookup -/

/-- **`Fails` is true of the denominators of some chunk** of the lookup that has a helper
    evaluation. `ev` are the lookup's evaluations, `l` the lookup cut into chunks. The Reference
    pairs chunks and helpers and leaves out what has no partner. -/
def SomeChunk (Fails : List (Fr q) → Prop) (a : IdIn (Fr q)) (ev : Logup.Evals (Fr q))
    (l : LogupChunkedArgument (Fr q)) : Prop :=
  ∃ c ∈ l.inputExpressionChunks.toList.zip ev.helperEvals.toList, Fails (densT a c.1)

/-- **A denominator of the lookup is 0**: some input of some chunk that has a helper evaluation,
    compressed by `theta`, plus `beta`. `ev` are the lookup's evaluations, `l` the lookup cut into
    chunks. The Reference pairs chunks and helpers and leaves out what has no partner. -/
def ZeroDen (a : IdIn (Fr q)) (ev : Logup.Evals (Fr q)) (l : LogupChunkedArgument (Fr q)) : Prop :=
  SomeChunk (fun ds => (0 : Fr q) ∈ ds) a ev l

/-- **A lookup's identities: the Reference's and the contract's**, for every way `cp` to compute the
    partial products.

    In words: let every expression of the lookup have a value in the Reference's evaluator (`hv`;
    for a planned key that is `lookups_lowered` with `evaluate_ok`). Then either
    * `cp` fails on no chunk, the Reference succeeds, and its identities are those of the contract
      (`lookupVals`): the boundary identity, one identity for each chunk, the identity of the
      running sum; or
    * `cp` fails on some chunk (`SomeChunk`), and the Reference stops with that fault.

    Here `a` are the values of the proof, `ev` the evaluations of this lookup, `l` the lookup after
    it was cut into chunks. If there are more chunks than helper evaluations, or fewer, both sides
    use as many as there are of both.

    Strategy: the loop over the chunks is an induction with `lkStep_ok`; the rest of the function is
    straight code.

    Used by `lookup_run`, `lookup_zeroSafe` and `partiallyVia_ok` (`QuotientV/Identities.lean`). -/
theorem lookupVia_run (hcp : PartialsLike cp Fails f) {ev : Logup.Evals (Fr q)}
    {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    match lookupExpressionsVia cp ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal with
    | .ok es => es.toList = lookupVals a ev l ∧ ¬ SomeChunk Fails a ev l
    | .error e => e = f ∧ SomeChunk Fails a ev l := by
  -- the loop over the chunks
  have hloop : ∀ (ps : List (Array (Array (Expression (Fr q))) × Fr q)) (s : Fr q × Array (Fr q)),
      (∀ p ∈ ps, p.1 ∈ l.inputExpressionChunks) →
      ((∃ c ∈ ps, Fails (densT a c.1)) ∧
        forIn ps s (lkStep cp a) = .error f) ∨
      ((¬ ∃ c ∈ ps, Fails (densT a c.1)) ∧ forIn ps s (lkStep cp a) =
        .ok (s.1 + (ps.map (·.2)).sum, s.2 ++
        (ps.map fun c => c.2 * (densT a c.1).prod - othersSum (densT a c.1)).toArray)) := by
    intro ps
    induction ps with
    | nil => intro s _; exact .inr ⟨by simp, by simp; rfl⟩
    | cons p ps ih =>
      intro s hp
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hp
      rw [List.forIn_cons]
      rcases lkStep_ok hcp (fun es hes e he => hv e (.inr (.inr ⟨_, h1, es, hes, he⟩))) s with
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
  have hrun : lookupExpressionsVia cp ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed
      a.inst a.chal = (do
        let s ← forIn (l.inputExpressionChunks.toList.zip ev.helperEvals.toList) (0, #[])
          (lkStep cp a)
        pure (#[(a.l0 + a.lLast) * ev.accumulatorEval] ++ s.2 ++
          #[((ev.accumulatorNextEval - ev.accumulatorEval - exprT a l.selector * s.1) *
            (compT a a.theta l.tableExpressions + a.beta) + ev.multiplicitiesEval) *
              (1 - (a.lLast + a.lBlind))])) := by
    unfold lookupExpressionsVia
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
    simp [lookupVals]
/-- **The Rust verifier's identities of a lookup are the contract's, or it panics**: it inverts, the
    contract does not. `lookupVia_run` at Rust's way.

    In words: let every expression of the lookup have a value (`hv`). Then either no denominator is
    0 (`ZeroDen`), the Reference succeeds, and its identities are `lookupVals`; or a denominator is
    0, and it stops with the panic at the inversion (`lookupInvertSite`), which is exclusion A1 of
    the headline statement. Used by `lookup_ok`. -/
theorem lookup_run {ev : Logup.Evals (Fr q)} {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    match Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal with
    | .ok es => es.toList = lookupVals a ev l ∧ ¬ ZeroDen a ev l
    | .error e => e = .panic lookupInvertSite ∧ ZeroDen a ev l := by
  rw [← ZeroSafe.lookupExpressionsVia_rust]
  exact lookupVia_run rustPartials_like hv

/-- **The zero-safe verifier always has the contract's identities**, with a zero denominator or
    without. `lookupVia_run` at the zero-safe way.

    In words: let every expression of the lookup have a value (`hv`). Then the zero-safe verifier
    succeeds, and its identities are `lookupVals`, what the contract computes. This is why a
    statement against that verifier needs no exclusion A1. Not said: that the identities hold. -/
theorem lookup_zeroSafe {ev : Logup.Evals (Fr q)} {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    ∃ es, lookupExpressionsVia zeroSafePartials ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice
      a.fixed a.inst a.chal = .ok es ∧ es.toList = lookupVals a ev l := by
  have h := lookupVia_run (zeroSafePartials_like (.panic "")) hv (ev := ev)
  split at h
  · exact ⟨_, ‹_›, h.1⟩
  · obtain ⟨-, _, -, h⟩ := h
    exact h.elim
end

/-- **`lookup_run` at the group order `r`.**

    In words: let every expression of the lookup have a value (`hv`). If the Reference has values
    for the lookup's identities, they are the contract's. If not, it stopped at the inversion of a
    denominator. `partiallyVia_ok` uses `lookupVia_run`, whose form its list lemma
    needs; this one is for readers and for uses at `r`. -/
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
