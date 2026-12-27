import Midfall.Proofs.Algebra.Stages.QuotientV.Lookup

/-!
# Midfall.Security.Logup (Bridge): the Reference's lookup identities as polynomials at `x`

## What this file is
Skeleton (2026-12-24; proofs completed 2026-12-27) of items 7 and 8 (completeness) of layer D: the identities of one lookup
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
* `chunkByDegree_flatten`, `chunkByDegree_fibres`, `chunk_prod_othersSum`: the Reference's chunks
  are the fibres of a chunk map (`chunkPos`), and the helper identity of a chunk, read as a list,
  is the `Finset` form of `RowIdentities.helper`.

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
  -- `eval` is a ring hom: `compT = eval ∘ compP` (induction on the fold, accumulator generalised),
  -- so the denominators agree; `List.prod`, `List.sum` and `othersSum` (induction on the list)
  -- commute with it; `List.zip_map_right` moves the evaluation of the helpers out of the pairs.
  -- Then the three parts of the list are compared one by one.
  have hcomp : ∀ (θ : Fr q) (es : Array (Expression (Fr q))),
      (compP P θ es).eval a.x = compT a θ es := by
    intro θ es
    unfold compP compT
    generalize es.toList = L
    suffices h : ∀ (S : (Fr q)[X]) (s : Fr q), S.eval a.x = s →
        (L.foldl (fun S e => S * C θ + P e) S).eval a.x
          = L.foldl (fun s e => s * θ + exprT a e) s from
      h 0 0 (by simp)
    induction L with
    | nil => intro S s h; simpa using h
    | cons e L ih => intro S s h; exact ih _ _ (by simp [h, hexpr])
  have hdens : ∀ chunk, (densP P a.theta a.beta chunk).map (eval a.x) = densT a chunk := by
    intro chunk
    simp [densP, densT, List.map_map, Function.comp_def, hcomp]
  have hothers : ∀ L : List (Fr q)[X], (othersSum L).eval a.x = othersSum (L.map (eval a.x)) := by
    intro L
    induction L with
    | nil => simp [othersSum]
    | cons f fs ih => simp [othersSum, eval_list_prod, ih]
  simp only [lookupVals, lookupPolys, List.map_append, List.map_cons, List.map_nil, hh,
    List.zip_map_right, List.map_map]
  congr 1
  · congr 1
    · -- the boundary
      simp [hl0, hlLast, hZ]
    · -- the helpers, chunk by chunk
      refine List.map_congr_left fun c _ => ?_
      simp [eval_list_prod, hothers, hdens]
  · -- the accumulator
    have hsum : ∀ L : List (Array (Array (Expression (Fr q))) × (Fr q)[X]),
        eval a.x (L.map (·.2)).sum = (L.map fun c => eval a.x c.2).sum := by
      intro L
      rw [← coe_evalRingHom, map_list_sum, List.map_map]
      rfl
    simp [hZ, hZω, hm, hlLast, hlBlind, hexpr, hcomp, hsum, Function.comp_def]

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

/-! ## Chunks are the fibres of a chunk map

`Sound.lean` reads the helper identities with a map `chunkOf` from inputs to chunks: the helper of
chunk `c` is attached to the inputs `j` with `chunkOf j = c`. The Reference instead cuts the list of
inputs into consecutive pieces (`chunkByDegree`, by Rust's `chunks(n)`). The lemmas below say the two
agree: the pieces concatenate back to the inputs (`chunkByDegree_flatten`); every piece is the list
of the inputs at the positions of one fibre of `chunkPos` (`chunkByDegree_fibres`); and the product
and the `othersSum` of a piece are the `Finset` product and the sum of products over that fibre
(`chunk_prod_othersSum`), the forms of `RowIdentities.helper`. -/

/-- **The sum of the products of all other elements, over a list without repetition, as a `Finset`
    sum.**

    * In words: for distinct indices `js`, `othersSum` of the values `g j` is
      `∑_{j ∈ js} ∏_{k ∈ js, k ≠ j} g k`, the right-hand side of the helper identity of
      `RowIdentities`.
    * Hypotheses: `js.Nodup`; with a repeated index the `Finset` would count it once.
    * Does not say: anything about the order of `js` (both sides ignore it).
    * Proof: induction on `js`; `othersSum (g j₀ :: rest) = ∏ rest + g j₀ * othersSum rest`, and
      on the right `sum_insert`, `erase_insert`, `erase_insert_of_ne`, `prod_insert`. -/
theorem othersSum_map_eq_sum {R : Type} {ι' : Type*} [CommRing R] [DecidableEq ι'] (g : ι' → R) :
    ∀ (js : List ι'), js.Nodup →
      othersSum (js.map g) = ∑ j ∈ js.toFinset, ∏ k ∈ js.toFinset.erase j, g k
  | [], _ => by simp [othersSum]
  | j₀ :: js, hnd => by
    -- split off the head on both sides; each other term gains the factor `g j₀`
    have hj₀' : j₀ ∉ js.toFinset := by simpa using (List.nodup_cons.1 hnd).1
    rw [List.map_cons, othersSum, othersSum_map_eq_sum g js (List.nodup_cons.1 hnd).2,
      List.toFinset_cons, Finset.sum_insert hj₀', Finset.erase_insert hj₀',
      ← List.prod_toFinset g (List.nodup_cons.1 hnd).2, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j₀ ≠ j := fun h => hj₀' (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h => hj₀' (Finset.mem_of_mem_erase h))]

/-- **The chunk of a position**: in the concatenation of the lists `Ls`, the number of the list
    that position `j` falls in (`0` past the end, which no statement uses). -/
def chunkPos {α : Type*} : List (List α) → ℕ → ℕ
  | [], _ => 0
  | l :: Ls, j => if j < l.length then 0 else chunkPos Ls (j - l.length) + 1

/-- **Each list of a concatenation is the fibre of `chunkPos`.**

    * In words: list number `k` of `Ls` consists of the entries of `Ls.flatten` at the positions
      `j` with `chunkPos Ls j = k`, in increasing order, each once.
    * Hypotheses: `hk`, list `k` exists.
    * Does not say: that the lists are non-empty or of any particular length.
    * Proof: induction on `Ls`. List `0` is at the positions `range l.length`
      (`getElem?_append_left`); list `k + 1` is list `k` of the tail, shifted by `l.length`
      (`getElem?_append_right`). -/
theorem chunks_fibres {α : Type*} : ∀ (Ls : List (List α)) (k : ℕ) (hk : k < Ls.length),
    ∃ js : List ℕ, js.Nodup ∧ (∀ j, j ∈ js ↔ j < Ls.flatten.length ∧ chunkPos Ls j = k) ∧
      js.map (fun j => Ls.flatten[j]?) = Ls[k].map some
  | [], k, hk => by simp at hk
  | l :: Ls, 0, _ => by
    -- the first list: the positions below its length
    refine ⟨List.range l.length, List.nodup_range, fun j => ?_, ?_⟩
    · simp only [List.mem_range, List.flatten_cons, List.length_append, chunkPos]
      constructor
      · intro hj
        exact ⟨by omega, by simp [hj]⟩
      · rintro ⟨_, h⟩
        by_contra hj
        simp [hj] at h
    · simp only [List.flatten_cons, List.getElem_cons_zero]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_map, List.length_range] at h1
        simp [List.getElem?_append_left h1, h1]
  | l :: Ls, k + 1, hk => by
    -- a later list: the positions of the tail, shifted by the length of the head
    obtain ⟨js, hnd, hmem, hmap⟩ := chunks_fibres Ls k (by simpa using hk)
    refine ⟨js.map (· + l.length), hnd.map (add_left_injective _), fun j => ?_, ?_⟩
    · simp only [List.mem_map, List.flatten_cons, List.length_append, chunkPos]
      constructor
      · rintro ⟨j', hj', rfl⟩
        obtain ⟨h1, h2⟩ := (hmem j').1 hj'
        refine ⟨by omega, ?_⟩
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, h2]
      · rintro ⟨h1, h2⟩
        by_cases hj : j < l.length
        · rw [ite_eq_left hj] at h2
          omega
        · rw [ite_eq_right hj] at h2
          exact ⟨j - l.length, (hmem _).2 ⟨by omega, by omega⟩, by omega⟩
    · simp only [List.flatten_cons, List.getElem_cons_succ, List.map_map]
      rw [← hmap]
      refine List.map_congr_left fun j _ => ?_
      simp [List.getElem?_append_right]

/-- **Rust's `chunks(n)` loop concatenates back to its input.**

    * In words: the pieces the loop appends to `acc`, put end to end, are the array `xs`.
    * Hypotheses: enough fuel (`xs.size ≤ n * fuel`), as `rustChunks` provides.
    * Does not say: how long the pieces are (`rustChunks_go`, main package, counts them).
    * Proof: induction on the fuel; one step moves `xs.take n` to `acc`, and
      `take ++ drop` is the array (`List.take_append_drop`). -/
theorem rustChunks_go_flatten {α : Type} {n : ℕ} : ∀ (fuel : ℕ) (xs : Array α)
    (acc : Array (Array α)), xs.size ≤ n * fuel →
    ((rustChunks.go fuel n xs acc).toList.map Array.toList).flatten
      = (acc.toList.map Array.toList).flatten ++ xs.toList
  | 0, xs, acc, h => by
      have h0 : xs = #[] := Array.eq_empty_of_size_eq_zero (by simpa using h)
      rw [rustChunks.go, h0]
      simp
  | fuel + 1, xs, acc, h => by
      -- one step of the loop, then the induction hypothesis
      rw [rustChunks.go]
      split
      · next h0 =>
        have h0 : xs = #[] := Array.eq_empty_of_size_eq_zero h0
        simp [h0]
      · rw [rustChunks_go_flatten fuel (xs.drop n) (acc.push (xs.take n))
          (by rw [Nat.mul_succ] at h; simp; omega)]
        have hsplit : xs.toList = (xs.take n).toList ++ (xs.drop n).toList := by
          rw [show (xs.drop n).toList = xs.toList.drop n by simp [List.take_of_length_le],
            show (xs.take n).toList = xs.toList.take n by simp, List.take_append_drop]
        simp only [Array.toList_push, List.map_append, List.flatten_append, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        rw [← hsplit]

/-- **The chunks of a lookup concatenate back to its inputs.**

    * In words: when the Reference cuts the inputs of a lookup into chunks, nothing is lost,
      repeated or reordered.
    * Hypotheses: `h`, the cut succeeds.
    * Does not say: how many chunks there are (`chunkByDegree_ok`, main package).
    * Proof: unfold `chunkByDegree` and `rustChunks` (`bind_ok`), then `rustChunks_go_flatten`
      with the fuel `xs.size / n + 1`. -/
theorem chunkByDegree_flatten {F : Type} {l : LogupBatchedArgument F} {deg : ℕ}
    {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) :
    (c.inputExpressionChunks.toList.map Array.toList).flatten = l.inputExpressions.toList := by
  -- the two binds of `chunkByDegree`, then the success branch of `rustChunks`
  obtain ⟨n, _, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨cs, h2, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  unfold rustChunks at h2
  split at h2
  · cases h2
  · next hn =>
    cases h2
    simpa using rustChunks_go_flatten (n := n) _ l.inputExpressions #[]
      (Nat.lt_mul_div_succ _ (by omega : 0 < n)).le

/-- **Each chunk of a lookup is the fibre of a chunk map on the input positions.**

    * In words: when the cut succeeds, chunk `k` consists of the inputs at the positions `j` (each
      once, in order) with `chunkPos … j = k`. So with `chunkOf := chunkPos (chunks)`, chunk `k` is
      the fibre of `chunkOf` over `k`, which is how `Sound.lean`'s `chunkSet` reads it.
    * Hypotheses: `h`, the cut succeeds; `hk`, chunk `k` exists.
    * Does not say: that the fibres are non-empty (they are, by `chunkByDegree_ok`); nor anything
      about the rows of the circuit (the row reading is a later item).
    * Proof: `chunks_fibres` on the list of chunks, rewritten with `chunkByDegree_flatten`. -/
theorem chunkByDegree_fibres {F : Type} {l : LogupBatchedArgument F} {deg : ℕ}
    {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) (k : ℕ)
    (hk : k < c.inputExpressionChunks.size) :
    ∃ js : List ℕ, js.Nodup ∧
      (∀ j, j ∈ js ↔ j < l.inputExpressions.size ∧
        chunkPos (c.inputExpressionChunks.toList.map Array.toList) j = k) ∧
      js.map (fun j => l.inputExpressions[j]?) = c.inputExpressionChunks[k].toList.map some := by
  -- the generic statement on the list of chunks, whose concatenation is the inputs
  have hf := chunkByDegree_flatten h
  obtain ⟨js, hnd, hmem, hmap⟩ := chunks_fibres (c.inputExpressionChunks.toList.map Array.toList) k
    (by simpa using hk)
  rw [hf] at hmem hmap
  refine ⟨js, hnd, fun j => by simpa using hmem j, ?_⟩
  simpa using hmap

/-- **Product and `othersSum` of a chunk, as `Finset` operations over its fibre.**

    * In words: if a chunk is the list of the entries of `xs` at the distinct positions `js`, then
      for any values `g`, the product of the chunk's values and their `othersSum` are
      `∏_{j ∈ js} g xs[j]` and `∑_{j ∈ js} ∏_{k ∈ js, k ≠ j} g xs[k]`: the two sides of
      `RowIdentities.helper` with `chunkSet` replaced by `js.toFinset`.
    * Hypotheses: `hnd`, no repeated position; `hjs`, the positions are in range; `hmap`, the
      chunk is read at those positions (the conclusion of `chunkByDegree_fibres`).
    * Does not say: anything about `g` (any function into a commutative ring).
    * Proof: the chunk is `js.map (xs[·]!)` (`List.map_injective_iff` for `some`); then
      `List.prod_toFinset` and `othersSum_map_eq_sum`. -/
theorem chunk_prod_othersSum {R : Type} [CommRing R] {α : Type} [Inhabited α] (xs : Array α)
    (chunk : List α) (js : List ℕ) (hnd : js.Nodup) (hjs : ∀ j ∈ js, j < xs.size)
    (hmap : js.map (fun j => xs[j]?) = chunk.map some) (g : α → R) :
    (chunk.map g).prod = ∏ j ∈ js.toFinset, g xs[j]! ∧
      othersSum (chunk.map g) = ∑ j ∈ js.toFinset, ∏ k ∈ js.toFinset.erase j, g xs[k]! := by
  -- the chunk as a map over the positions, then the two `Finset` forms
  have hchunk : chunk = js.map (fun j => xs[j]!) := by
    refine List.map_injective_iff.2 (Option.some_injective α) ?_
    rw [← hmap, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp [hjs j hj]
  subst hchunk
  rw [List.map_map]
  exact ⟨(List.prod_toFinset _ hnd).symm, othersSum_map_eq_sum _ js hnd⟩

end Midfall.Security.Logup
