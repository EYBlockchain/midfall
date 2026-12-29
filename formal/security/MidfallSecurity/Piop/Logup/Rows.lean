import MidfallSecurity.Piop.Logup.Bridge
import MidfallSecurity.Piop.Logup.Sound
import MidfallSecurity.Piop.Permutation.Polys
import MidfallSecurity.Piop.Vanishing.Gates

/-!
# Row reading of the lookup identity polynomials (`lookupPolys`)

## What this file is

S6a of `docs/security/F-assembly.md` (§3.3) and the work item "Row reading of `lookupPolys` on
the domain, `Rows` from Core's `denote`" of `docs/security/D-logup.md`: the polynomials of
`lookupPolys` (`Piop/Logup/Bridge.lean`) evaluated at the domain rows `ω ^ i` are the row
expressions of layer D's `RowIdentities` (`Piop/Logup/Sound.lean`), with every expression read
by Core's `Circuit.denote` (`Core/Circuit.lean`).

## What it is for

The assembly's S6 step: from "the lookup polynomials vanish on the domain rows" (layer B's
quotient at `x`) derive `RowIdentities` for the rows read by `denote`, and so `lookups_sound`
("every lookup holds, or `θ` or `β` is bad"). Conversely, `RowIdentities` on the rows makes the
polynomials vanish on the domain (the completeness direction).

## Where it sits

Imports `Logup/Bridge.lean` (the polynomials), `Logup/Sound.lean` (`RowIdentities`, `Rows`,
`compress`), `Piop/Permutation/Polys.lean` (`lag`, `eval_lag`, `lActive`, `eval_lActive`) and
`Piop/Vanishing/Gates.lean` (`denotePoly`, `eval_denotePoly_pow`, `Tables`, `tables_eval_eq_denote`).
Nothing imports it yet; the assembly (S5/S6) is to import it.

## The main declarations

* `lookupChunks`, `lookupInputTuples`, `numInputTuples`, `numLookupChunks`, `chunkOf`: the chunks
  of a `LogupChunkedArgument` as a `List`, its flattened inputs, and the map from input positions
  to chunk positions (via `chunkPos` of `Bridge.lean`).
* `lookupRows`: the `Rows` of a lookup on a circuit and assignment, every entry read by Core's
  `Circuit.denote` (`sel`, `input`, `table`).
* `eval_lookupPolys_boundary`, `eval_lookupPolys_helper`, `eval_lookupPolys_accumulator`: what
  each family of `lookupPolys` evaluates to at a domain row `ω ^ i`.
* `rowIdentities_of_zeroOnRows`: if all polynomials of `lookupPolys` vanish on the domain (and
  the helper list matches the chunks, the Lagrange factors are the ones of the domain, `Zω` is
  `Z(ωX)`, and the products `lLast + lBlind` are the active complement), then the row identities
  `RowIdentities` hold for `lookupRows`, the helper values `h`, the multiplicities `m` and the
  accumulator `Z`.
* `zeroOnRows_lookupPolys_iff`: the equivalence, under the same side conditions, for a positive
  number of usable rows (`0 < C.usable`).
* `rowIdentities_of_denotePoly`: the same from a polynomial environment interpolating the
  circuit's tables (`P = denotePoly env`), with Core's `denote` on the rows.

## How to read it

`lookupPolys P θ β l0 lLast lBlind Z Zω m hs l` has three blocks: the boundary polynomial
`(l0 + lLast) · Z`; one helper polynomial per chunk `h_c · ∏(compP θ f_j + β) − othersSum`;
and the accumulator polynomial, gated by `1 − (lLast + lBlind)`. On the rows `ω ^ i`:
`l0 = lag ω n 0` is `1` on row `0`, `lLast = lag ω n u` is `1` on row `u`, and
`1 − (lLast + lBlind) = lActive ω n u` is `1` on the usable rows `i < u` and `0` elsewhere
(`eval_lag`, `eval_lActive`). The expressions read row `i` through `Circuit.denote`, and
`eval_compP` turns the Horner fold `compP` into `compress θ` on the row values. The helper
product conversion to the `Finset` `chunkSet` uses `chunks_fibres` and `chunk_prod_othersSum`
(`Logup/Bridge.lean`).

## What it does not do

No connection to commitments, openings, or the verifier's run (layers E and F); no hypothesis on
the number of chunks beyond `hs.length = l.inputExpressionChunks.size`. The boundary identity
`(l0 + lLast) · Z` at row `0` when `u = 0` is `2 · Z(ω^0)`; the equivalence below assumes
`0 < C.usable`, as `KeyShape.blinding` gives `b + 1 < n`.
-/

set_option autoImplicit false

open Polynomial Finset Midfall Midfall.Halo2 Midfall.Proofs.Algebra.Stages
open Midfall.Security.Permutation (lag lActive eval_lag eval_lActive)
open Midfall.Security.Vanishing (ZeroOnRows eval_denotePoly_pow Interpolates tables_eval_eq_denote PolyEnv denotePoly)

namespace Midfall.Security.Logup

variable {q : ℕ} [Fact (Nat.Prime q)]

/-! ## Evaluation helpers -/

/-- **Evaluation commutes with `othersSum`.** -/
theorem eval_othersSum (x : Fr q) (L : List (Fr q)[X]) :
    (othersSum L).eval x = othersSum (L.map (fun p => p.eval x)) := by
  -- Induction on the list; `othersSum (f :: fs) = fs.prod + f * othersSum fs`.
  induction L with
  | nil => simp [othersSum]
  | cons f fs ih => simp [othersSum, eval_list_prod, ih]

/-- **Evaluation of the denominators of a chunk.** -/
theorem eval_densP (P : Expression (Fr q) → (Fr q)[X]) (θ β : Fr q)
    (chunk : Array (Array (Expression (Fr q)))) (x : Fr q) :
    (densP P θ β chunk).map (fun p => p.eval x) =
      chunk.toList.map (fun es => (compP P θ es).eval x + β) := by
  -- `densP` maps `es ↦ compP P θ es + C β`; evaluation sends `C β` to `β`.
  simp [densP, List.map_map, Function.comp_def]

/-- **Evaluation of a Horner compression of expressions.** -/
theorem eval_compP (P : Expression (Fr q) → (Fr q)[X]) (θ : Fr q)
    (es : Array (Expression (Fr q))) (x : Fr q) (v : Expression (Fr q) → Fr q)
    (hv : ∀ e, (P e).eval x = v e) :
    (compP P θ es).eval x = compress θ (es.toList.map v) := by
  -- Generalise the accumulator of the left fold: `Q.eval x = s` is preserved, and the scalar
  -- fold is `compress`.
  unfold compP compress
  generalize es.toList = L
  have key : ∀ (Q : (Fr q)[X]) (s : Fr q), Q.eval x = s →
      (L.foldl (fun S e => S * C θ + P e) Q).eval x =
        (L.map v).foldl (fun s w => s * θ + w) s := by
    induction L with
    | nil => intro Q s h; simpa using h
    | cons e L ih =>
      intro Q s h
      simp only [List.foldl_cons, List.map_cons]
      apply ih (Q * C θ + P e) (s * θ + v e)
      simp [h, hv e]
  exact key 0 0 (by simp)


/-- **Evaluation of one helper identity polynomial at a domain row.** -/
theorem eval_lookupPolys_helper (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (P : Expression (Fr q) → (Fr q)[X])
    (hP : ∀ e i, i < C.n → (P e).eval (C.ω ^ i) = C.denote chal inst w i e)
    (θ β : Fr q) (l : LogupChunkedArgument (Fr q))
    (hs : List (Fr q)[X]) (chunk : Array (Array (Expression (Fr q)))) (h : (Fr q)[X])
    (hpair : (chunk, h) ∈ l.inputExpressionChunks.toList.zip hs)
    {i : ℕ} (hi : i < C.n) :
    (h * (densP P θ β chunk).prod - othersSum (densP P θ β chunk)).eval (C.ω ^ i) =
      h.eval (C.ω ^ i) *
          (chunk.toList.map (fun es => compress θ
            (es.toList.map (fun e => C.denote chal inst w i e)) + β)).prod -
        othersSum (chunk.toList.map (fun es => compress θ
          (es.toList.map (fun e => C.denote chal inst w i e)) + β)) := by
  -- Evaluate the product and `othersSum`, then each compressed expression.
  rw [eval_sub, eval_mul, eval_list_prod, eval_othersSum, eval_densP]
  have hmap : (chunk.toList.map (fun es => (compP P θ es).eval (C.ω ^ i) + β)) =
      chunk.toList.map (fun es => compress θ
        (es.toList.map (fun e => C.denote chal inst w i e)) + β) := by
    refine List.map_congr_left fun es _ => ?_
    rw [eval_compP P θ es (C.ω ^ i) _ (fun e => hP e i hi)]
  rw [hmap]

/-! ## Chunks, input positions, and the rows of a lookup -/

namespace LookupChunks

/-- The chunks of a chunked lookup as a list of lists of input tuples. -/
def lookupChunks (l : LogupChunkedArgument (Fr q)) :
    List (List (Array (Expression (Fr q)))) :=
  l.inputExpressionChunks.toList.map Array.toList

/-- The flattened input tuples of a chunked lookup. -/
def lookupInputTuples (l : LogupChunkedArgument (Fr q)) :
    List (Array (Expression (Fr q))) :=
  (lookupChunks l).flatten

/-- The number of input tuples of a chunked lookup. -/
def numInputTuples (l : LogupChunkedArgument (Fr q)) : ℕ :=
  (lookupInputTuples l).length

/-- The number of chunks of a chunked lookup. -/
def numLookupChunks (l : LogupChunkedArgument (Fr q)) : ℕ :=
  l.inputExpressionChunks.size

/-- **`chunkPos` is below the number of chunks on a flattened position.** -/
theorem chunkPos_lt {α : Type*} : ∀ (Ls : List (List α)) (j : ℕ),
    j < Ls.flatten.length → chunkPos Ls j < Ls.length
  | [], j, hj => by simp at hj
  | l :: Ls, j, hj => by
    by_cases h : j < l.length
    · -- first chunk: position 0
      simp only [chunkPos, if_pos h, List.length_cons]
      exact Nat.zero_lt_succ _
    · -- later chunk: position of the tail plus one
      rw [chunkPos]
      simp only [if_neg h, List.length_cons]
      have hj' : j - l.length < Ls.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hj
        omega
      have := chunkPos_lt Ls (j - l.length) hj'
      omega

/-- **The chunk of an input position**: position `j` of the flattened inputs lies in chunk
    `chunkPos` of the chunk list, which is a valid `Fin (numLookupChunks l)`. -/
noncomputable def chunkOf (l : LogupChunkedArgument (Fr q))
    (j : Fin (numInputTuples l)) : Fin (numLookupChunks l) :=
  ⟨chunkPos (lookupChunks l) j.val, by
    by_cases hm : 0 < numLookupChunks l
    · have hlen : (lookupChunks l).length = numLookupChunks l := by
        simp [lookupChunks, numLookupChunks]
      have hlt : j.val < (lookupChunks l).flatten.length := by
        simpa [numInputTuples, lookupInputTuples] using j.isLt
      have := chunkPos_lt (lookupChunks l) j.val hlt
      rwa [hlen] at this
    · exfalso
      have h0 : numLookupChunks l = 0 := Nat.eq_zero_of_not_pos hm
      have hlen : l.inputExpressionChunks.toList.length = 0 := by
        simpa [numLookupChunks] using h0
      have hempty : l.inputExpressionChunks.toList = [] := List.length_eq_zero_iff.mp hlen
      have hK : numInputTuples l = 0 := by
        simp [numInputTuples, lookupInputTuples, lookupChunks, hempty]
      have := j.isLt
      omega⟩

/-- **The `c`-th chunk as an array.** -/
def chunkArray (l : LogupChunkedArgument (Fr q)) (c : Fin (numLookupChunks l)) :
    Array (Array (Expression (Fr q))) :=
  l.inputExpressionChunks[c.val]'(by simpa [numLookupChunks] using c.isLt)

/-- **The chunk `c` is the fibre of `chunkOf`**: there is a list `js` of the positions of its
    entries in the flattened inputs, exactly the inputs sent to `c` by `chunkOf`. -/
theorem exists_chunk_fibre (l : LogupChunkedArgument (Fr q))
    (c : Fin (numLookupChunks l)) :
    ∃ js : List ℕ, js.Nodup ∧
      (∀ n, n ∈ js ↔ n < numInputTuples l ∧ chunkPos (lookupChunks l) n = c.val) ∧
      js.map (fun n => (lookupInputTuples l)[n]?) = (chunkArray l c).toList.map some := by
  have hk : c.val < (lookupChunks l).length := by
    simpa [lookupChunks, numLookupChunks] using c.isLt
  obtain ⟨js, hnd, hmem, hmap⟩ := chunks_fibres (lookupChunks l) c.val hk
  refine ⟨js, hnd, fun n => ?_, ?_⟩
  · rw [hmem n]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [numInputTuples, lookupInputTuples] using h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [numInputTuples, lookupInputTuples] using h1, h2⟩
  · have hget : ((lookupChunks l)[c.val]'hk) = (chunkArray l c).toList := by
      simp [lookupChunks, chunkArray, List.getElem_map]
    simpa [lookupInputTuples, hget] using hmap

/-- **Products over a `Finset` of `Fin` positions, read as natural positions.** -/
theorem prod_fin_eq_nat {M : Type*} [CommMonoid M] {K : ℕ}
    (g : Fin K → M) (s : Finset (Fin K)) (t : Finset ℕ)
    (h : ∀ j : Fin K, j ∈ s ↔ j.val ∈ t)
    (hsurj : ∀ n ∈ t, ∃ j : Fin K, j ∈ s ∧ j.val = n) :
    (∏ j ∈ s, g j) = ∏ n ∈ t, (if hn : n < K then g ⟨n, hn⟩ else 1) := by
  refine Finset.prod_bij (fun (j : Fin K) (hj : j ∈ s) => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact (h j).1 hj
  · intro j₁ _ j₂ _ heq
    exact Fin.ext heq
  · intro n hn
    obtain ⟨j, hj, hjn⟩ := hsurj n hn
    exact ⟨j, hj, hjn⟩
  · intro j hj
    simp [j.isLt]

/-- **Sums over a `Finset` of `Fin` positions, read as natural positions.** -/
theorem sum_fin_eq_nat {M : Type*} [AddCommMonoid M] {K : ℕ}
    (g : Fin K → M) (s : Finset (Fin K)) (t : Finset ℕ)
    (h : ∀ j : Fin K, j ∈ s ↔ j.val ∈ t)
    (hsurj : ∀ n ∈ t, ∃ j : Fin K, j ∈ s ∧ j.val = n) :
    (∑ j ∈ s, g j) = ∑ n ∈ t, (if hn : n < K then g ⟨n, hn⟩ else 0) := by
  refine Finset.sum_bij (fun (j : Fin K) (hj : j ∈ s) => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact (h j).1 hj
  · intro j₁ _ j₂ _ heq
    exact Fin.ext heq
  · intro n hn
    obtain ⟨j, hj, hjn⟩ := hsurj n hn
    exact ⟨j, hj, hjn⟩
  · intro j hj
    simp [j.isLt]

end LookupChunks

open LookupChunks

/-- **The rows of a lookup read by Core's `Circuit.denote`.** -/
noncomputable def lookupRows (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q)) :
    Rows (Fr q) (Fin (numInputTuples l)) where
  sel i := C.denote chal inst w i l.selector
  input i j := ((lookupInputTuples l).get ⟨j.val, j.isLt⟩).toList.map
    (fun e => C.denote chal inst w i e)
  table i := l.tableExpressions.toList.map (fun e => C.denote chal inst w i e)

@[simp] theorem lookupRows_sel (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q)) (i : ℕ) :
    (lookupRows C chal inst w l).sel i = C.denote chal inst w i l.selector := rfl

@[simp] theorem lookupRows_input (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q)) (i : ℕ)
    (j : Fin (numInputTuples l)) :
    (lookupRows C chal inst w l).input i j =
      ((lookupInputTuples l).get ⟨j.val, j.isLt⟩).toList.map
        (fun e => C.denote chal inst w i e) := rfl

@[simp] theorem lookupRows_table (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q)) (i : ℕ) :
    (lookupRows C chal inst w l).table i =
      l.tableExpressions.toList.map (fun e => C.denote chal inst w i e) := rfl

/-- **The usable rows of a circuit are below its rows.** -/
theorem usable_lt_n {F : Type} (C : Circuit F) : C.usable < C.n := by
  have hn : 0 < C.n := Nat.two_pow_pos C.k
  have hb : 0 < C.blinding + 1 := Nat.succ_pos _
  unfold Circuit.usable
  exact Nat.sub_lt hn hb


/-- **The helper pair of chunk `c` is in the zipped list.** -/
theorem mem_zip_chunkArray (l : LogupChunkedArgument (Fr q)) (hs : List (Fr q)[X])
    (hslen : hs.length = numLookupChunks l) (c : Fin (numLookupChunks l)) :
    (chunkArray l c, hs.getD c.val 0) ∈ l.inputExpressionChunks.toList.zip hs := by
  have hc : c.val < l.inputExpressionChunks.toList.length := by
    simpa [numLookupChunks] using c.isLt
  have hh : c.val < hs.length := by omega
  rw [List.mem_iff_getElem?]
  refine ⟨c.val, ?_⟩
  rw [List.getElem?_zip_eq_some]
  constructor
  · simp [chunkArray, hc]
  · simp [List.getD, hh]

/-- **A chunk's helper, read on a row, in the `Finset` form of `RowIdentities.helper`.** -/
theorem helper_row_finset (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (P : Expression (Fr q) → (Fr q)[X])
    (hP : ∀ e i, i < C.n → (P e).eval (C.ω ^ i) = C.denote chal inst w i e)
    (θ β : Fr q) (l : LogupChunkedArgument (Fr q))
    (hs : List (Fr q)[X]) (hslen : hs.length = numLookupChunks l)
    (c : Fin (numLookupChunks l)) {i : ℕ} (hi : i < C.n) :
    (((hs.getD c.val 0) * (densP P θ β (chunkArray l c)).prod -
        othersSum (densP P θ β (chunkArray l c))).eval (C.ω ^ i)) =
      (hs.getD c.val 0).eval (C.ω ^ i) *
          (∏ j ∈ chunkSet (chunkOf l) c,
            (compress θ ((lookupRows C chal inst w l).input i j) + β)) -
        ∑ j ∈ chunkSet (chunkOf l) c,
          ∏ k ∈ (chunkSet (chunkOf l) c).erase j,
            (compress θ ((lookupRows C chal inst w l).input i k) + β) := by
  classical
  -- Evaluate the polynomial identity on row `i`.
  rw [eval_lookupPolys_helper C chal inst w P hP θ β l hs (chunkArray l c)
    (hs.getD c.val 0) (mem_zip_chunkArray l hs hslen c) hi]
  -- The chunk fibre.
  obtain ⟨js, hnd, hmem, hmap⟩ := exists_chunk_fibre l c
  
  let g : Array (Expression (Fr q)) → Fr q := fun es =>
    compress θ (es.toList.map (fun e => C.denote chal inst w i e)) + β
  have hxs : ∀ n ∈ js, n < (numInputTuples l) := fun n hn => (hmem n).1 hn |>.1
  have hmap' : js.map (fun n => (lookupInputTuples l).toArray[n]?) =
      (chunkArray l c).toList.map some := by
    simpa using hmap
  have hprodsum := chunk_prod_othersSum (lookupInputTuples l).toArray
    (chunkArray l c).toList js hnd
    (fun n hn => by
      show n < (lookupInputTuples l).toArray.size
      simpa [List.size_toArray, numInputTuples] using hxs n hn) hmap' g
  -- The fibre membership is `chunkSet`.
  have hiff : ∀ j : Fin (numInputTuples l), j ∈ chunkSet (chunkOf l) c ↔ j.val ∈ js.toFinset := by
    intro j
    simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    rw [hmem j.val]
    constructor
    · intro hj
      exact ⟨j.isLt, congrArg Fin.val hj⟩
    · rintro ⟨-, hpos⟩
      exact Fin.ext hpos
  have hsurj : ∀ n ∈ js.toFinset, ∃ j : Fin (numInputTuples l), j ∈ chunkSet (chunkOf l) c ∧ j.val = n := by
    intro n hn
    have hmn := (hmem n).1 (List.mem_toFinset.1 hn)
    refine ⟨⟨n, hmn.1⟩, ?_, rfl⟩
    simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.ext hmn.2
  -- Rewrite `g` on a fibre position as the compressed `lookupRows.input`.
  have hgval : ∀ (n : ℕ) (hn : n < (numInputTuples l)),
      g ((lookupInputTuples l).toArray[n]!) =
        compress θ ((lookupRows C chal inst w l).input i ⟨n, hn⟩) + β := by
    intro n hn
    have hn' : n < (lookupInputTuples l).length := by
      simpa [numInputTuples] using hn
    have hval : (lookupInputTuples l).toArray[n]! =
        (lookupInputTuples l).get ⟨n, hn⟩ := by
      rw [Array.getElem!_eq_getD]
      simp [List.getElem?_eq_getElem hn']
    simp [g, hval, lookupRows_input]
  -- The formal product over `js`.
  let f : Fin (numInputTuples l) → Fr q := fun j =>
    compress θ ((lookupRows C chal inst w l).input i j) + β
  have hprod_nat := prod_fin_eq_nat f (chunkSet (chunkOf l) c) js.toFinset hiff hsurj
  have hprod_js :
      (∏ n ∈ js.toFinset, g ((lookupInputTuples l).toArray[n]!)) =
        ∏ n ∈ js.toFinset, (if hn : n < (numInputTuples l) then f ⟨n, hn⟩ else 1) := by
    refine Finset.prod_congr rfl fun n hn => ?_
    have hnK := hxs n (List.mem_toFinset.1 hn)
    rw [dif_pos hnK, hgval n hnK]
  -- The formal sum over `js`, with the erased products.
  have herase_prod : ∀ j : Fin (numInputTuples l),
      (∏ k ∈ (chunkSet (chunkOf l) c).erase j, f k) =
        ∏ n ∈ js.toFinset.erase j.val,
          (if hn : n < (numInputTuples l) then f ⟨n, hn⟩ else 1) := by
    intro j
    have hiff' : ∀ k : Fin (numInputTuples l),
        k ∈ (chunkSet (chunkOf l) c).erase j ↔ k.val ∈ js.toFinset.erase j.val := by
      intro k
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hne, hk⟩
        exact ⟨fun h => hne (Fin.ext h), (hiff k).1 hk⟩
      · rintro ⟨hne, hk⟩
        exact ⟨fun h => hne (congrArg Fin.val h), (hiff k).2 hk⟩
    have hsurj' : ∀ n ∈ js.toFinset.erase j.val,
        ∃ k : Fin (numInputTuples l), k ∈ (chunkSet (chunkOf l) c).erase j ∧ k.val = n := by
      intro n hn
      have hn' : n ∈ js.toFinset := (Finset.mem_erase.1 hn).2
      have hne : n ≠ j.val := (Finset.mem_erase.1 hn).1
      obtain ⟨k, hk, hkn⟩ := hsurj n hn'
      refine ⟨k, ?_, hkn⟩
      simp only [Finset.mem_erase]
      refine ⟨?_, hk⟩
      intro hkj
      apply hne
      rw [← hkn, hkj]
    exact prod_fin_eq_nat f ((chunkSet (chunkOf l) c).erase j) (js.toFinset.erase j.val)
      hiff' hsurj'
  have hsum_nat := sum_fin_eq_nat
    (fun j : Fin (numInputTuples l) => ∏ k ∈ (chunkSet (chunkOf l) c).erase j, f k)
    (chunkSet (chunkOf l) c) js.toFinset hiff hsurj
  have hsum_js :
      (∑ n ∈ js.toFinset, ∏ k ∈ js.toFinset.erase n,
          g ((lookupInputTuples l).toArray[k]!)) =
        ∑ n ∈ js.toFinset,
          (if hn : n < (numInputTuples l) then (∏ k ∈ (chunkSet (chunkOf l) c).erase ⟨n, hn⟩, f k)
            else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnK := hxs n (List.mem_toFinset.1 hn)
    rw [dif_pos hnK]
    -- rewrite inner product pointwise (every index in the erased set is in the fibre)
    calc
      (∏ k ∈ js.toFinset.erase n, g ((lookupInputTuples l).toArray[k]!))
          = ∏ k ∈ js.toFinset.erase n,
              (if hk : k < (numInputTuples l) then f ⟨k, hk⟩ else 1) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hk' := List.mem_toFinset.1 (Finset.mem_erase.1 hk).2
            have hkK := hxs k hk'
            rw [dif_pos hkK, hgval k hkK]
      _ = ∏ k ∈ (chunkSet (chunkOf l) c).erase ⟨n, hnK⟩, f k :=
            (herase_prod ⟨n, hnK⟩).symm
  -- Assemble.
  have hprod := hprodsum.1
  have hsum := hprodsum.2
  -- rewrite the chunk list maps and apply the two equalities
  rw [hprod, hprod_js, ← hprod_nat]
  rw [hsum, hsum_js, ← hsum_nat]

/-- **Evaluation commutes with a list sum.** -/
theorem eval_list_sum_aux (x : Fr q) (L : List (Fr q)[X]) :
    (L.sum).eval x = (L.map (fun p => p.eval x)).sum := by
  induction L with
  | nil => simp
  | cons f fs ih => simp [ih]

/-- **The sum of a list is the sum over `Fin` indices.** -/
theorem list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] (L : List M) :
    L.sum = ∑ i : Fin L.length, L.get i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons, ih]
    show a + ∑ i : Fin L.length, L.get i = ∑ i : Fin (L.length + 1), (a :: L).get i
    rw [Fin.sum_univ_succ]
    simp

/-- **The helper term of the accumulator is the sum of the first `m` helpers.** -/
theorem sum_zip_map_snd_eq_fin {M : Type*} [AddCommMonoid M]
    (l : LogupChunkedArgument (Fr q)) (hs : List (Fr q)[X])
    (f : (Fr q)[X] → M) (hslen : hs.length = numLookupChunks l) :
    ((l.inputExpressionChunks.toList.zip hs).map (fun p => f p.2)).sum =
      ∑ c : Fin (numLookupChunks l), f (hs.getD c.val 0) := by
  have hlen : l.inputExpressionChunks.toList.length = hs.length := by
    simp [numLookupChunks, hslen]
  have hzip : (l.inputExpressionChunks.toList.zip hs).map Prod.snd = hs := by
    apply List.map_snd_zip
    omega
  have hmap : (l.inputExpressionChunks.toList.zip hs).map (fun p => f p.2) = hs.map f := by
    rw [show (fun p : Array (Array (Expression (Fr q))) × (Fr q)[X] => f p.2) =
      f ∘ Prod.snd from rfl, ← List.map_map, hzip]
  have hlen_map : (hs.map f).length = hs.length := by simp
  rw [hmap, list_sum_eq_fin_sum (hs.map f)]
  refine Finset.sum_bij (fun (i : Fin (hs.map f).length) _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro i hi; simp
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro c hc
    refine ⟨⟨c.val, by omega⟩, by simp, rfl⟩
  · intro i hi
    have hi' : i.val < hs.length := by
      simpa [hlen_map] using i.isLt
    have h1 : (hs.map f).get i = f (hs.get ⟨i.val, hi'⟩) := by
      simp
    have h2 : hs.getD i.val 0 = hs.get ⟨i.val, hi'⟩ := by
      simp [List.getD, hi']
    rw [h1, h2]

/-- **Evaluation of the boundary polynomial at a domain row.** -/
theorem eval_lookupPolys_boundary (C : Circuit (Fr q)) (l0 lLast Z : (Fr q)[X])
    (hω : IsPrimitiveRoot C.ω C.n)
    (hl0 : l0 = lag C.ω C.n 0)
    (hlLast : lLast = lag C.ω C.n C.usable)
    {i : ℕ} (hi : i < C.n) :
    ((l0 + lLast) * Z).eval (C.ω ^ i) =
      ((if i = 0 then (1 : Fr q) else 0) +
        (if i = C.usable then (1 : Fr q) else 0)) * Z.eval (C.ω ^ i) := by
  rw [hl0, hlLast, eval_mul, eval_add]
  congr 1
  rw [eval_lag hω (Nat.two_pow_pos C.k) hi,
    eval_lag hω (usable_lt_n C) hi]

/-- **Evaluation of the accumulator polynomial at a domain row.** -/
theorem eval_lookupPolys_accumulator (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (P : Expression (Fr q) → (Fr q)[X])
    (hP : ∀ e i, i < C.n → (P e).eval (C.ω ^ i) = C.denote chal inst w i e)
    (θ β : Fr q) (l : LogupChunkedArgument (Fr q))
    (lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X])
    (hslen : hs.length = numLookupChunks l)
    (hω : IsPrimitiveRoot C.ω C.n)
    (hlLast : lLast = lag C.ω C.n C.usable)
    (hlBlind : lBlind = ∑ r ∈ Finset.Ico (C.usable + 1) C.n, lag C.ω C.n r)
    (hZω : Zω = Z.comp (Polynomial.C C.ω * X)) {i : ℕ} (hi : i < C.n) :
    (((((Zω - Z - P l.selector * ((l.inputExpressionChunks.toList.zip hs).map
        (fun p => p.2)).sum) * (compP P θ l.tableExpressions + Polynomial.C β) + m) *
        (1 - (lLast + lBlind))).eval (C.ω ^ i))) =
      (((Z.eval (C.ω ^ (i + 1)) - Z.eval (C.ω ^ i) -
          C.denote chal inst w i l.selector *
            ∑ c : Fin (numLookupChunks l), (hs.getD c.val 0).eval (C.ω ^ i)) *
        (compress θ (l.tableExpressions.toList.map (fun e =>
          C.denote chal inst w i e)) + β) + m.eval (C.ω ^ i)) *
        (if i < C.usable then (1 : Fr q) else 0)) := by
  -- Evaluate the active factor, the helpers sum, `Z(ωX)`, the table and the selector.
  have hactive : (1 - (lLast + lBlind)).eval (C.ω ^ i) =
      if i < C.usable then (1 : Fr q) else 0 := by
    rw [hlLast, hlBlind]
    change (lActive C.ω C.n C.usable).eval (C.ω ^ i) = _
    exact eval_lActive hω (usable_lt_n C) hi
  have hsum_eval : ((((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum).eval
        (C.ω ^ i)) =
      ∑ c : Fin (numLookupChunks l), (hs.getD c.val 0).eval (C.ω ^ i) := by
    rw [eval_list_sum_aux, List.map_map]
    exact sum_zip_map_snd_eq_fin l hs (fun p => p.eval (C.ω ^ i)) hslen
  have hZω_eval : Zω.eval (C.ω ^ i) = Z.eval (C.ω ^ (i + 1)) := by
    rw [hZω, eval_comp, eval_mul, eval_C, eval_X, pow_succ']
  have htable_eval : (compP P θ l.tableExpressions).eval (C.ω ^ i) =
      compress θ (l.tableExpressions.toList.map (fun e =>
        C.denote chal inst w i e)) := by
    rw [eval_compP P θ l.tableExpressions (C.ω ^ i) _ (fun e => hP e i hi)]
  have hsel_eval : (P l.selector).eval (C.ω ^ i) =
      C.denote chal inst w i l.selector := hP l.selector i hi
  -- Expand all evaluations.
  rw [eval_mul, hactive]
  simp only [eval_add, eval_sub, eval_mul, eval_C]
  rw [hZω_eval, hsel_eval, hsum_eval, htable_eval]

/-- **From vanishing of the lookup polynomials on the domain to the row identities** for
    the rows read by Core's `Circuit.denote`. -/
theorem rowIdentities_of_zeroOnRows (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q))
    (P : Expression (Fr q) → (Fr q)[X])
    (hP : ∀ e i, i < C.n → (P e).eval (C.ω ^ i) = C.denote chal inst w i e)
    (θ β : Fr q) (l0 lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X])
    (hω : IsPrimitiveRoot C.ω C.n)
    (hzero : 0 < C.usable)
    (hl0 : l0 = lag C.ω C.n 0)
    (hlLast : lLast = lag C.ω C.n C.usable)
    (hlBlind : lBlind = ∑ r ∈ Finset.Ico (C.usable + 1) C.n, lag C.ω C.n r)
    (hZω : Zω = Z.comp (Polynomial.C C.ω * X))
    (hslen : hs.length = numLookupChunks l)
    (hvan : ∀ q ∈ lookupPolys P θ β l0 lLast lBlind Z Zω m hs l,
      ZeroOnRows C.ω C.n q) :
    RowIdentities C.usable C.n (chunkOf l)
      (lookupRows C chal inst w l).sel
      (fun i j => compress θ ((lookupRows C chal inst w l).input i j))
      (fun i => compress θ ((lookupRows C chal inst w l).table i))
      (fun i => m.eval (C.ω ^ i)) β
      (fun c i => (hs.getD c.val 0).eval (C.ω ^ i))
      (fun i => Z.eval (C.ω ^ i)) := by
  classical
  -- Membership of the three blocks of `lookupPolys`.
  have hmemB : (l0 + lLast) * Z ∈
      lookupPolys P θ β l0 lLast lBlind Z Zω m hs l := by
    simp [lookupPolys]
  have hmemA : (((Zω - Z - P l.selector *
        ((l.inputExpressionChunks.toList.zip hs).map (fun p => p.2)).sum) *
        (compP P θ l.tableExpressions + Polynomial.C β) + m) *
        (1 - (lLast + lBlind))) ∈
      lookupPolys P θ β l0 lLast lBlind Z Zω m hs l := by
    simp [lookupPolys]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- boundary at row 0
    have h0 := hvan _ hmemB 0 (Nat.two_pow_pos C.k)
    rw [eval_lookupPolys_boundary C l0 lLast Z hω hl0 hlLast (Nat.two_pow_pos C.k)] at h0
    have h0ne : (0 : ℕ) ≠ C.usable := by omega
    simp [h0ne] at h0
    simpa using h0
  · -- boundary at row `u`
    have hu := usable_lt_n C
    have h0 := hvan _ hmemB C.usable hu
    rw [eval_lookupPolys_boundary C l0 lLast Z hω hl0 hlLast hu] at h0
    have hune : C.usable ≠ 0 := by omega
    simp [hune] at h0
    simpa using h0
  · -- helper identities
    intro c i hi
    have hmemH : (hs.getD c.val 0) * (densP P θ β (chunkArray l c)).prod -
        othersSum (densP P θ β (chunkArray l c)) ∈
        lookupPolys P θ β l0 lLast lBlind Z Zω m hs l := by
      unfold lookupPolys
      dsimp only
      refine List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr ?_)))
      exact List.mem_map.2 ⟨(chunkArray l c, hs.getD c.val 0),
        mem_zip_chunkArray l hs hslen c, rfl⟩
    have hrow := hvan _ hmemH i hi
    rw [helper_row_finset C chal inst w P hP θ β l hs hslen c hi] at hrow
    exact sub_eq_zero.1 hrow
  · -- accumulator identity on the usable rows
    intro i hiU
    have hi : i < C.n := lt_trans hiU (usable_lt_n C)
    have hacc := hvan _ hmemA i hi
    rw [eval_lookupPolys_accumulator C chal inst w P hP θ β l lLast lBlind Z Zω m hs
      hslen hω hlLast hlBlind hZω hi] at hacc
    have hif : (if i < C.usable then (1 : Fr q) else 0) = 1 := by rw [if_pos hiU]
    rw [hif, mul_one] at hacc
    exact hacc


/-- **Membership in the zipped helper list is a chunk index.** -/
theorem mem_zip_chunkArray_iff (l : LogupChunkedArgument (Fr q)) (hs : List (Fr q)[X])
    (hslen : hs.length = numLookupChunks l)
    (chunk : Array (Array (Expression (Fr q)))) (h : (Fr q)[X]) :
    (chunk, h) ∈ l.inputExpressionChunks.toList.zip hs ↔
      ∃ c : Fin (numLookupChunks l), chunk = chunkArray l c ∧ h = hs.getD c.val 0 := by
  constructor
  · intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨k, hkzip, hget⟩ := hmem
    have hlenzip : (l.inputExpressionChunks.toList.zip hs).length =
        l.inputExpressionChunks.toList.length := by
      simp [List.length_zip, numLookupChunks, hslen]
    have hclen : l.inputExpressionChunks.toList.length = numLookupChunks l := by
      simp [numLookupChunks]
    have hk1 : k < l.inputExpressionChunks.toList.length := by omega
    have hk2 : k < hs.length := by omega
    have hsome : (l.inputExpressionChunks.toList.zip hs)[k]? = some (chunk, h) := by
      rw [List.getElem?_eq_getElem hkzip]
      exact congrArg some hget
    rw [List.getElem?_zip_eq_some] at hsome
    have hchunk : l.inputExpressionChunks.toList[k]? = some chunk := hsome.1
    have hh : hs[k]? = some h := hsome.2
    rw [List.getElem?_eq_getElem hk1] at hchunk
    have hc : k < numLookupChunks l := by simpa [numLookupChunks] using hk1
    refine ⟨⟨k, hc⟩, ?_, ?_⟩
    · -- `chunkArray l ⟨k,hc⟩ = chunksList[k]`
      have : chunkArray l ⟨k, hc⟩ = l.inputExpressionChunks.toList[k]'hk1 := by
        simp [chunkArray, lookupChunks]
      rw [this]
      exact (Option.some.inj hchunk).symm
    · change h = hs.getD k 0
      rw [List.getD_eq_getElem?_getD, hh]
      rfl
  · rintro ⟨c, rfl, rfl⟩
    exact mem_zip_chunkArray l hs hslen c

/-- **From row identities to vanishing of the lookup polynomials on the domain** (the converse of
    `rowIdentities_of_zeroOnRows`). -/
theorem zeroOnRows_of_rowIdentities (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q))
    (P : Expression (Fr q) → (Fr q)[X])
    (hP : ∀ e i, i < C.n → (P e).eval (C.ω ^ i) = C.denote chal inst w i e)
    (θ β : Fr q) (l0 lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X])
    (hω : IsPrimitiveRoot C.ω C.n)
    (hl0 : l0 = lag C.ω C.n 0)
    (hlLast : lLast = lag C.ω C.n C.usable)
    (hlBlind : lBlind = ∑ r ∈ Finset.Ico (C.usable + 1) C.n, lag C.ω C.n r)
    (hZω : Zω = Z.comp (Polynomial.C C.ω * X))
    (hslen : hs.length = numLookupChunks l)
    (hR : RowIdentities C.usable C.n (chunkOf l)
      (lookupRows C chal inst w l).sel
      (fun i j => compress θ ((lookupRows C chal inst w l).input i j))
      (fun i => compress θ ((lookupRows C chal inst w l).table i))
      (fun i => m.eval (C.ω ^ i)) β
      (fun c i => (hs.getD c.val 0).eval (C.ω ^ i))
      (fun i => Z.eval (C.ω ^ i))) :
    ∀ poly ∈ lookupPolys P θ β l0 lLast lBlind Z Zω m hs l, ZeroOnRows C.ω C.n poly := by
  classical
  intro poly hpoly i hi
  -- Split the membership into the three blocks.
  unfold lookupPolys at hpoly
  dsimp only at hpoly
  rw [List.mem_append] at hpoly
  rcases hpoly with hbh | hacc
  · rw [List.mem_append] at hbh
    rcases hbh with hbound | hhelper
    · -- boundary
      rw [List.mem_singleton] at hbound
      rw [hbound]
      rw [eval_lookupPolys_boundary C l0 lLast Z hω hl0 hlLast hi]
      rcases eq_or_ne i 0 with rfl | hi0
      · have hZ0 : Z.eval (C.ω ^ 0) = 0 := hR.boundary_first
        rw [hZ0, mul_zero]
      · rcases eq_or_ne i C.usable with rfl | hiu
        · rw [if_neg hi0, if_pos rfl]
          have hZu : Z.eval (C.ω ^ C.usable) = 0 := hR.boundary_last
          rw [hZu, mul_zero]
        · simp [hi0, hiu]
    · -- helper
      rw [List.mem_map] at hhelper
      obtain ⟨⟨chunk, h⟩, hpair, hq⟩ := hhelper
      rw [← hq]
      obtain ⟨c, hchunk, hh⟩ := (mem_zip_chunkArray_iff l hs hslen chunk h).1 hpair
      subst hchunk; subst hh
      rw [helper_row_finset C chal inst w P hP θ β l hs hslen c hi]
      have hrow := hR.helper c i hi
      rw [hrow, sub_self]
  · -- accumulator
    rw [List.mem_singleton] at hacc
    rw [hacc]
    rw [eval_lookupPolys_accumulator C chal inst w P hP θ β l lLast lBlind Z Zω m hs
      hslen hω hlLast hlBlind hZω hi]
    by_cases hiU : i < C.usable
    · have hif : (if i < C.usable then (1 : Fr q) else 0) = 1 := by
        rw [if_pos hiU]
      rw [hif, mul_one]
      exact hR.accumulator i hiU
    · have hif : (if i < C.usable then (1 : Fr q) else 0) = 0 := by
        rw [if_neg hiU]
      rw [hif, mul_zero]

/-- **The row reading equivalence**: the lookup polynomials vanish on the domain rows iff the
    row identities hold for the rows read by Core's `Circuit.denote`. -/
theorem zeroOnRows_lookupPolys_iff (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q))
    (P : Expression (Fr q) → (Fr q)[X])
    (hP : ∀ e i, i < C.n → (P e).eval (C.ω ^ i) = C.denote chal inst w i e)
    (θ β : Fr q) (l0 lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X])
    (hω : IsPrimitiveRoot C.ω C.n) (hzero : 0 < C.usable)
    (hl0 : l0 = lag C.ω C.n 0)
    (hlLast : lLast = lag C.ω C.n C.usable)
    (hlBlind : lBlind = ∑ r ∈ Finset.Ico (C.usable + 1) C.n, lag C.ω C.n r)
    (hZω : Zω = Z.comp (Polynomial.C C.ω * X))
    (hslen : hs.length = numLookupChunks l) :
    (∀ q ∈ lookupPolys P θ β l0 lLast lBlind Z Zω m hs l, ZeroOnRows C.ω C.n q) ↔
      RowIdentities C.usable C.n (chunkOf l)
        (lookupRows C chal inst w l).sel
        (fun i j => compress θ ((lookupRows C chal inst w l).input i j))
        (fun i => compress θ ((lookupRows C chal inst w l).table i))
        (fun i => m.eval (C.ω ^ i)) β
        (fun c i => (hs.getD c.val 0).eval (C.ω ^ i))
        (fun i => Z.eval (C.ω ^ i)) := by
  constructor
  · intro hvan
    exact rowIdentities_of_zeroOnRows C chal inst w l P hP θ β l0 lLast lBlind Z Zω m hs
      hω hzero hl0 hlLast hlBlind hZω hslen hvan
  · intro hR
    exact zeroOnRows_of_rowIdentities C chal inst w l P hP θ β l0 lLast lBlind Z Zω m hs
      hω hl0 hlLast hlBlind hZω hslen hR

/-- **From a polynomial environment interpolating the circuit's tables to the row identities.**
    Here `P = denotePoly env`, so the rows are Core's `Circuit.denote` on the circuit's tables. -/
theorem rowIdentities_of_denotePoly (C : Circuit (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (l : LogupChunkedArgument (Fr q)) (env : PolyEnv (Fr q))
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables chal inst w) C.n)
    (θ β : Fr q) (l0 lLast lBlind Z Zω m : (Fr q)[X]) (hs : List (Fr q)[X])
    (hω : IsPrimitiveRoot C.ω C.n) (hzero : 0 < C.usable)
    (hl0 : l0 = lag C.ω C.n 0)
    (hlLast : lLast = lag C.ω C.n C.usable)
    (hlBlind : lBlind = ∑ r ∈ Finset.Ico (C.usable + 1) C.n, lag C.ω C.n r)
    (hZω : Zω = Z.comp (Polynomial.C C.ω * X))
    (hslen : hs.length = numLookupChunks l)
    (hvan : ∀ q ∈ lookupPolys (denotePoly env) θ β l0 lLast lBlind Z Zω m hs l,
      ZeroOnRows C.ω C.n q) :
    RowIdentities C.usable C.n (chunkOf l)
      (lookupRows C chal inst w l).sel
      (fun i j => compress θ ((lookupRows C chal inst w l).input i j))
      (fun i => compress θ ((lookupRows C chal inst w l).table i))
      (fun i => m.eval (C.ω ^ i)) β
      (fun c i => (hs.getD c.val 0).eval (C.ω ^ i))
      (fun i => Z.eval (C.ω ^ i)) := by
  have hP : ∀ e i, i < C.n → (denotePoly env e).eval (C.ω ^ i) =
      C.denote chal inst w i e := by
    intro e i hi
    have hω' : IsPrimitiveRoot env.ω C.n := by rw [hωenv]; exact hω
    have h := eval_denotePoly_pow env (C.tables chal inst w) hω'
      (Nat.two_pow_pos C.k) hI i hi e
    rw [hωenv] at h
    rw [h, tables_eval_eq_denote]
  exact rowIdentities_of_zeroOnRows C chal inst w l (denotePoly env) hP θ β l0 lLast lBlind Z
    Zω m hs hω hzero hl0 hlLast hlBlind hZω hslen hvan


end Midfall.Security.Logup
