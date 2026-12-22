import Midfall.Proofs.Algebra.Field.Interpolation
import Midfall.Proofs.Algebra.Stages.TranscriptVNames

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVEvals: the evaluations, argument by argument

## Purpose
Each argument of the Reference reads its evaluations into a record. This file proves, for each,
which names of the plan (`ProtocolPlan.evals`) it reads, and that the record is the one by name.
Layer: algebra (SPEC §10), part 2, group V1 of docs/STAGES.md.

## Main definitions
* `permNames`, `lookupEvalNames`: the names of one permutation product, of one lookup.
* `lookupSetOf`, `permSetOf`: the records by name.
* `openedQueries`: the queries of the fixed columns that hold no simple selector.
* `EvalsN`: `ReadsN` for scalars.

## Main statements
* `permEvals_eq`, `lookupEvals_eq`: the plan's lists, cut by argument.
* `evalsN_trash`, `evalsN_lookup`, `evalsN_perm`, `evalsN_fixed`: the four arguments.

## Proof strategy
The rules of TranscriptVNames.lean. For the fixed columns the Reference first reads one value for
each column without a simple selector and then inserts a 1 at each query of one with a selector:
`fill_ones` says that this is the list by queries.

## Assumptions
`q ≤ 2^256`, for the reads. `evalsN_fixed`: as many fixed columns without a simple selector as
queries of them (`CountsAgree`), else the Reference panics.

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
Rust `proofs/src/plonk/verifier.rs:283-439`, `plonk/permutation/verifier.rs`,
`plonk/logup/verifier.rs`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-! ### The names of the evaluations, argument by argument -/

/-- Over `0, 1, …`, the position is the element. -/
theorem mapIdx_range {A : Type} (n : ℕ) (k : ℕ → ℕ → A) :
    (List.range n).mapIdx k = (List.range n).map fun i => k i i :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- A map that does not use the position. -/
theorem mapIdx_const {A B : Type} (l : List A) (g : A → B) : (l.mapIdx fun _ x => g x) = l.map g :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- One name for each position. -/
theorem flatten_mapIdx {A B : Type} (l : List A) (g : ℕ → B) :
    (l.mapIdx fun i _ => [g i]).flatten = (List.range l.length).map g := by
  rw [List.map_eq_flatMap]
  exact congrArg List.flatten (List.ext_getElem (by simp) fun i _ _ => by simp)

/-- The names of the evaluations of permutation product `i` of `n`. -/
def permNames (P : ProtocolPlan) (n i : ℕ) : List (CommitSlot × Int) :=
  [(.permProduct 0 i, 0), (.permProduct 0 i, 1)] ++
    if i + 1 < n then [(.permProduct 0 i, -(P.rotationLast : Int))] else []

/-- The plan's evaluations of the permutation products, product by product. -/
theorem permEvals_eq (P : ProtocolPlan) : ∀ (n i : ℕ), P.permEvals i n =
    ((List.range n).map fun j => permNames P (i + n) (i + j)).flatten
  | 0, i => rfl
  | n + 1, i => by
    rw [ProtocolPlan.permEvals, permEvals_eq P n (i + 1), List.range_succ_eq_map, List.map_cons,
      List.flatten_cons, List.map_map]
    congr 1
    · unfold permNames
      rcases n with _ | n <;> simp
    · refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show i + 1 + n = i + (n + 1) by omega, show i + 1 + j = i + (j + 1) by omega]

/-- The names of the evaluations of lookup `l`, which has `n` helpers. -/
def lookupEvalNames (l n : ℕ) : List (CommitSlot × Int) :=
  [(.lookupM 0 l, 0)] ++ ((List.range n).map (fun j => (.lookupHelper 0 l j, 0)) ++
    ([(.lookupAcc 0 l, 0)] ++ [(.lookupAcc 0 l, 1)]))

/-- The plan's evaluations of the lookups, lookup by lookup. -/
theorem lookupEvals_eq : ∀ (ns : List ℕ) (l : ℕ), ProtocolPlan.lookupEvals l ns =
    (ns.mapIdx fun i n => lookupEvalNames (l + i) n).flatten
  | [], l => rfl
  | n :: ns, l => by
    rw [ProtocolPlan.lookupEvals, lookupEvals_eq ns (l + 1), List.mapIdx_cons, List.flatten_cons]
    simp [lookupEvalNames, Nat.add_assoc, Nat.add_comm 1]

/-! ### The reads -/

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash} {K : (CommitSlot × Int → Fr q) → Prop}

/-- The scalar reader, by names. -/
abbrev EvalsN (E : VerifierEnv q G₁ G₂ Gₜ) (H : Halo2.Hash) {A : Type}
    (K : (CommitSlot × Int → Fr q) → Prop) (ns : List (CommitSlot × Int)) (m : TranscriptM A)
    (Φ : (CommitSlot × Int → Fr q) → A) : Prop := ReadsN E H scalarT K ns m Φ

/-- One evaluation. -/
theorem evalsN_one (hq : q ≤ 2 ^ 256) (n : CommitSlot × Int) :
    EvalsN E H K [n] (tmRead (hashableFr (p := q))) fun f => f n := .one (.scalar hq) n

/-- Several evaluations in a row. -/
theorem evalsN_many (hq : q ≤ 2 ^ 256) (ns : List (CommitSlot × Int)) {n : ℕ} (h : n = ns.length) :
    EvalsN E H K ns (tmReadN (hashableFr (p := q)) n) fun f => (ns.map f).toArray :=
  .many (.scalar hq) ns h

/-- **A trash argument.** -/
theorem evalsN_trash (hq : q ≤ 2 ^ 256) (c : Trash.Committed G₁) (i : ℕ) :
    EvalsN E H K [(.trash 0 i, 0)] (Trash.Committed.evaluate (p := q) c)
      fun f => ⟨c, ⟨f (.trash 0 i, 0)⟩⟩ :=
  (evalsN_one hq _).bindEnd fun _ => .pure fun f hf => by rw [hf.2]

/-- The evaluations of lookup `l` with `n` helpers, by name. -/
def lookupSetOf (l n : ℕ) (f : CommitSlot × Int → Fr q) : Logup.Evals (Fr q) :=
  { multiplicitiesEval := f (.lookupM 0 l, 0)
    helperEvals := ((List.range n).map fun j => f (.lookupHelper 0 l j, 0)).toArray
    accumulatorEval := f (.lookupAcc 0 l, 0)
    accumulatorNextEval := f (.lookupAcc 0 l, 1) }

/-- **A lookup.** -/
theorem evalsN_lookup (hq : q ≤ 2 ^ 256) (c : Logup.Committed G₁) (l : ℕ) :
    EvalsN E H K (lookupEvalNames l c.helperPolys.size) (Logup.Committed.evaluate (p := q) c)
      fun f => ⟨c, lookupSetOf l c.helperPolys.size f⟩ := by
  refine (evalsN_one hq _).bind fun a => (evalsN_many hq _ (by simp)).bind fun b =>
    (evalsN_one hq _).bind fun c => (evalsN_one hq _).bindEnd fun d => .pure fun f hf => ?_
  obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
  simp [lookupSetOf, Function.comp_def]

/-- The evaluations of permutation product `i` of `n`, by name. -/
def permSetOf (P : ProtocolPlan) (n i : ℕ) (f : CommitSlot × Int → Fr q) :
    Permutation.SetEvaluated (Fr q) :=
  { permutationProductEval := f (.permProduct 0 i, 0)
    permutationProductNextEval := f (.permProduct 0 i, 1)
    permutationProductLastEval := if i + 1 < n then
      some (f (.permProduct 0 i, -(P.rotationLast : Int))) else none }

/-- One round of the loop over the permutation products. -/
def permRead (n i : ℕ) : TranscriptM (Permutation.SetEvaluated (Fr q)) :=
  tmRead hashableFr >>= fun a => tmRead hashableFr >>= fun b =>
    if i < n - 1 then tmRead hashableFr >>= fun e => pure ⟨a, b, some e⟩ else pure ⟨a, b, none⟩

/-- **One round reads two evaluations, and a third unless the product is the last.** -/
theorem evalsN_permRead (hq : q ≤ 2 ^ 256) (P : ProtocolPlan) (n i : ℕ) :
    EvalsN E H K (permNames P n i) (permRead (q := q) n i) (permSetOf P n i) := by
  refine ReadsN.imp (ns := [(.permProduct 0 i, 0)] ++ ([(.permProduct 0 i, 1)] ++
    if i + 1 < n then [(.permProduct 0 i, -(P.rotationLast : Int))] else []))
    ((evalsN_one hq _).bind fun a => (evalsN_one hq _).bind fun b => ?_) (by simp [permNames])
      fun _ _ => rfl
  by_cases h : i + 1 < n
  · rw [ite_eq_left (by omega : i < n - 1), ite_eq_left h]
    refine (evalsN_one hq _).bindEnd fun e => .pure fun f hf => ?_
    obtain ⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩ := hf
    simp [permSetOf, h]
  · rw [ite_eq_right (by omega : ¬ i < n - 1), ite_eq_right h]
    refine .pure fun f hf => ?_
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hf
    simp [permSetOf, h]

/-- **The permutation products.** -/
theorem evalsN_perm (hq : q ≤ 2 ^ 256) (P : ProtocolPlan) (c : Permutation.Committed G₁) :
    EvalsN E H K (P.permEvals 0 c.permutationProductCommitments.size)
      (Permutation.Committed.evaluate (p := q) c)
      fun f => ⟨c, ((List.range c.permutationProductCommitments.size).map fun i =>
        permSetOf P c.permutationProductCommitments.size i f).toArray⟩ := by
  unfold Permutation.Committed.evaluate
  generalize c.permutationProductCommitments.size = n
  refine ReadsN.bindEnd (Φ₁ := fun f => ((List.range n).map fun i => permSetOf P n i f).toArray) ?_
    fun a => .pure fun f hf => by rw [hf.2]
  refine (ReadsN.push (List.range n) (F := permRead n) (k := fun i _ => permNames P n i)
    (φ := fun i _ => permSetOf P n i) (fun i x hx => ?_) ?_).imp ?_ fun f _ => ?_
  · obtain rfl : i = x := by simpa using (List.getElem?_eq_some_iff.mp hx).2
    exact evalsN_permRead hq P n i
  · rw [← forIn_push]
    refine congrArg (forIn (List.range n) #[]) (funext fun i => funext fun s => ?_)
    by_cases h : i < n - 1 <;> simp [permRead, h]
  · rw [mapIdx_range, permEvals_eq]
    simp
  · rw [mapIdx_range]

/-! ### The fixed columns -/

/-- The queries of the columns without a simple selector. -/
def openedQueries (simple : ℕ → Bool) (qs : List (Column × Rotation)) : List (ℕ × Int) :=
  (qs.map fun e => (e.1.index, e.2.int)).filter fun e => !simple e.1

/-- **The fill**: go through the queries of the fixed columns, and insert a 1 at the position of
    each query of a simple selector. If the list starts with the values `vs` of the other queries,
    it ends with one value for each query. `pre` is what the queries before gave. -/
theorem fill_ones {F : Type} [One F] (simple : ℕ → Bool) (site : String) :
    ∀ (qs : List (Column × Rotation)) (pre vs : List F),
      vs.length = (openedQueries simple qs).length → ∃ out,
      (List.zip (List.range' pre.length qs.length) qs).foldlM (m := TranscriptM)
        (fun acc step => if simple step.2.1.index = true then
          StateT.lift (Verifier.listInsertAt acc step.1 1 site) else pure acc) (pre ++ vs) =
        pure (pre ++ out) ∧
      ∀ f, (openedQueries simple qs).map f = vs →
        out = qs.map fun e => if simple e.1.index = true then 1 else f (e.1.index, e.2.int)
  | [], pre, vs, h => ⟨vs, rfl, fun f hf => hf.symm⟩
  | e :: qs, pre, vs, h => by
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldlM_cons]
    by_cases hs : simple e.1.index = true
    · have ho : openedQueries simple (e :: qs) = openedQueries simple qs := by
        simp [openedQueries, hs]
      rw [ho] at h ⊢
      obtain ⟨out, h1, h2⟩ := fill_ones simple site qs (pre ++ [1]) vs h
      rw [List.length_append, List.length_singleton] at h1
      refine ⟨1 :: out, ?_, fun f hf => by rw [List.map_cons, ← h2 f hf]; simp [hs]⟩
      have hi : Verifier.listInsertAt (pre ++ vs) pre.length 1 site = .ok ((pre ++ [1]) ++ vs) := by
        simp [Verifier.listInsertAt]
      rw [ite_eq_left hs, hi, List.append_cons pre 1 out]
      exact h1
    · have ho : openedQueries simple (e :: qs) =
          (e.1.index, e.2.int) :: openedQueries simple qs := by simp [openedQueries, hs]
      rw [ho] at h ⊢
      match vs, h with
      | v :: vs, h =>
        obtain ⟨out, h1, h2⟩ := fill_ones simple site qs (pre ++ [v]) vs (Nat.succ.inj h)
        rw [List.length_append, List.length_singleton] at h1
        refine ⟨v :: out, ?_, fun f hf => ?_⟩
        · rw [ite_eq_right hs, pure_bind]
          simpa using h1
        · rw [List.map_cons, List.cons.injEq] at hf
          rw [List.map_cons, ← h2 f hf.2, ite_eq_right hs, hf.1]

/-- **The fixed evaluations.** The names are those of the queries of columns without a simple
    selector; the entry of a query of a simple selector is 1. -/
theorem evalsN_fixed (hq : q ≤ 2 ^ 256) (cs : ConstraintSystem (Fr q))
    (hs : cs.numSimpleSelectors ≤ cs.numFixedColumns)
    (hn : cs.numFixedColumns - cs.numSimpleSelectors =
      (openedQueries cs.hasSimpleSelectorCol cs.fixedQueries.toList).length) :
    EvalsN E H K ((openedQueries cs.hasSimpleSelectorCol cs.fixedQueries.toList).map
        fun e => (.fixed e.1, e.2))
      (Verifier.readFixedEvals cs) fun f => (cs.fixedQueries.toList.map fun e =>
        if cs.hasSimpleSelectorCol e.1.index then 1
        else f (.fixed e.1.index, e.2.int)).toArray := by
  unfold Verifier.readFixedEvals EvalsN ReadsN
  rw [ite_eq_right (by omega), hn, List.length_map, ← bind_pure (timesT _ _)]
  refine Follows.bind ((Follows.scalar hq).timesLen _) fun a vs ha => ?_
  obtain ⟨rfl, hl⟩ := ha
  obtain ⟨out, h1, h2⟩ := fill_ones cs.hasSimpleSelectorCol "proofs/src/plonk/verifier.rs:410"
    cs.fixedQueries.toList [] vs hl
  rw [List.nil_append, List.nil_append, List.length_nil, ← List.range_eq_range',
    Array.length_toList] at h1
  dsimp only
  rw [h1, pure_bind]
  exact Follows.pure ⟨by rw [hl, List.length_map], fun f _ hf => by
    rw [h2 (fun e => f (.fixed e.1, e.2)) (by rw [← hf, List.map_map]; rfl)]⟩

end

end Midfall.Proofs.Algebra.Stages
