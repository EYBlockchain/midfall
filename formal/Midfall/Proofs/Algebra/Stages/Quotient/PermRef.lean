import Midfall.Proofs.Algebra.Stages.Quotient.PermSizes
import Midfall.Proofs.Algebra.Stages.TranscriptVAlgebra

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.PermRef: the Reference's permutation identities

## Purpose
The Reference computes the identities of the permutation argument with loops that can fail
(`Permutation.expressions`, `plonk/permutation.rs:187-282`). This file proves that for a planned key
they do not fail, and that the list is the closed form `permVals`, which the proofs about the
contract's code use. No machine words. Layer: algebra (SPEC §10), parts 1 and 2: groups W4 and V4 of
docs/STAGES.md both use it.

## Main definitions
* `setVals`: the three evaluations of a product, as a triple.
* `columnVal`: the value of a column of the permutation, by name.

## Main statements
* `perm_left`, `perm_right`: the two inner loops are products.
* `columnEval_right`: both loops read the same value of a column.
* `perm_expressions`: **the Reference's identities are the closed form**, for every list of values
  with the right sizes, over every prime field.
* `columnEval_eq`: the Reference finds the value of every column of a planned key.
* `perm_ok`: **both, for a planned key.** `permVals_eq`: the identities of the typed stage are the
  closed form, a corollary.

## Proof strategy
Induction over the lists of the two inner loops. The right loop has a second variable, the power of
`δ`; it starts at `δ^(s·chunk)` for set `s`, so the power for column `j` of the whole list is `δ^j`.
The rest are equalities of lists, element by element.

## Assumptions
None.

## Not covered
That the values are the evaluations of the proof: `partiallyVia_ok`
(`Stages/QuotientV/Identities.lean`).

## References
`Midfall/Reference/Exec/Permutation.lean:310-430`; Rust: `proofs/src/plonk/permutation.rs:186-282`,
`plonk/circuit.rs:2067-2109` (the search for a column's query).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir.Qvm (PermPlan LookupPlan QTrash)
open Midfall.Gen (Plan)
open Midfall.Gen.Quotient hiding frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### The Reference's loops -/

section
variable {q : ℕ} [Fact (Nat.Prime q)]

/-- **The left product**: the loop over the columns with their permutation evaluations multiplies
    `s` by one factor `ev + b·σ + g` for each. `f` finds a column's value, `ev` is that value. Used
    by `perm_expressions`. -/
theorem perm_left {f : Column → Except Fault (Fr q)} {ev : Column → Fr q} (b g : Fr q) :
    ∀ (l : List (Column × Fr q)), (∀ x ∈ l, f x.1 = .ok (ev x.1)) → ∀ s : Fr q,
      (forIn l s fun x s => do
        let e ← f x.1
        pure (ForInStep.yield (s * (e + b * x.2 + g)))) =
      Except.ok (ε := Fault) (s * (l.map fun x => ev x.1 + b * x.2 + g).prod)
  | [], _, s => by simp; rfl
  | x :: l, h, s => by
    rw [List.forIn_cons, h x (by simp)]
    refine (perm_left b g l (fun z hz => h z (by simp [hz])) _).trans ?_
    rw [List.map_cons, List.prod_cons, mul_assoc]

/-- **The right product**: the loop over the columns multiplies `s` by one factor `ev + d·t^i + g`
    for column number `i`, and `d` by `t` each time. Used by `perm_expressions`. -/
theorem perm_right {f : Column → Except Fault (Fr q)} {ev : Column → Fr q} (g t : Fr q) :
    ∀ (l : List Column), (∀ x ∈ l, f x = .ok (ev x)) → ∀ (s d : Fr q),
      (forIn l (s, d) fun x s => do
        let e ← f x
        pure (ForInStep.yield (s.1 * (e + s.2 + g), s.2 * t))) =
      Except.ok (ε := Fault) (s * (l.zipIdx.map fun x => ev x.1 + d * t ^ x.2 + g).prod,
        d * t ^ l.length)
  | [], _, s, d => by simp; rfl
  | x :: l, h, s, d => by
    rw [List.forIn_cons, h x (by simp)]
    refine (perm_right g t l (fun z hz => h z (by simp [hz])) _ _).trans ?_
    rw [List.zipIdx_cons', List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id, List.length_cons, pow_succ',
      pow_zero, mul_one, mul_assoc]

/-! ### The closed form -/

/-- The values of a set, as `PermArg` has them. -/
def setVals (s : Permutation.SetEvaluated (Fr q)) : Fr q × Fr q × Option (Fr q) :=
  (s.permutationProductEval, s.permutationProductNextEval, s.permutationProductLastEval)

/-- **The first two identities**: for the first product and for the last one. Both lists are empty
    when there is no product. Used by `perm_expressions`. -/
theorem perm_ends {A : PermArg (Fr q)} {xs : Array (Permutation.SetEvaluated (Fr q))}
    (h : A.zs = xs.toList.map setVals) :
    ((match xs[0]? with
      | some s => [A.l0 * (1 - s.permutationProductEval)]
      | none => []) ++
      match xs.toList.reverse.head? with
      | some s => [((s.permutationProductEval * s.permutationProductEval) -
          s.permutationProductEval) * A.lLast]
      | none => []) = permBoundary A := by
  obtain ⟨l⟩ := xs
  have hr : ∀ (l : List (Permutation.SetEvaluated (Fr q))) (z : Permutation.SetEvaluated (Fr q)),
      (l.map setVals).getLastD (setVals z) = setVals (l.getLastD z) := fun l z => by
    cases l using List.reverseRecOn <;> simp
  unfold permBoundary
  cases l with
  | nil => simp [h]
  | cons z zs =>
    rw [h, List.map_cons]
    dsimp only
    rw [← List.map_cons, hr]
    simp [List.head?_reverse, List.getLast?_cons, setVals, mul_comm, List.getLastD_eq_getLast?]

/-- **The two products read the same value of a column.**

    In words: if the left product finds the value `v` of a column, so does the right product. The
    flag `right` of `columnEval` only chooses the line of Rust that a panic is named after, and here
    there is no panic. Used by `perm_expressions`. -/
theorem columnEval_right {cs : ConstraintSystem (Fr q)} {c : Column} {a f i : Array (Fr q)}
    {v : Fr q} (h : Permutation.columnEval cs c a f i = .ok v) :
    Permutation.columnEval cs c a f i (right := true) = .ok v := by
  have at_ok : ∀ {xs : Array (Fr q)} {k : ℕ} {s t : String},
      Permutation.atIndex xs k s = .ok v → Permutation.atIndex xs k t = .ok v := by
    intro xs k s t h
    unfold Permutation.atIndex at h ⊢
    cases e : xs[k]? with
    | none => rw [e] at h; cases h
    | some x => rw [e] at h; exact h
  have hd : ∀ {A B : Type} (x : A) (f : A → Except Fault B), (Except.ok x >>= f) = f x :=
    fun _ _ => rfl
  obtain ⟨m, t⟩ := c
  unfold Permutation.columnEval at h ⊢
  cases e : cs.getAnyQueryIndex ⟨m, t⟩ .cur with
  | error x => rw [e] at h; cases h
  | ok k =>
    rw [e, hd] at h
    rw [hd]
    cases t <;> exact at_ok h

/-- **The Reference's permutation identities are the closed form.**

    In words: over any prime field, let sets have at least one column (`h0`), let the value of every
    column be found (`hc`), let there be one permutation evaluation for each column (`hs`) and as
    many products as sets are needed (`hm`), and let every product but the last have its value at
    `ω^last x` (`hl`). Then `Permutation.expressions` succeeds, and its list is `permVals`: the
    first product, the last product, the links, the sets.

    What it does not say: which values these are.

    Used by `perm_ok`. -/
theorem perm_expressions {a : IdIn (Fr q)} {cs : ConstraintSystem (Fr q)} {deg : ℕ} {delta : Fr q}
    (h0 : 0 < deg - 2) (hc : ∀ c ∈ cs.permutation.columns.toList,
      ∃ v, Permutation.columnEval cs c a.advice a.fixed a.inst = .ok v)
    (hs : a.sigma.size = cs.permutation.columns.size)
    (hm : a.sets.size = (cs.permutation.columns.size + (deg - 2) - 1) / (deg - 2))
    (hl : ∀ s x, s + 1 < a.sets.size → a.sets[s]? = some x →
      x.permutationProductLastEval.isSome) :
    Permutation.expressions cs deg a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst a.l0 a.lLast a.lBlind
      a.beta a.gamma a.x delta = .ok (permVals (permArgOf a cs deg delta)).toArray := by
  let ev : Column → Fr q := fun c => okD 0 (Permutation.columnEval cs c a.advice a.fixed a.inst)
  have hev : ∀ c ∈ cs.permutation.columns.toList,
      Permutation.columnEval cs c a.advice a.fixed a.inst = .ok (ev c) := fun c h => by
    obtain ⟨v, h⟩ := hc c h
    simp only [ev, h, okD]
  have hz : (permArgOf a cs deg delta).zs = a.sets.toList.map setVals := rfl
  unfold Permutation.expressions
  simp only [show deg - 2 > 0 from h0, ite_true]
  have hn : min a.sets.size (min (Permutation.numChunksOf cs.permutation.columns.size (deg - 2))
      (Permutation.numChunksOf a.sigma.size (deg - 2))) = a.sets.size := by
    simp [Permutation.numChunksOf, divCeil, hs, hm]
  have h1 : ∀ x ∈ (a.sets.toList.drop 1).zip a.sets.toList,
      (match x.2.permutationProductLastEval with
        | none => Except.error (Fault.panic "proofs/src/plonk/permutation.rs:225")
        | some prevLast => Except.ok ((x.1.permutationProductEval - prevLast) * a.l0)) =
      Except.ok ((x.1.permutationProductEval - x.2.permutationProductLastEval.getD 0) * a.l0) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip, List.length_drop, Array.length_toList] at hi
    simp only [List.getElem_zip, List.getElem_drop, Array.getElem_toList]
    have := hl i _ (by omega) (Array.getElem?_eq_getElem (by omega))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
    simp [hv]
  rw [hn, mapM_of_ok (g := fun x => (x.1.permutationProductEval -
    x.2.permutationProductLastEval.getD 0) * a.l0) (fun x hx => ?mid),
    mapM_of_ok (g := fun s => (permArgOf a cs deg delta).setVal
    ((permArgOf a cs deg delta).zs.getD s (0, 0, none)) s) (fun s hs' => ?prod)]
  case mid => exact h1 x hx
  · have h2 : (((a.sets.toList.drop 1).zip a.sets.toList).map fun x =>
        (x.1.permutationProductEval - x.2.permutationProductLastEval.getD 0) * a.l0) =
        permLinks (permArgOf a cs deg delta) := by
      unfold permLinks
      rw [hz, ← List.map_drop, List.zip_map, List.map_map]
      exact List.map_congr_left fun x _ => mul_comm _ _
    have h3 : ((List.range a.sets.size).map fun s => (permArgOf a cs deg delta).setVal
        ((permArgOf a cs deg delta).zs.getD s (0, 0, none)) s) =
        (permArgOf a cs deg delta).zs.zipIdx.map fun z =>
          (permArgOf a cs deg delta).setVal z.1 z.2 := by
      rw [hz]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have : i < a.sets.size := by simpa using h1
      simp [List.getD_eq_getElem?_getD, this]
    rw [h2, h3, permVals, ← perm_ends hz]
    rfl
  · have hs2 : s < a.sets.size := List.mem_range.1 hs'
    have e1 : Permutation.atIndex a.sets s "proofs/src/plonk/permutation.rs:240" =
        .ok a.sets[s] := by
      simp [Permutation.atIndex, hs2]
    have hmem : ∀ c ∈ Permutation.chunkOf cs.permutation.columns s (deg - 2),
        c ∈ cs.permutation.columns.toList := fun c h =>
      List.mem_of_mem_drop (List.mem_of_mem_take h)
    have hL := perm_left (f := fun c => Permutation.columnEval cs c a.advice a.fixed a.inst)
      a.beta a.gamma ((Permutation.chunkOf cs.permutation.columns s (deg - 2)).zip
        (Permutation.chunkOf a.sigma s (deg - 2)))
      (fun x hx => hev _ (hmem _ (List.of_mem_zip hx).1)) a.sets[s].permutationProductNextEval
    have hR := perm_right
      (f := fun c => Permutation.columnEval cs c a.advice a.fixed a.inst (right := true))
      a.gamma delta (Permutation.chunkOf cs.permutation.columns s (deg - 2))
      (fun x hx => columnEval_right (hev _ (hmem _ hx))) a.sets[s].permutationProductEval
      (a.beta * a.x * powVartime delta (s * (deg - 2)))
    beta_reduce at hL hR
    have hd : ∀ {A B : Type} (x : A) (f : A → Except Fault B), (Except.ok x >>= f) = f x :=
      fun _ _ => rfl
    rw [e1, hd, hL, hd, hR, hd]
    refine congrArg Except.ok ?_
    have hs' : a.sigma.toList.length = cs.permutation.columns.toList.length := by simpa using hs
    have hv : (permArgOf a cs deg delta).vals = cs.permutation.columns.toList.map ev := rfl
    have cL : ((Permutation.chunkOf cs.permutation.columns s (deg - 2)).zip
        (Permutation.chunkOf a.sigma s (deg - 2))).map (fun x => ev x.1 + a.beta * x.2 + a.gamma) =
        ((permArgOf a cs deg delta).cols s).map fun c => c.1.1 + a.beta * c.1.2 + a.gamma := by
      unfold Permutation.chunkOf PermArg.cols
      rw [hv]
      change _ = List.map _ (((_ : List (Fr q)).zip a.sigma.toList).zipIdx.drop
        (s * (deg - 2)) |>.take (deg - 2))
      refine List.ext_getElem (by simp [hs']) fun i h1 h2 => ?_
      simp
    have cR : (Permutation.chunkOf cs.permutation.columns s (deg - 2)).zipIdx.map (fun x =>
        ev x.1 + a.beta * a.x * powVartime delta (s * (deg - 2)) * delta ^ x.2 + a.gamma) =
        ((permArgOf a cs deg delta).cols s).map fun c =>
          c.1.1 + a.beta * a.x * delta ^ c.2 + a.gamma := by
      unfold Permutation.chunkOf PermArg.cols
      rw [hv]
      change _ = List.map _ (((_ : List (Fr q)).zip a.sigma.toList).zipIdx.drop
        (s * (deg - 2)) |>.take (deg - 2))
      refine List.ext_getElem (by simp [hs']) fun i h1 h2 => ?_
      simp [powVartime_eq, pow_add, mul_assoc]
    have hg : (a.sets.toList.map setVals).getD s (0, 0, none) = setVals a.sets[s] := by
      simp [List.getD_eq_getElem?_getD, hs2]
    rw [cL, cR, mul_comm, PermArg.setVal, hz, hg]
    rfl

end

/-! ### The columns -/

/-- **A query that was found**: the search for column `c` at the current row returns the number of a
    query with the column's number and the rotation 0. The kind of the column is not needed: each
    kind has its own list. Used by `columnEval_eq`. -/
theorem find_query {qs : Array (Column × Rotation)} {c : Column} {f : Fault} {i : ℕ}
    (h : (match qs.toList.findIdx? (fun q => q == (c, Rotation.cur)) with
      | some i => Except.ok i
      | none => .error f) = .ok i) :
    ∃ q, qs[i]? = some q ∧ q.1.index = c.index ∧ q.2.int = 0 := by
  split at h
  next j hj =>
    cases h
    obtain ⟨hl, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    have hl' : i < qs.size := by simpa using hl
    refine ⟨qs[i], Array.getElem?_eq_getElem hl', ?_⟩
    rw [Array.getElem_toList] at h1
    have h2 : (instBEqColumn.beq qs[i].1 c && decide (qs[i].2.int = Rotation.cur.int)) = true := h1
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨?_, h2.2⟩
    have h3 := h2.1
    generalize qs[i].1 = a at h3
    simp only [instBEqColumn.beq, Bool.and_eq_true, beq_iff_eq] at h3
    exact h3.1
  · cases h

section
variable {G : Type}

/-- **The value of a column of the permutation argument**: its evaluation at `x`, by name; 1 for a
    simple selector; for the public column the evaluation of the Lagrange block. -/
def columnVal (P : Midfall.Gen.ProtocolPlan) (cs : ConstraintSystem (Fr r)) (rd : Reads (Fr r) G)
    (lg : Lagr (Fr r)) (c : Column) : Fr r :=
  match c.columnType with
  | .advice _ => rd.evalNamed P (.advice 0 c.index) 0
  | .fixed => if cs.hasSimpleSelectorCol c.index then 1 else rd.evalNamed P (.fixed c.index) 0
  | .instance => if c.index < 1 then rd.evalNamed P (.instance_ 0 c.index) 0 else lg.instEval

/-- **The Reference finds the value of every column of the permutation.**

    In words: when every column of the argument has its query at the current row (`hq`), the
    Reference's `columnEval` succeeds on each of them, and the value is the evaluation with the
    column's name.

    Used by `perm_ok`; by `permTables_sem` for the word of a column. -/
theorem columnEval_eq {P : Midfall.Gen.ProtocolPlan} {vk : VerifyingKey (Fr r) G}
    {rd : Reads (Fr r) G} {lg : Lagr (Fr r)} (hq : Midfall.Gen.permQueried vk.cs = true)
    {c : Column} (hc : c ∈ vk.cs.permutation.columns.toList) :
    Permutation.columnEval vk.cs c (idInOf P vk rd lg).advice (idInOf P vk rd lg).fixed
      (idInOf P vk rd lg).inst = .ok (columnVal P vk.cs rd lg c) := by
  have h := Array.all_eq_true_iff_forall_mem.1 hq c (Array.mem_toList_iff.1 hc)
  obtain ⟨⟨m, t⟩, rfl⟩ : ∃ d, d = c := ⟨c, rfl⟩
  have hd : ∀ {A B : Type} (x : A) (f : A → Except Fault B), (Except.ok x >>= f) = f x :=
      fun _ _ => rfl
  unfold Permutation.columnEval columnVal
  cases e : vk.cs.getAnyQueryIndex ⟨m, t⟩ .cur with
  | error f => rw [e] at h; cases h
  | ok i =>
    rw [hd]
    cases t with
    | advice a =>
      obtain ⟨q, h1, h2, h3⟩ := find_query e
      simp [Permutation.atIndex, idInOf, h1, h2, h3]
    | fixed =>
      obtain ⟨q, h1, h2, h3⟩ := find_query e
      simp [Permutation.atIndex, idInOf, h1, h2, h3]
    | «instance» =>
      obtain ⟨q, h1, h2, h3⟩ := find_query e
      simp [Permutation.atIndex, idInOf, h1, h2, h3]

end

section
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {pp : PermPlan}
  {ls : List LookupPlan} {ts : List QTrash}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- **The Reference's permutation identities succeed**, with the closed form.

    In words: for a planned key, on the values that the contract's identities read,
    `Permutation.expressions` does not fail, and its list is `permVals`.

    `QCommon.queried` is used: for a key with a column that has no query, the Reference stops with
    a panic on every proof.

    Used by `permVals_eq`, and by the comparison with the Reference (`partiallyVia_ok`,
    `Stages/QuotientV/Identities.lean`). -/
theorem perm_ok (S : QCommon p vk pp ls ts) :
    Permutation.expressions vk.cs vk.csDegree (vals).sets ⟨(vals).sigma⟩ (vals).advice
        (vals).fixed (vals).inst (vals).l0 (vals).lLast (vals).lBlind (vals).beta (vals).gamma
        (vals).x frDelta =
      .ok (permVals permA).toArray := by
  obtain ⟨-, -, h2, h3, h4, -⟩ := S.perm_eq
  refine perm_expressions (Nat.pos_of_ne_zero h2) (fun c hc => ⟨_, columnEval_eq S.queried hc⟩)
    (by simp [idInOf, h3]) (by simp [idInOf, h4]) fun s x h1 h2 => ?_
  have h5 : s + 1 < p.protocol.permSets := by simpa [idInOf] using h1
  have h6 : s < p.protocol.permSets := by omega
  simp only [idInOf, List.getElem?_toArray, List.getElem?_map, List.getElem?_range h6,
    Option.map_some, Option.some.injEq] at h2
  simp [← h2, permEvalsOf, h5]

/-- **The permutation's identities of the typed stage are the closed form.** A corollary of
    `perm_ok`. Used by `permBody_folds` and `counts_eq`. -/
theorem permVals_eq (S : QCommon p vk pp ls ts) :
    permIds vals vk.cs vk.csDegree frDelta = permVals permA := by
  rw [permIds, perm_ok S]
  rfl

end

end Midfall.Proofs.Algebra.Stages
