import Midfall.Gen.Plan.Opening
import Midfall.Proofs.Algebra.Stages.TranscriptVEvals
import Midfall.Proofs.Algebra.Stages.TranscriptVPoints
import Midfall.Proofs.Grouping.Model

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVQueries: no evaluation is there twice

## Purpose
The planner refuses a key that opens a polynomial twice at one rotation (`PlanError.duplicateQuery`)
because the Reference's grouping of the queries fails on it. This file proves what that gives: the
evaluations of the plan have different names. Layer: algebra (SPEC §10), part 2, group V1 of
docs/STAGES.md.

## Main definitions
None.

## Main statements
* `evals_perm`: **the evaluations, with the linearized polynomial, are the opening queries** in
  another order.
* `evals_nodup`: the evaluations have different names.

## Proof strategy
`evals_perm`: argument by argument; only the permutation products are in another order. That no
query is there twice is `Grouping.queries_nodup` (`Midfall/Proofs/Grouping/Model.lean`).

## Assumptions
`evals_perm`: at most `2^31 - 1` blinding factors, so that the cast of the last row to 32 bits
changes nothing.

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
Rust `proofs/src/poly/kzg/utils.rs:37-133`, `proofs/src/plonk/verifier.rs:576-647`;
`Midfall/Gen/Plan/Opening.lean` (`pointSets`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan)

section Queries
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

/-- The rotation of the last usable row: the cast to 32 bits and back changes nothing, because the
    number of blinding factors is at most `2^31 - 1`. -/
theorem lastRow_int {b : ℕ} (hb : b ≤ 2147483647) :
    Permutation.negI32 (Permutation.asI32 (b + 1)) = -((b + 1 : ℕ) : ℤ) := by
  unfold Permutation.negI32 Permutation.asI32 Permutation.wrapI32
  dsimp only [Int.ofNat_eq_natCast]
  split <;> split <;> omega

/-- The evaluations of the permutation products, in the order of the queries: for each product the
    row and the next one, then for all but the last the last usable row. -/
theorem permEvals_perm (P : ProtocolPlan) : ∀ (n i : ℕ), (P.permEvals i n).Perm
    ((List.range' i n).flatMap (fun i => [(.permProduct 0 i, 0), (.permProduct 0 i, 1)]) ++
      (List.range' i (n - 1)).map fun i => (.permProduct 0 i, -(P.rotationLast : ℤ)))
  | 0, i => .refl _
  | 1, i => .refl _
  | n + 2, i => by
    have h := permEvals_perm P (n + 1) (i + 1)
    rw [ProtocolPlan.permEvals, ite_eq_right (by omega), List.append_assoc]
    rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at *
    rw [List.range'_succ (s := i) (n := n + 1), List.range'_succ (s := i) (n := n),
      List.flatMap_cons, List.map_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ h).trans ?_
    simpa using List.perm_middle.symm

/-- The queries of the permutation products as names. -/
theorem permShape_perm (P : ProtocolPlan) {b : ℕ} (hb : b ≤ 2147483647)
    (hP : P.rotationLast = b + 1) (n : ℕ) :
    ((P.permEvals 0 n).map fun e => (some e.1, e.2)).Perm
      ((Schedule.permShape n b).map fun q => (q.1, q.2.int)) := by
  refine ((permEvals_perm P n 0).map _).trans ?_
  unfold Schedule.permShape
  rw [List.map_append, List.map_append, ← List.range_eq_range', ← List.range_eq_range']
  refine List.Perm.append (.of_eq ?_) ?_
  · rw [List.map_flatMap, List.map_flatMap]; rfl
  · rw [List.map_map, List.map_map]
    have h1 : (List.range n).reverse.drop 1 = (List.range (n - 1)).reverse := by
      cases n with
      | zero => rfl
      | succ n => rw [List.range_succ]; simp
    rw [h1]
    refine ((List.reverse_perm _).symm.map _).trans (.of_eq (List.map_congr_left fun i _ => ?_))
    simp only [Function.comp, Rotation.int, lastRow_int hb, hP]

/-- The queries of the lookups as names. -/
theorem lookupShape_eq (ns : List ℕ) {n : ℕ} (h : n = ns.length) :
    (ProtocolPlan.lookupEvals 0 ns).map (fun e => (some e.1, e.2)) =
      (((List.range n).zip ns).flatMap fun e => Schedule.lookupShape e.1 e.2).map
        fun q => (q.1, q.2.int) := by
  subst h
  rw [lookupEvals_eq, List.map_flatten, List.map_flatMap, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i _ _ => ?_)
  simp [lookupEvalNames, Schedule.lookupShape, Rotation.int]

/-- **Every evaluation is a query, and one query more**: the evaluations of the plan, with the
    linearized polynomial, are the opening queries in another order. -/
theorem evals_perm (vk : VerifyingKey (Fr q) G) (F : Features)
    (hs : vk.permutation.commitments.size = vk.cs.permutation.columns.size)
    (hb : Schedule.blinding vk ≤ 2147483647) :
    ((ProtocolPlan.ofKey vk F).evals.map (fun e : CommitSlot × ℤ => (some e.1, e.2)) ++
        [(none, 0)]).Perm
      ((Schedule.queryShape vk F).map fun q : Schedule.QueryShape => (q.1, q.2.int)) := by
  have hz := permShape_perm (ProtocolPlan.ofKey vk F) hb rfl (ProtocolPlan.ofKey vk F).permSets
  have hl := lookupShape_eq (Schedule.helperCounts vk) (n := vk.cs.lookups.size)
    (by simp [Schedule.helperCounts])
  have h1 : ((ProtocolPlan.ofKey vk F).instanceQueries.map fun q =>
      ((CommitSlot.instance_ 0 q.1, q.2) : CommitSlot × ℤ)).map (fun e => (some e.1, e.2)) =
      ((vk.cs.instanceQueries.toList.filter fun q =>
        decide (q.1.index < Schedule.committedColumns F)).map fun q =>
          ((some (.instance_ 0 q.1.index), q.2) : Schedule.QueryShape)).map
            fun q => (q.1, q.2.int) := by
    simp [ProtocolPlan.ofKey, Midfall.Gen.queryKeys, List.filter_map, Function.comp_def]
  have h2 : ((ProtocolPlan.ofKey vk F).adviceQueries.map fun q =>
      ((CommitSlot.advice 0 q.1, q.2) : CommitSlot × ℤ)).map (fun e => (some e.1, e.2)) =
      (vk.cs.adviceQueries.toList.map fun q =>
        ((some (.advice 0 q.1.index), q.2) : Schedule.QueryShape)).map fun q => (q.1, q.2.int) := by
    simp [ProtocolPlan.ofKey, Midfall.Gen.queryKeys, Function.comp_def]
  have h3 : ((ProtocolPlan.ofKey vk F).fixedQueries.map fun q =>
      ((CommitSlot.fixed q.1, q.2) : CommitSlot × ℤ)).map (fun e => (some e.1, e.2)) =
      ((vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map
        fun q => ((some (.fixed q.1.index), q.2) : Schedule.QueryShape)).map
          fun q => (q.1, q.2.int) := by
    simp [ProtocolPlan.ofKey, Midfall.Gen.queryKeys, List.filter_map, Function.comp_def]
  have h4 : ((List.range (ProtocolPlan.ofKey vk F).permColumns).map fun i =>
      ((CommitSlot.sigma i, 0) : CommitSlot × ℤ)).map (fun e => (some e.1, e.2)) =
      ((List.range vk.permutation.commitments.size).map fun i =>
        ((some (.sigma i), .cur) : Schedule.QueryShape)).map fun q => (q.1, q.2.int) := by
    rw [hs]; simp [ProtocolPlan.ofKey, Rotation.int]
  have h5 : ((List.range (ProtocolPlan.ofKey vk F).trash).map fun i =>
      ((CommitSlot.trash 0 i, 0) : CommitSlot × ℤ)).map (fun e => (some e.1, e.2)) =
      ((List.range vk.cs.trashcans.size).map fun i =>
        ((some (.trash 0 i), .cur) : Schedule.QueryShape)).map fun q => (q.1, q.2.int) := by
    simp [ProtocolPlan.ofKey, Rotation.int]
  unfold ProtocolPlan.evals Schedule.queryShape
  simp only [List.map_append]
  rw [h1, h2, h3, h4, h5,
    show (ProtocolPlan.ofKey vk F).helpers = Schedule.helperCounts vk from rfl, hl]
  refine Multiset.coe_eq_coe.mp ?_
  simp only [← Multiset.coe_add]
  rw [Multiset.coe_eq_coe.mpr hz,
    show (ProtocolPlan.ofKey vk F).permSets = Schedule.permSets vk from rfl]
  simp only [List.map_cons, List.map_nil, Rotation.int]
  abel

/-- **The evaluations of the plan have different names**, if the planner found the point sets. -/
theorem evals_nodup {vk : VerifyingKey (Fr q) G} {F : Features} {rots : List ℤ}
    {S : List Midfall.Gen.PointSet}
    (h : Midfall.Gen.pointSets vk rots (Schedule.queryShape vk F) = .ok S)
    (hs : vk.permutation.commitments.size = vk.cs.permutation.columns.size)
    (hb : Schedule.blinding vk ≤ 2147483647) : (ProtocolPlan.ofKey vk F).evals.Nodup :=
  .of_map _ (List.nodup_append.mp
    ((evals_perm vk F hs hb).nodup_iff.mpr (Grouping.queries_nodup h))).1

end Queries

end Midfall.Proofs.Algebra.Stages
