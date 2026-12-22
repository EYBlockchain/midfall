import Midfall.Proofs.Algebra.Stages.Opening.EvalSets
import Midfall.Proofs.Algebra.Stages.OpeningGroups

/-!
# Midfall.Proofs.Algebra.Stages.Opening.MsmPairs: the pairs of the last multiplication, as points

## Purpose
Sub-block 5 of the opening section computes the final commitment with one multi-scalar
multiplication. This file is about its typed input, without code: the list of pairs has as many
elements as the schedule counts, and its sum is the final commitment. Layer: algebra (SPEC §10),
part 1, group W6 of docs/STAGES.md.

## Main definitions
* `entT`: the commitments of the plan with their set and position. `entPairs`: the pairs of one.

## Main statements
* `entries_eq`, `entT_mem`: `entT` is the schedule's list, and its elements are in the plan.
* `msmPairsT_eq`: the pairs, by entries.
* `comPairsT_sum`: the pairs of one commitment add up to it. `comPairsT_length`, `entPairs_length`:
  their number.
* `msmPairsT_sum`: **the pairs add up to `finalComT`, and there are `msmTerms` of them.**

## Proof strategy
The scalar action distributes over products (`gsmul_list_prod`) and a product of scalars acts one
after the other (`gsmul_mul_scalar`); the linearized commitment is a product of its terms by
definition. A committed instance column is the point at infinity and has no pair.

## Assumptions
None.

## Not covered
That the code writes these pairs: MsmWrite.lean.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1604-1662`;
`Midfall/Proofs/Algebra/Stages/OpeningGroups.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet comRef)

/-! ### The commitments in the order of the frame -/

/-- **The commitments of the plan with their set and their position in it**, `(s, i, c)`: the typed
    form of `OpeningSchedule.entries`. -/
def entT (p : Plan) : List (ℕ × ℕ × Option CommitSlot) :=
  p.sets.zipIdx.flatMap fun (S, s) => S.coms.zipIdx.map fun (c, i) => (s, i, c)

/-- The schedule's list is this list with the addresses. -/
theorem entries_eq (p : Plan) : p.opening.entries =
    (entT p).map fun e => (e.1, e.2.1, comRef p.addresses p.protocol e.2.2) := by
  unfold OpeningSchedule.entries entT
  rw [sched_sets, List.zipIdx_map, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  obtain ⟨S, s⟩ := a
  simp [schedSet, List.zipIdx_map]

/-- **An entry is a commitment of the plan**: set number `s` exists, and its commitment number `i`
    is `c`. -/
theorem entT_mem {p : Plan} {e : ℕ × ℕ × Option CommitSlot} (h : e ∈ entT p) :
    ∃ S, p.sets[e.1]? = some S ∧ S.coms[e.2.1]? = some e.2.2 := by
  obtain ⟨⟨S, s⟩, hS, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨S, by simpa using List.mem_zipIdx_iff_getElem?.mp hS,
    by simpa using List.mem_zipIdx_iff_getElem?.mp hc⟩

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G)

/-- The pairs of an entry. -/
def entPairs (e : ℕ × ℕ × Option CommitSlot) : List (G × Fr r) :=
  comPairsT p vk a (powT (cutT p) a.1.x1 e.2.1 * powT (cutT p) a.1.x4 e.1) e.2.2

/-- The pairs of the multiplication are those of the entries, then `f_com`. -/
theorem msmPairsT_eq : msmPairsT p vk a = (entT p).flatMap (entPairs p vk a) ++
    [(a.1.ptNamed p.protocol .fCom, powT (cutT p) a.1.x4 p.sets.length)] := by
  unfold msmPairsT entT
  rw [List.flatMap_assoc]
  refine congrArg (· ++ _) (List.flatMap_congr fun a _ => ?_)
  rw [List.flatMap_map]
  rfl

/-- **There are as many pairs as the schedule counts.** -/
theorem comPairsT_length (sc : Fr r) (c : Option CommitSlot) :
    (comPairsT p vk a sc c).length = p.opening.comTerms (comRef p.addresses p.protocol c) := by
  have hl : p.opening.linTerms = p.protocol.limbs + p.protocol.selectors.length := by
    simp [OpeningSchedule.linTerms, Midfall.Gen.Plan.opening]
  rcases c with _ | s
  · simp [comPairsT, comRef, OpeningSchedule.comTerms, hl]
  · cases s <;> rfl

/-- The same for the pairs of all entries. -/
theorem entPairs_length : ((entT p).flatMap (entPairs p vk a)).length + 1 = p.opening.msmTerms := by
  unfold OpeningSchedule.msmTerms
  rw [entries_eq, List.map_map, List.length_flatMap]
  refine congrArg (·.sum + 1) (List.map_congr_left fun e _ => ?_)
  exact comPairsT_length p vk a _ _

/-- **The pairs of a commitment add up to it**, times the scalar. -/
theorem comPairsT_sum (sc : Fr r) (c : Option CommitSlot) :
    ((comPairsT p vk a sc c).map fun q => gsmul q.2 q.1).prod =
      gsmul sc (comT p vk a.1 a.2.1 a.2.2 c) := by
  rcases c with _ | s
  · -- the linearized commitment: the scalar goes into both sums
    simp only [comPairsT, comT, linComT, gsmul_mul, gsmul_list_prod, List.map_append,
      List.prod_append, List.map_map]
    refine congrArg₂ _ (congrArg List.prod (List.map_congr_left fun j _ => ?_))
      (congrArg List.prod (List.map_congr_left fun x _ => ?_))
    · simp only [Function.comp_apply, mul_comm sc, gsmul_mul_scalar]
    · simp only [Function.comp_apply, mul_comm sc, gsmul_mul_scalar]
  · cases s <;> simp [comPairsT, comT, gsmul_one_pt]

/-- **The pairs of the frame add up to the final commitment.** Points and scalars only.

    Reading: the sum of scalar times point over the pairs is `finalComT`; there are as many pairs as
    `msmTerms` says, at least one. -/
theorem msmPairsT_sum : ((msmPairsT p vk a).map fun q => gsmul q.2 q.1).prod =
      finalComT p vk a.1 a.2.1 a.2.2 ∧ (msmPairsT p vk a).length = p.opening.msmTerms := by
  constructor
  · have h : ∀ (es : List (ℕ × ℕ × Option CommitSlot)),
        ((es.flatMap (entPairs p vk a)).map fun q => gsmul q.2 q.1).prod =
          (es.map fun e => gsmul (powT (cutT p) a.1.x1 e.2.1 * powT (cutT p) a.1.x4 e.1)
            (comT p vk a.1 a.2.1 a.2.2 e.2.2)).prod := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih =>
          rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
            List.prod_cons, entPairs, comPairsT_sum]
    have h' : ∀ (l : List (PointSet × ℕ)) (f : PointSet × ℕ → List (ℕ × ℕ × Option CommitSlot))
        (g : ℕ × ℕ × Option CommitSlot → G),
        ((l.flatMap f).map g).prod = (l.map fun x => ((f x).map g).prod).prod := by
      intro l f g
      induction l with
      | nil => rfl
      | cons x l ih => simp [List.flatMap_cons, ih]
    rw [msmPairsT_eq, List.map_append, List.prod_append, h, entT, h', finalComT]
    simp [Function.comp_def]
  · rw [msmPairsT_eq, List.length_append, List.length_singleton, entPairs_length]

end

end Midfall.Proofs.Algebra.Stages
