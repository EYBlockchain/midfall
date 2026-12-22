import Midfall.Proofs.Algebra.Stages.Opening
import Midfall.Reference.Exec.Kzg.GSMul
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Midfall.Proofs.Algebra.Stages.OpeningGroups: the Reference's groups of opening queries

## Purpose
The relation in the middle of the comparison of the opening section with the Reference (group V6 of
docs/STAGES.md, `Stages/OpeningRef/`). `multi_prepare` first groups its queries by commitment and by
point set (`constructIntermediateSets`), then batches each group (`buildQ`). The planner did the
same grouping once, on the queries at the challenge 1 (`Midfall.Gen.pointSets`), and the contract
has the result in its text. `Grouped` says that the groups of the run are those of the plan.
Layer: algebra (SPEC §10), part 2.

## Main definitions
* `sortedSets`: the order in which `buildQ` treats the point sets.
* `Grouped`: **the groups of the run are the point sets of the plan.**
* `setComT`: the batched commitment of one point set.

## Main statements
* `finalComT_eq_sets`: the final commitment is the batch of the batched commitments.

## Proof strategy
`finalComT_eq_sets`: the scalar action distributes over a product (`smul_sum` in additive
notation).

## Assumptions
None.

## Not covered
That the groups of a run satisfy `Grouped`: `groups_ok` (`Stages/OpeningRef/Found.lean`).

## References
`proofs/src/poly/kzg/utils.rs:37-133`, `proofs/src/poly/kzg/mod.rs:373-424`;
`Midfall/Reference/Exec/Kzg/MultiOpen.lean` (`buildQ`); `Midfall/Gen/Plan/Opening.lean`
(`pointSets`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan PointSet)

/-- **The order of the point sets in `buildQ`**: by size, and by number within a size
    (`kzg/mod.rs:409-411`). -/
def sortedSets (ps : Array (Array (Fr r))) : List ℕ :=
  MultiPrepare.sortById (fun i => ((ps.getD i #[]).size, i)) (List.range ps.size)

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (p : Plan) (vk : VerifyingKey (Fr r) G) (rd : Reads (Fr r) G) (q : Quot (Fr r))
  (lin : Fr r × Fr r)

/-- **The batched commitment of a point set**: the sum of its commitments, each times the power of
    `x1` of its position. The contract never computes it; the Reference does (`q_coms`). -/
def setComT (S : PointSet) : G :=
  (S.coms.zipIdx.map fun (c, i) => gsmul (powT (cutT p) rd.x1 i) (comT p vk rd q lin c)).prod

/-- **The Reference's groups `(cm, ps)` are the point sets of the plan.**

    In words: there are as many sets of points as in the plan; put them in the order of `buildQ`,
    and set number `s` has the points `x · ω^i` for the rotations `i` of the plan's set `s`, in that
    order; the commitments of the run with that set number are, in order, the ones of the plan's
    set, with the same group values, and with their claimed evaluations in the order of the
    rotations.

    `cm`, `ps` are the result of `constructIntermediateSets` on queries with `QueriesMatch`. Labels
    and point numbers are not mentioned: nothing after the grouping depends on them, except that a
    label vector must be as long as its scalars, which is in `refValue`. -/
structure Grouped (cm : Array (CD (Fr r) G)) (ps : Array (Array (Fr r))) : Prop where
  /-- Every commitment has an existing set (else `kzg/mod.rs:386` panics). -/
  index : ∀ cd ∈ cm, cd.setIndex < ps.size
  /-- The points. -/
  points : (sortedSets ps).map (fun i => ps.getD i #[]) =
    p.sets.map fun S => (S.rots.map (rotPoint vk rd.x)).toArray
  /-- The commitments and their evaluations. -/
  coms : (sortedSets ps).map (fun i => (cm.toList.filter (·.setIndex == i)).map fun cd =>
      (refValue cd.commitment, cd.evals.toList)) =
    p.sets.map fun S => S.coms.map fun c => (some (comT p vk rd q lin c),
      S.rots.map (evalT p rd q c))

/-- `gsmul` distributes over the product of a list. -/
theorem gsmul_list_prod (s : Fr r) (l : List G) : gsmul s l.prod = (l.map (gsmul s)).prod := by
  induction l with
  | nil => exact gsmul_one_pt s
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, gsmul_mul]

/-- Two factors one after the other, the first one first (`gsmul_mul_gsmul`). -/
theorem gsmul_mul_scalar (s t : Fr r) (Q : G) : gsmul (s * t) Q = gsmul t (gsmul s Q) := by
  rw [mul_comm, gsmul_mul_gsmul]

/-- **The final commitment from the batched commitments**: each times the power of `x4` of its set,
    and `f_com` times the last power. Used by `finalCom_ok` (`Stages/OpeningMsm.lean`). -/
theorem finalComT_eq_sets : finalComT p vk rd q lin =
    (p.sets.zipIdx.map fun (S, s) =>
      gsmul (powT (cutT p) rd.x4 s) (setComT p vk rd q lin S)).prod *
      gsmul (powT (cutT p) rd.x4 p.sets.length) (rd.ptNamed p.protocol .fCom) := by
  unfold finalComT setComT
  refine congrArg₂ _ (congrArg List.prod (List.map_congr_left fun a _ => ?_)) rfl
  obtain ⟨S, s⟩ := a
  simp only [gsmul_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun b _ => ?_)
  obtain ⟨c, i⟩ := b
  simp only [Function.comp_apply, gsmul_mul_scalar]

end

end Midfall.Proofs.Algebra.Stages
