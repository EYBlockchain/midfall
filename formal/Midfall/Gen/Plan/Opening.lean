import Midfall.Gen.Plan.Protocol
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Midfall.Gen.Plan.Opening: the point sets of the opening argument

## Purpose
The opening argument groups the opened polynomials by the set of rotations at which each is opened.
This file computes the groups, and makes the checks that depend on them. There are no addresses
here; `Midfall.Gen.Plan.Blocks` adds them and gives the `OpeningSchedule` of the block builders.
Layer 3 (`Gen`) of SPEC §5.3.

**The grouping is the Reference verifier's own function**, `constructIntermediateSets`, and so is
the sort that follows it, `MultiPrepare.sortById`. It runs on the queries that
`Schedule.pointSetCount` counts, those of the challenge `x = 1`. So the number of sets is the one
of the read schedule by definition, and the sets are the verifier's: another challenge multiplies
all points by one number. Only the last step is the planner's own: it gives each point `ω^i` its
rotation `i` back.

## Main definitions
* `PointSet`: a set of rotations with the polynomials opened there.
* `rotationAt`, `pointSets`: the grouping.
* `windowNeeds`, `windowRoom`: how long the tables of the block are, and how long they may be.
* `consumed`: the points of a proof that a precompile checks.
* `openingSets`: the point sets, or the reason why there are none.

## Main statements
None (definitions only).

## Proof strategy
Not applicable. For later: `Midfall/Proofs/Algebra/Schedule/PointSets.lean` proves that the grouping
does not depend on the challenge.

## Assumptions
None. A point has one rotation because of `rotationsDiffer` (`ProtocolPlan.of`).

## Not covered
The dummy queries of `outer-fewer-point-sets` (outside version 1).

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs` at the pin `33281c58`: 300-435 (the generator's
port of the grouping), 465-620 (`validate_absorbed_g1_precompile_coverage`), 741-785
(`memory_requirements`); `src/lowering/layout/memory.rs:942-1026` (the checks of the windows);
`proofs/src/poly/kzg/utils.rs:20-130`, `proofs/src/poly/kzg/mod.rs:409-424`. SPEC §8;
`docs/SKELETON.md` §3.1, §5 (task P3).
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Halo2 Midfall.Spec Midfall.Reference

/-! ### The groups -/

/-- **A point set**: the rotations, in the order in which the queries first use them, and the
    polynomials that are opened at exactly these, in the order of their first query. `none` is the
    linearized polynomial. -/
structure PointSet where
  /-- The rotations (`IntermediateSets.point_sets`, `kzg/mod.rs:292`). -/
  rots : List Int
  /-- The polynomials (`commitments_by_set`, `kzg/mod.rs:622-628`). -/
  coms : List (Option CommitSlot)
  deriving DecidableEq, Repr

section
variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- The rotation, among `rots`, whose point is `x` when the challenge is 1. -/
def rotationAt (vk : VerifyingKey (Fr p) G) (rots : List Int) (x : Fr p) : Int :=
  (rots.find? fun i => vk.domain.rotateOmega 1 (.value i) = x).getD 0

/-- The polynomial of a query built by `Schedule.modelQuery`. -/
def slotOf : CommitmentReference (Fr p) Unit → Option CommitSlot
  | .onePiece s _ => some s
  | .linear .. => none

/-- **The point sets of the queries `qs`**, the smallest first; sets of the same size stay in the
    order in which they were found (`sort_sets`, `kzg/mod.rs:397-421`). `rots` are the rotations of
    the queries. It fails when a polynomial is opened twice at a point. -/
def pointSets (vk : VerifyingKey (Fr p) G) (rots : List Int) (qs : List Schedule.QueryShape) :
    Except PlanError (List PointSet) :=
  match constructIntermediateSets CommitmentReference.beq
      (qs.map (Schedule.modelQuery vk 1)).toArray with
  | .error _ => .error .duplicateQuery
  | .ok (coms, sets) =>
    let order := MultiPrepare.sortById (fun i => ((sets.getD i #[]).size, i)) (List.range sets.size)
    .ok (order.map fun i =>
      { rots := (sets.getD i #[]).toList.map (rotationAt vk rots)
        coms := (coms.toList.filter (·.setIndex == i)).map fun c => slotOf c.commitment })

end

/-! ### The checks -/

/-- **The words each table of the opening block needs** (`memory_requirements`,
    `kzg/mod.rs:772-776`): one for each different rotation, one for each power of `x1` (as many as
    the largest set has polynomials), and one for each batched evaluation. -/
def windowNeeds (P : ProtocolPlan) (sets : List PointSet) : List (Window × Nat) :=
  [ (.rotPoints, P.rotations.length),
    (.x1Powers, (sets.map fun s => s.coms.length).foldl max 0),
    (.qEvalSet, (sets.map fun s => s.rots.length).sum) ]

/-- **The words a table has in memory**: up to the start of the next window. -/
def windowRoom : Window → Nat
  | .rotPoints => Window.x1Powers.word - Window.rotPoints.word
  | .x1Powers => Window.qCom.word - Window.x1Powers.word
  | .qCom => Window.qEvalSet.word - Window.qCom.word
  | .qEvalSet => Window.qEvalCptr.word - Window.qEvalSet.word
  | .qEvalCptr => 1
  | .g1Identity => 4
  | .evals => 0

/-- **The points of a proof that are an input of the final multi-scalar multiplication or of the
    pairing** (`precompile_validated_g1s`, `kzg/mod.rs:529-572`). These precompiles are the only
    place where a point of the proof is checked to be on the curve and in the subgroup. The
    committed instance is the point at infinity and is left out of the multiplication. -/
def consumed (P : ProtocolPlan) (sets : List PointSet) : List ProofPoint :=
  (sets.flatMap PointSet.coms).flatMap (fun
    | some (.instance_ _ _) => []
    | some s => [.com s]
    | none => (List.range P.limbs).map .limb) ++ [.fCom, .pi]

/-- **The point sets of an input, or why there are none.** `P` is its plan. -/
def openingSets (I : GenInput) (P : ProtocolPlan) : Except PlanError (List PointSet) := do
  let F := Features.of I.render
  let sets ← pointSets I.vk P.rotations (Schedule.queryShape I.vk F)
  if ¬ PointSetsFixed I.vk F then throw .pointSetsFixed
  if let some (w, need) := (windowNeeds P sets).find? (fun n => windowRoom n.1 < n.2) then
    throw (.window w need)
  if let some p := P.points.find? (fun p => !(consumed P sets).contains p) then
    throw (.uncoveredPoint p)
  return sets

end Midfall.Gen
