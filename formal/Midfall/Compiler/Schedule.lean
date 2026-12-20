import Midfall.Compiler.VmGates
import Midfall.Compiler.Gap

/-!
Projection of the whole VM plan, including the inline prefix, each native
callback expansion and the structured tail, onto its ordered fold sites.
Use the protocol counts for the three trailing families. These counts must
also match successful evaluation by the native verifier.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

open Midfall.CheckedGenerator.Fold

def targets (l : Plan) (rows : Rows) : List Bucket :=
  let n := l.meta_.protocol.quotient
  rows.map Prod.fst ++ List.replicate (n.permutation + n.lookup + n.trash) none

def expandItem (plan : QuotientProgramPlan) : QuotientProgramItem → List QuotientIdentity
  | .identity i => [i]
  | .nativeIdentity n => plan.nativeIdentities[n]?.toList
  | .nativePermutation => plan.nativePermutationIdentities
  | .nativeLookup => plan.nativeLookupIdentities

def execution (plan : QuotientProgramPlan) : List QuotientIdentity :=
  plan.inlineIdentities ++ plan.items.flatMap (expandItem plan) ++ plan.structuredTailIdentities

/-- The outer option distinguishes an invalid index from the main bucket. -/
def mark (plan : QuotientProgramPlan) (i : QuotientIdentity) : Nat × Option Bucket :=
  (i.meta_.globalIndex, match i.target with
    | .main => some none
    | .selector s => plan.sortedSimple[s]?.map some)

def expected (ts : List Bucket) : List (Nat × Option Bucket) :=
  ts.zipIdx.map fun (b, i) => (i, some b)

def tails (q : PlannedQuotient) : List (Nat × Nat) :=
  q.plan.sortedSimple.zip q.plan.selectorFold.tailExponents

def tailWrites (exponents : List Nat) : List (Nat × Nat) :=
  exponents.zipIdx.filterMap fun (t, i) =>
    if t = 0 then none else some (i * 32, t * 32)

def Ordered (l : Plan) (rows : Rows) (q : PlannedQuotient) : Prop :=
  let plan := q.plan
  let sp := plan.selectorFold
  let ts := targets l rows
  l.meta_.protocol.quotient.gates = rows.length ∧
  plan.sortedSimple = l.sortedSimple ∧ plan.sortedSimple.Nodup ∧
  (execution plan).map (mark plan) = expected ts ∧
  sp.gapsByIdentity.map Option.isSome = ts.map Option.isSome ∧
  plan.sortedSimple.length = sp.tailExponents.length ∧
  q.program.selectorMaxPower = sp.maxPower ∧
  (q.program.selectorTailUpdates.map fun u => (u.selectorOffset, u.powerOffset)) =
    tailWrites sp.tailExponents ∧
  (∀ k ∈ sp.tailExponents, k ≤ sp.maxPower) ∧
  (∀ k ∈ sp.gapsByIdentity, k.getD 0 ≤ sp.maxPower)

instance (l : Plan) (rows : Rows) (q : PlannedQuotient) : Decidable (Ordered l rows q) := by
  unfold Ordered
  dsimp only
  infer_instance

def schedule (l : Plan) (rows : Rows) (q : PlannedQuotient) : Bool :=
  decide (Ordered l rows q) && (tails q).all fun (c, t) =>
    validGaps c t (targets l rows) q.plan.selectorFold.gapsByIdentity none

theorem schedule_iff (l : Plan) (rows : Rows) (q : PlannedQuotient) :
    schedule l rows q = true ↔ Ordered l rows q ∧
      ∀ ct ∈ tails q,
        validGaps ct.1 ct.2 (targets l rows) q.plan.selectorFold.gapsByIdentity none = true := by
  simp [schedule]

theorem all_columns {l : Plan} {rows : Rows} {q : PlannedQuotient}
    (ok : schedule l rows q = true) :
    (tails q).map Prod.fst = q.plan.sortedSimple := by
  have h := ((schedule_iff _ _ _).mp ok).1
  exact List.map_fst_zip (Nat.le_of_eq h.2.2.2.2.2.1)

theorem all_sites {l : Plan} {rows : Rows} {q : PlannedQuotient}
    (ok : schedule l rows q = true) :
    ((q.plan.inlineIdentities ++ (packets q).flatMap
        (fun p => expandItem q.plan p.item) ++ q.plan.structuredTailIdentities).map (mark q.plan)) =
      expected (targets l rows) := by
  have h := ((schedule_iff _ _ _).mp ok).1
  have ordered := h.2.2.2.1
  unfold execution at ordered
  rw [← packets_items q] at ordered
  simpa only [List.flatMap_map] using ordered

theorem fold_ok {l : Plan} {rows : Rows} {q : PlannedQuotient}
    (ok : schedule l rows q = true) (xs : List (Row Scalar))
    (order : xs.map Prod.fst = targets l rows) (y : Nat) :
    vmBucket y xs none = bucket none (linearizationFold (y : Scalar) xs).1 ∧
    ∀ ct ∈ tails q,
      selector ct.1 y ct.2 xs q.plan.selectorFold.gapsByIdentity 0 =
        bucket (some ct.1) (linearizationFold (y : Scalar) xs).1 := by
  constructor
  · rw [vmBucket, vm_main, (reference _ _ _).1]
  · intro ct hm
    apply selector_correct
    rw [order]
    exact ((schedule_iff _ _ _).mp ok).2 ct hm

#assert_axioms all_sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms all_columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms fold_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
