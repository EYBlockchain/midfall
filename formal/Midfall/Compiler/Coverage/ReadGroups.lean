import Midfall.Compiler.Coverage.Streams

/-! Consistency of proof commitments and transcript group sizes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

namespace Streams
variable (s : Streams)

theorem lookupCommitments (cs : List Nat) :
    (cs.map fun c => List.replicate c CommitmentRead.lookupHelper ++
      [CommitmentRead.lookupAccumulator]).flatten.length = cs.sum + cs.length := by
  induction cs <;> simp_all; omega

theorem helpers (cs : List Nat) :
    ((cs.map fun c => List.replicate c CommitmentRead.lookupHelper ++
      [CommitmentRead.lookupAccumulator]).flatten.filter CommitmentRead.isQuotient) = [] := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.filter_append,ih,List.filter_replicate,
      List.filter_cons,List.filter_nil]
    rfl

theorem quo_count :
    (s.commitments.filter CommitmentRead.isQuotient).length = s.quotient := by
  simp only [commitments,List.filter_append,helpers,List.filter_replicate]
  change (List.replicate s.quotient CommitmentRead.quotient).length = _
  exact List.length_replicate

theorem length_commitments :
    s.commitments.length = s.adv + s.chunks.length + s.sets +
      (s.chunks.sum + s.chunks.length) + s.trash + s.quotient := by
  simp only [commitments,List.length_append,List.length_replicate,
    List.length_range,lookupCommitments]

private theorem split_count {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

theorem nonquotient :
    s.plan.numNonQuotientCommitments = s.adv + s.chunks.length + s.sets +
      s.chunks.sum + s.chunks.length + s.trash := by
  have h := split_count CommitmentRead.isQuotient s.commitments
  rw [quo_count,length_commitments] at h
  change (s.commitments.filter fun c => !c.isQuotient).length = _
  omega

private theorem chunk_groups (cs : List Nat) :
    (cs.map fun c => [c,1]).flatten.sum = cs.sum + cs.length := by
  induction cs <;> simp_all; omega

private theorem first_group (n : Nat) :
    ([n].filter fun a => a != 0).sum = n := by
  by_cases h : n = 0 <;> simp [h]

theorem grouped :
    s.plan.commitmentReadGroups.foldl (fun a b => a + b) 0 = s.commitments.length := by
  change s.plan.commitmentReadGroups.foldl (· + ·) 0 = _
  rw [← List.sum_eq_foldl,length_commitments]
  simp only [ProtocolPlan.commitmentReadGroups,plan,List.sum_append,List.sum_singleton]
  by_cases ht : s.trash = 0 <;> by_cases hz : s.sets = 0 <;>
    by_cases hl : s.chunks.length = 0 <;>
    simp only [bne_iff_ne,ht,hz,hl,ne_eq,not_true_eq_false,ite_false,not_false_eq_true,
      ite_true,List.sum_append,first_group,chunk_groups,List.sum_singleton] <;> omega

end Streams


#assert_axioms Streams.lookupCommitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.quo_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.length_commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.nonquotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.grouped [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
