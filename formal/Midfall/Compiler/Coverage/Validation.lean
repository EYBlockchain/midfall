import Midfall.Compiler.Coverage.ReadGroups
import Midfall.Compiler.Coverage.EvalChecks
import Midfall.Compiler.Coverage.PcsChecks

/-! Discharge each guard in the port's validation routine. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

namespace Streams
variable (s : Streams)

private theorem check_n {x y : Nat} {bad rest : Except String Unit} (h : x = y)
    (ok : rest = .ok ()) : (if x != y then bad else rest) = .ok () := by
  simp [h,ok]

private theorem check_b {x : Bool} {bad rest : Except String Unit} (h : x = false)
    (ok : rest = .ok ()) : (if x then bad else rest) = .ok () := by
  simp [h,ok]

set_option maxHeartbeats 1500000 in
theorem validated (h : s.Fits) : s.plan.validate = .ok () := by
  unfold ProtocolPlan.validate
  refine check_n h.selectors ?_
  refine check_n s.quo_count ?_
  refine check_n s.grouped ?_
  refine check_n ?_ ?_
  · rw [s.nonquotient]
    simp only [plan,List.length_range,List.sum_eq_foldl]
  refine check_b s.noSelectors ?_
  refine check_n s.z_evals ?_
  refine check_n ?_ ?_
  · have he := s.l_evals
    rw [List.sum_eq_foldl] at he
    exact he
  have last' : s.plan.pcsQueries.getLast? = some .linearization := s.last
  have opened' : ((List.range s.plan.adviceIndices.length).filter fun i =>
      !(i ∈ btreeSetFromList natCmp (s.plan.adviceQueries.map QueryKey.column))) = [] := by
    simp only [plan,List.length_range]
    exact s.opened h
  simp only [last',opened',bind,Except.bind,pure,Except.pure]
  refine check_n s.multiplicities ?_
  refine check_n ?_ ?_
  · have he := s.helper_count
    rw [List.sum_eq_foldl] at he
    exact he
  refine check_n s.accumulator_count ?_
  refine check_n s.set_count ?_
  refine check_n s.trash_count ?_
  refine check_n ?_ ?_
  · simp only [plan,List.length_map,List.length_range]
  refine check_n rfl ?_
  refine check_n ?_ ?_
  · simp only [plan,List.length_map,List.length_range]
  refine check_b (s.disjoint h) ?_
  refine check_n ?_ ?_
  · change s.pcs.length - 1 = s.evals.length
    rw [s.length_pcs]; omega
  erw [show s.plan.proof.evals.filterMap instanceOf = [QueryKey.new 0 0] from
    s.instances.trans h.committed]
  rfl

end Streams


#assert_axioms Streams.validated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
