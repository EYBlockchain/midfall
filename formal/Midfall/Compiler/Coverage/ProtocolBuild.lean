import Midfall.Compiler.Coverage.LowerStreams

/-! Relate the exposed schedule to the original protocol constructor. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances

variable {vk : Key} {n i : Nat}

variable {b : Nat} {cs : Array Nat}


private theorem zero_remap : ProtocolPlan.remapping 1 [] = .ok ([0],List.range 0) :=
  remap 0

set_option maxHeartbeats 700000 in
theorem Circuit.protocol_of_valid (h : Circuit vk n) (hc : Coverage.chunks vk = .ok cs)
    (hb : vk.cs.blindingFactors = .ok b) (hv : (schedule vk b cs).plan.validate = .ok ()) :
    ProtocolPlan.fromConstraintSystem Features.solidity vk.cs 1 =
      .ok (schedule vk b cs).plan := by
  have hp := h.queries.phases
  rw [h.queries.single,h.queries.noChallenges] at hp
  have hfix : ((schedule vk b cs).ordinary.length ==
      vk.cs.numFixedColumns - (schedule vk b cs).selectors.length) = true := by
    rw [h.ordinary,← (show vk.cs.numSimpleSelectors = (schedule vk b cs).selectors.length
      from h.queries.selectors)]
    exact beq_self_eq_true _
  unfold Coverage.chunks at hc
  simp only [bind,Except.bind] at hc
  unfold ProtocolPlan.fromConstraintSystem
  simp only [h.domain.wf.csDegreeMatches,h.queries.single,h.queries.noChallenges,
    hp,hc,remap,zero_remap,hb,bind,Except.bind]
  split
  · change (match (schedule vk b cs).plan.validate with
      | .ok _ => Except.ok (schedule vk b cs).plan
      | .error _ => Except.error (Fault.panic
          "proofs/solidity-verifier/src/lowering/protocol/mod.rs:642")) = _
    rw [hv]
  · rename_i e
    exact absurd hfix e


#assert_axioms Circuit.protocol_of_valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
