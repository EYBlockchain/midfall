import Midfall.Compiler.Coverage.Payload.Agrees
import Midfall.Compiler.Coverage.Flow.Model
import Midfall.Compiler.Coverage.Arena.Memory
import Midfall.Compiler.Coverage.Pcs.Reservation

/-! Wire equality, exact call size and memory checks from the actual planner projections. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}

variable {key : Vk.Inputs} {pv : PlanView} {m : ConstraintSystemMeta}
  {gi : DeciderRequest.Model} {o : CertOut}

variable {x : Release.Pinned.Request} {q : DeciderRequest.Input} {t : Decider.Target}
  {c : Codegen.Target} {b₀ : Nat} {cs : Array Nat}

variable {cfg : VerifierMemoryLayoutConfig} {s₀ : Streams} {l : Vm.Plan}

/-- Budget for one length, selectors, and every proof section. This sufficient
bound leaves the frozen input predicate intact. -/
def Space (n : Nat) := n + 8200 ≤ 2^31

def site (s : Streams) (n k : Nat) (l : Vm.Plan) : Flow.Site :=
  ⟨s,abiVerifyProofProofCptr,k,n,l.vk.len⟩

abbrev Shaped (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (k : Nat)
    (cfg : VerifierMemoryLayoutConfig) (o : CertOut) :=
  Flow.Origin (site (schedule gi.vk b cs) gi.cfg.numInstances k o.out.plan) o.out.plan cfg

theorem proof_shape (hs : Shaped gi b₀ cs k cfg o) :
    o.out.plan.proofLayout = WirePlan.offsets (schedule gi.vk b₀ cs) abiVerifyProofProofCptr
      (schedule gi.vk b₀ cs).evals.length k := hs.offsets

theorem call_eq (hs : Shaped gi b₀ cs k cfg o) :
    let s := schedule gi.vk b₀ cs
    callSize (renderOf gi o) = 100 + 128 * (s.commitments.length + 2) +
      32 * (s.evals.length + k) + 32 + 32 * gi.cfg.numInstances := by
  change o.out.plan.proofLayout.proofEnd + 32 + 32 * gi.cfg.numInstances = _
  rw [proof_shape hs,WirePlan.proof_end]
  rfl

theorem call_limit (hi : Initial gi.vk gi.cfg.numInstances b₀ cs)
    (hn : Space gi.cfg.numInstances) (hk : k ≤ 2000) (hs : Shaped gi b₀ cs k cfg o) :
    callSize (renderOf gi o) < 2^36 := by
  rw [call_eq hs]
  have he := hi.evals
  have hc := hi.commitments
  unfold Space at hn
  omega

theorem transport (hs : Shaped gi b₀ cs k cfg o) (hc : callSize (renderOf gi o) < 2^36) :
    WireFacts (renderOf gi o) := by
  have hp := proofLen_eq_repackedLen_at _ _ _ _ _ (WirePlan.exact_offsets (schedule gi.vk b₀ cs)
    abiVerifyProofProofCptr (schedule gi.vk b₀ cs).evals.length k)
  refine ⟨by decide,?_,?_,?_,lt_trans hc (by decide)⟩
  · change o.out.plan.proofLayout.proofCptr = _
    rw [proof_shape hs]; rfl
  · change o.out.plan.proofLayout.proofLen =
      (RepackedProofLayoutPlan.fromProofLayout o.out.plan.proofLayout).repackedLen
    rw [proof_shape hs]
    exact hp.1
  · change o.out.plan.proofLayout.proofEnd =
      o.out.plan.proofLayout.proofCptr + o.out.plan.proofLayout.proofLen
    rw [proof_shape hs]
    exact hp.2

theorem map_ok (hs : Shaped gi b₀ cs k cfg o) (hl : Pcs.Limited cfg.pcs) :
    layoutCheck (renderOf gi o) = true := by
  obtain ⟨hv,hm⟩ := Arena.valid (s := schedule gi.vk b₀ cs) (n := gi.cfg.numInstances)
    (k := k) (key := o.out.plan.vk) hl
  change (o.out.plan.memory.map.wellFormedBool && o.out.plan.memory.validate.isOk) = true
  rw [hs.memory]
  exact Bool.and_eq_true_iff.mpr ⟨hm,congrArg Except.isOk hv⟩

end Payload


#assert_axioms Payload.proof_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.call_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.call_limit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.map_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
