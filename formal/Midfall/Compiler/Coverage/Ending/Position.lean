import Midfall.Compiler.Coverage.SyntaxBounds
import Midfall.Compiler.Coverage.Flow.WeightLimits
import Midfall.Compiler.Coverage.Flow.Assemble

/-! Memory bounds for the single-opening, carried-opening and batched terminal stages. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Ending

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned site)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem low (z : Flow.Site) : 5472 ≤ z.v := by
  unfold Flow.Site.v WirePlan.top
  omega

theorem room (ho : Origin z l cfg) (hz : 31 ≤ l.vk.constants.length) :
    992 ≤ z.bytes := by
  rw [ho.bytes]
  unfold Halo2VerifyingKey.len
  omega

theorem fixed (ho : Origin z l cfg) :
    l.memory.finalPairingScratchMptr = 4672 ∧
    l.memory.verifierReturnMptr = 4096 ∧
    l.memory.accumulatorPairingBatchMptr = 4096 := by
  rw [ho.memory]
  exact ⟨rfl,rfl,rfl⟩

theorem final_fit (ho : Origin z l cfg) (hu : z.edge < 2^210) (hz : 992 ≤ z.bytes) :
    (Final.layout l).Fits := by
  have ha := ho.addresses
  have hv := z.v_le
  have he := z.edge_low
  have hl := low z
  simp only [Final.Layout.Fits,Final.layout,(fixed ho).1,(fixed ho).2.1,ha.pairingRhs,
    ha.pairingLhs,ha.vk,pn_offset,show VkHeaderSlot.g2Base.word = 15 by rfl,
    show VkHeaderSlot.negSG2Base.word = 23 by rfl]
  omega

theorem batch_fit (ho : Origin z l cfg) (hu : z.edge < 2^210) (hz : 992 ≤ z.bytes) :
    Batch.Fits (Batch.layout l) := by
  have ha := ho.addresses
  have hv := z.v_le
  have he := z.edge_low
  have hl := low z
  simp only [Batch.Fits,Batch.Safe,Batch.Apart,Batch.layout,Final.layout,(fixed ho).2.2,
    ha.pairingRhs,ha.pairingLhs,ha.accRhs,ha.accLhs,ha.vk,pn_offset,
    show VkHeaderSlot.vkDigest.word = 0 by rfl,
    show VkHeaderSlot.g2Base.word = 15 by rfl,show VkHeaderSlot.negSG2Base.word = 23 by rfl]
  omega

theorem acc_fit (ho : Origin z l cfg) (hu : z.edge < 2^210) (hz : z.Fits)
    (hi : i + 12 = z.n) : Accumulator.Layout l i := by
  have ha := ho.addresses
  have hv := z.v_le
  have he := z.edge_low
  have hc := hz.abi
  unfold Flow.cap at hc
  simp only [Accumulator.Layout,Accumulator.first,Accumulator.lhs,Accumulator.rhs,Accumulator.scratch,
    ha.accLhs,ha.accRhs,ha.vk,pn_offset,(Syntax.Limits.at_end ho).2,ho.offsets,z.stop_eq,← ho.bytes,hi,alignUp]
  omega

end Ending


#assert_axioms Ending.low [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.room [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.final_fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.batch_fit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.acc_fit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
