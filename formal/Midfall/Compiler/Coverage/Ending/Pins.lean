import Midfall.Compiler.Coverage.Ending.Position

/-! Resolve the final pairing operands and gas prices against the emitted constant declarations. -/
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

theorem pinned (ho : Origin z l cfg) (hv : pv.memory = l.memory)
    (hp : Parameters pv m ar.extra) (hh : m.vkHeader = vkHeaderTemplateSlotsDefault)
    (hg : m.templateConstants = templateConstantsDefault) (hx : Hits z (constTableOf m)) :
    Final.Pinned (Final.layout l) (constTableOf m) := by
  refine ⟨?_,?_,?_,?_,?_,hx.precompile,hx.proofRejected,?_⟩
  · exact (get_shared (v := pn pv.memory.pairingRhsMptr) hp (by decide +kernel) (by kernel_rfl)).trans
      (by rw [hv]; rfl)
  · exact (get_shared (v := pn pv.memory.pairingLhsMptr) hp (by decide +kernel) (by kernel_rfl)).trans
      (by rw [hv]; rfl)
  · have h : (constTableOf m).lookup "G2_BASE_MPTR" =
        some (pn (pv.memory.vkMptr.add m.vkHeader.g2Base)) :=
      get_shared hp (by decide +kernel) (by kernel_rfl)
    rw [hv,ho.addresses.vk,hh,offset_add,pn_offset] at h
    rw [Final.layout,ho.addresses.vk,pn_offset,h]
    rfl
  · have h : (constTableOf m).lookup "NEG_S_G2_BASE_MPTR" =
        some (pn (pv.memory.vkMptr.add m.vkHeader.negSG2Base)) :=
      get_shared hp (by decide +kernel) (by kernel_rfl)
    rw [hv,ho.addresses.vk,hh,offset_add,pn_offset] at h
    rw [Final.layout,ho.addresses.vk,pn_offset,h]
    rfl
  · exact (get_shared (v := m.templateConstants.gas.pairingTwoPair) hp
      (by decide +kernel) (by kernel_rfl)).trans (by rw [hg]; rfl)
  · exact (get_shared (v := pv.memory.verifierReturnMptr) hp (by decide +kernel)
      (by kernel_rfl)).trans (by rw [hv]; rfl)

theorem single (ho : Origin z ar.output.out.plan cfg)
    (hu : z.edge < 2^210) (hz : 31 ≤ ar.output.out.plan.vk.constants.length)
    (hp : Decider.Fits gi ar) (hb : Flow.Built gi ar.output) :
    Final.check ar.output = true :=
  (Final.check_iff _).mpr ⟨final_fit ho hu (room ho hz),
    pinned ho rfl hp.constants hp.positions.1 (Syntax.assembly hb).template
      (Flow.hits ho rfl ho.offsets hp.constants hp.positions.1)⟩

structure BatchPins (l : Vm.Plan) (tab : Source.Table) : Prop where
  upper : Upper tab
  last : Final.Pinned (Final.layout l) tab
  digest : tab.lookup "VK_DIGEST_MPTR" = some (Batch.layout l).digest
  lhs : tab.lookup "ACC_LHS_MPTR" = some (Accumulator.lhs l)
  rhs : tab.lookup "ACC_RHS_MPTR" = some (Accumulator.rhs l)
  add : tab.lookup "G1ADD_GAS" = some 375
  msm : tab.lookup "G1MSM_GAS_1PAIR" = some 12000

theorem batch_terms (ho : Origin z l cfg) (hv : pv.memory = l.memory)
    (hp : Parameters pv m ar.extra) (hh : m.vkHeader = vkHeaderTemplateSlotsDefault)
    (hg : m.templateConstants = templateConstantsDefault) (hx : Hits z (constTableOf m)) :
    BatchPins l (constTableOf m) := by
  refine ⟨hx.keys,pinned ho hv hp hh hg hx,?_,?_,?_,?_,?_⟩
  · rw [Batch.layout,ho.addresses.vk,pn_offset]
    exact hx.vkDigest
  · exact (get_shared (v := pn pv.memory.accLhsMptr) hp (by decide +kernel) (by kernel_rfl)).trans
      (by rw [hv]; rfl)
  · exact (get_shared (v := pn pv.memory.accRhsMptr) hp (by decide +kernel) (by kernel_rfl)).trans
      (by rw [hv]; rfl)
  · exact (get_shared (v := m.templateConstants.gas.g1add) hp (by decide +kernel)
      (by kernel_rfl)).trans (by rw [hg]; rfl)
  · exact (get_shared (v := m.templateConstants.gas.g1msmOnePair) hp (by decide +kernel)
      (by kernel_rfl)).trans (by rw [hg]; rfl)

end Ending


#assert_axioms Ending.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.batch_terms [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
