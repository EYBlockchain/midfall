import Midfall.Compiler.Coverage.Assembly
import Midfall.Compiler.Coverage.Rotation.Envelope
import Midfall.Compiler.Decider.Reusable

/-! The original hybrid QVM's reservation and writeback preserve the canonical header and both commitment arrays. -/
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

namespace Legacy

open Midfall.Generator.PlanNew
open Midfall.Generator.QuotientFold
open Solidity (Artifact Bundle)
open Payload (Realized Sites Ground)
open Pcs (needed)
variable {b k : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {B : Bundle} {l : Vm.Plan} {w : Halo2VerifyingKey} {o : CertOut}
  {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient}
  {m : Model} {z : Flow.Site} {s₀ : Streams}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


theorem header {i : Vk.Inputs} {env : VkBuildEnv QuotientProgramPlan}
    {codecs : VkPointCodecs G₁z G2fold}
    (hv : generateVk (P := pairingC) Features.solidity env codecs i = .ok w)
    (hb : generateBaseVk (P := pairingC) codecs i = .ok (Vk.base i)) :
    w.constants.take 31 = Vk.header i := by
  have hc := Vk.header_length i
  have hl : (Vk.header i).length ≤ w.constants.length := generateVk_prefix_length hv _ hb
  apply List.ext_getElem
  · rw [List.length_take,hc,min_eq_left (hc ▸ hl)]
  · intro j hj hg
    have he := generateVk_getD_lt hv _ hb j hg ("",0)
    change w.constants.getD j ("",0) = (Vk.header i).getD j ("",0) at he
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (lt_of_lt_of_le hg hl),
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hg] at he
    rw [List.getElem_take]
    exact he

theorem key {m₀ : ConstraintSystemMeta}
    (h : Advertised t q) (hd : q.Denotes t gi)
    (hv : generateVk (P := pairingC) Features.solidity (vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs)
      gi.codecs (buildInputsOf gi m₀) = .ok w)
    (hp : w.constructorPayloadMptr = vkConstructorPayloadStart) :
    Vk.Shape (buildInputsOf gi m₀) w := by
  have hb := h.vkBase hd m₀
  obtain ⟨h1,h2⟩ := generateVk_comms hv _ hb
  exact ⟨hp,h1,h2,header hv hb⟩

theorem counts {m₀ : ConstraintSystemMeta} (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (h : Vk.Shape (buildInputsOf gi m₀) w) :
    w.fixedComms.length = (schedule gi.vk b cs).fixed ∧
    w.permutationComms.length = (schedule gi.vk b cs).columns.length ∧
    31 ≤ w.constants.length := by
  have ht := congrArg List.length h.headerEq
  rw [List.length_take,Vk.header_length] at ht
  rw [h.fixed_length,h.perm_length]
  change gi.vk.fixedCommitments.size = _ ∧ gi.vk.permutation.commitments.size = _ ∧ _
  rw [hi.key.domain.wf.fixedCommitmentsMatch,hi.key.domain.wf.permutationCommitmentsMatch]
  exact ⟨rfl,Array.length_toList.symm,by omega⟩

end Legacy


#assert_axioms Legacy.header [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.counts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
