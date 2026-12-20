import Midfall.Compiler.Coverage.External.Ports
import Midfall.Compiler.Coverage.External.Shadow

/-! The exact list of quotient reads fits the transmitted frame on every supported circuit. -/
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

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

open Flow (Site)
open Vm.Execution (vkBase ySlot inputFields)
open Evaluator (stream offset spanWords)
variable {D : Direct.Structured.Bindings}

theorem pointer {p : Nat} (h : p ∈ Flow.Bind.pointers z.t z.s.evals.length) :
    z.t ≤ p ∧ p + 32 ≤ z.t + 7040 + 32*z.s.evals.length := by
  rcases List.mem_append.mp h with hs|hs
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    have := (Flow.Bind.scalar_ok.2 q hq).2
    omega
  · obtain ⟨_,_,_⟩ := Flow.Bind.pointer_range hs
    omega

theorem includes (bo : Bounds z l ext) (ho : Origin z l cfg)
    (hd : D.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length))
    (hw : offset l + 32*spanWords a ≤ l.vk.len) :
    Evaluator.Includes l D a ext := by
  have hv := z.v_le
  simp only [Evaluator.Includes,bo.start,bo.stop,vkBase,ySlot,ho.addresses.vk,
    ho.addresses.y,pn_offset]
  refine ⟨le_rfl,?_,hw,by omega,by omega,?_⟩
  · rw [← ho.bytes]; omega
  · intro p hp
    have := pointer (z := z) (hd.mem_iff.mp hp)
    omega

/-- The input coordinates are beyond the VK, even though they travel in the same calldata. -/
theorem fields {p : Nat} {u : Vm.Term} (bo : Bounds z l ext) (ho : Origin z l cfg)
    (hd : D.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length))
    (hx : (p,u) ∈ inputFields l D) :
    vkBase l + l.vk.len ≤ p ∧ p + 32 ≤ ext.frameEnd := by
  have hv := z.v_le
  rw [vkBase,ho.addresses.vk,pn_offset,← ho.bytes,bo.stop]
  rcases List.mem_cons.mp hx with h|h
  · have he : p = ySlot l := congrArg Prod.fst h
    rw [he,ySlot,ho.addresses.y,pn_offset]
    omega
  · obtain ⟨p',hp,he⟩ := List.mem_map.mp h
    have hm : p' = p := congrArg Prod.fst he
    have := pointer (z := z) (hd.mem_iff.mp hp)
    omega

theorem region (bo : Bounds z l ext) (ho : Origin z l cfg) (hu : z.edge < 2^210) :
    l.memory.quotientReturnMptr ≤ vkBase l ∧ vkBase l + l.vk.len ≤ ext.frameEnd ∧
    ext.frameEnd ≤ 2^256 := by
  have hl := Ending.low z
  have hv := z.v_le
  have he := z.evals_le
  have ha : z.a ≤ z.edge := by unfold Flow.Site.edge; omega
  rw [ho.scratch.qreturn,vkBase,ho.addresses.vk,pn_offset,← ho.bytes,bo.stop]
  omega

end External


#assert_axioms External.pointer [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.includes [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.region [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
