import Midfall.Compiler.Coverage.SyntaxStagePlan
import Midfall.Compiler.Coverage.SyntaxStageQvm
import Midfall.Compiler.Coverage.SyntaxStageDirect
import Midfall.Compiler.Coverage.Flow.TypedTotal
import Midfall.Compiler.Coverage.Vm.DirectScope
import Midfall.Compiler.Coverage.Vm.DirectEvaluation

/-! All four widened generation targets succeed on fitting advertised requests. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)

open Direct (Write)
variable {o : Direct.Product} {family : Source.Body} {d : Direct.Build}
  {g : Optimized.Emit.Generated} {opts : Optimized.Options}

variable {x : Release.Pinned.Request} {c : Codegen.Target} {m : Solidity.Mode}
  {rel : Bool} {ar : Release.Artifact}

theorem DirectRoute.typed (hr : DirectRoute B o family)
    (hp : Decider.plan gi .direct true = some B) :
    TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build := by
  obtain ⟨o',fs',he,ht⟩ := TypedDirect.selected hp
  have hh := hr.base.symm.trans he
  cases hh
  exact ht

theorem typedWide (ha : Advertised t q) (hd : q.Denotes t gi)
    (hm : t.mode = .direct) (he : t.pin = none)
    (hu : Rotation.Fits q.key q.instances) :
    ∃ b cs cfg B, Assembly q t gi b cs cfg B ∧ Decider.plan gi .direct true = some B ∧
      Payload.Sites gi.vk b cs := by
  obtain ⟨b,cs,hi,hn,hs⟩ := Rotation.wide ha hd hu
  have hx : gi.flags.externalQuotient = false := by
    rw [hd.fields.2.2,DeciderRequest.Input.flags,he]
    rfl
  obtain ⟨o,cfg,hg,hr,hf,ho⟩ := Flow.TypedPlan.generated_wide ha hd hi hs hx
  obtain ⟨B,h,hl,_⟩ := planTyped hd hm (Decider.accepted_ok (ha.accepted hd).1)
    hs hn (Payload.widened ha hd) hg hr hf ho
  exact ⟨b,cs,cfg,B,h,hl,hs⟩

theorem directGenerated (ha : Advertised .direct q) (hd : q.Denotes .direct gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q .direct fuel) :
    ∃ a, Decider.generate fuel gi .direct = some a := by
  obtain ⟨b,cs,cfg,B,h,hl,hs⟩ := typedWide ha hd rfl rfl hu
  obtain ⟨out,bs,hp⟩ := h.pcsTotal hs
  obtain ⟨o,fs,hr⟩ := h.direct_route hl
  have hv := h.direct_evaluate hl fuel
  have he := h.directEmitted hp hr (hr.typed hl)
  exact attempt_suffices ha hd rfl (h.attempted ha hl hp he hv.1 hv.2
    (h.measuredEnough ha hs hl hf))

theorem optimizedGenerated (ha : Advertised (.optimized opts) q)
    (hd : q.Denotes (.optimized opts) gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q (.optimized opts) fuel) :
    ∃ a, Decider.generate fuel gi (.optimized opts) = some a := by
  obtain ⟨b,cs,cfg,B,h,hl,hs⟩ := typedWide ha hd rfl rfl hu
  obtain ⟨out,bs,hp⟩ := h.pcsTotal hs
  obtain ⟨o,fs,g,hr,_,hshape,hsel,hev⟩ := h.optimized_evaluate hl ha.legal
    hf.enough
  have he := h.optimizedEmitted hp hr hshape (hr.optimized_scope hshape)
  exact attempt_suffices ha hd rfl (h.attempted ha hl hp he hsel hev
    (h.measuredEnough ha hs hl hf))

theorem widenedAt (ha : Advertised t q) (hd : q.Denotes t gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q t fuel) :
    ∃ a, Decider.generate fuel gi t = some a := by
  cases t with
  | qvm => exact inlineGenerated ha hd hu hf
  | external => exact pinnedGenerated ha hd hu hf
  | direct => exact directGenerated ha hd hu hf
  | optimized => exact optimizedGenerated ha hd hu hf

theorem widenedGenerated (ha : Advertised t q) (hd : q.Denotes t gi)
    (hu : Rotation.Fits q.key q.instances) (hf : 2^108 ≤ fuel) :
    ∃ a, Decider.generate fuel gi t = some a :=
  widenedAt ha hd hu (Or.inr hf)

#assert_axioms widenedAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms DirectRoute.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms typedWide [propext, Classical.choice, Quot.sound] native []
#assert_axioms directGenerated [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimizedGenerated [propext, Classical.choice, Quot.sound] native []
#assert_axioms widenedGenerated [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
