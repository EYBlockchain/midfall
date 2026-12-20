import Midfall.Compiler.Coverage.SyntaxStageIssue

/-! Widened source and receipt coverage at the same computable request budget. -/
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

structure Delivered (fuel : Nat) (q : DeciderRequest.Input) (t : Decider.Target)
    (gi : DeciderRequest.Model) (a : Decider.Build) (r : Delivery.Receipt) : Prop where
  model : q.Denotes t gi
  denoted : DeciderRequest.Denotes (widenedJob fuel q t).input t gi
  positive : DeciderRequest.Positive q.frame
  attested : DeciderRequest.Attested (widenedJob fuel q t).input
  generated : Decider.generate fuel gi t = some a
  decoded : DeciderRequest.generate fuel (widenedJob fuel q t).input t = some (q.frame,a)
  bounded : DeciderRequest.bounded q.key.domain.k fuel (widenedJob fuel q t).input t = some (q.frame,a)
  checked : Decider.check fuel gi t a.files = true
  files : DeciderRequest.check fuel (widenedJob fuel q t).input t a.files = true
  issue : (widenedJob fuel q t).issue = some r
  receipt : Delivery.Receipt.check (widenedJob fuel q t) r = true
  exactFiles : a.files = r.files
  sameFrame : r.pairing = q.frame
  evidence : Delivery.Evidence (widenedJob fuel q t) r gi a
  binding : Delivery.Issued (widenedJob fuel q t) r q a

theorem deliveredAt (ha : Advertised t q) (hd : q.Denotes t gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q t fuel)
    (hpin : ∀ p, t = .external p → Adequate q DeciderRequest.Bootstrap.provisional fuel) :
    ∃ a r, Delivered fuel q t gi a r := by
  obtain ⟨a,hg⟩ := widenedAt ha hd hu hf
  have he := previewed ha hd hu hpin hg
  obtain ⟨r,hi,hb,hv⟩ := widened_receipt (order := widenedJob fuel q t)
    ha hd hg rfl he (widenedProfile ..) rfl (le_refl _) rfl
  have hx : q.generate fuel t = some (q.frame,a) := by
    rw [DeciderRequest.Input.generate_eq hd ha.positive,hg]
    rfl
  have hy : DeciderRequest.generate fuel (widenedJob fuel q t).input t = some (q.frame,a) :=
    DeciderRequest.generate_iff.mpr ⟨q,rfl,hx⟩
  obtain ⟨u,hw⟩ := hv.issued
  have hq : u = q := by
    have hu : DeciderRequest.encode u = DeciderRequest.encode q := hw.request
    have hz := congrArg DeciderRequest.decode hu
    rw [DeciderRequest.decode_encode,DeciderRequest.decode_encode] at hz
    exact Option.some.inj hz
  subst u
  have hpair : r.pairing = q.frame := DeciderRequest.Input.generated_frame hw.compiled
  exact ⟨a,r,hd,⟨q,rfl,hd⟩,ha.positive,ha.attested,hg,hy,
    DeciderRequest.bounded_iff.mpr ⟨q,rfl,le_refl _,hx⟩,
    Decider.check_iff.mpr ⟨a,hg,rfl⟩,(DeciderRequest.exact_files hy).mpr rfl,
    hi,hb,hw.source,hpair,hv,hw⟩

theorem delivered (ha : Advertised t q) (hd : q.Denotes t gi)
    (hu : Rotation.Fits q.key q.instances) :
    ∃ a r, Delivered (deliveryBudget q t) q t gi a r := by
  apply deliveredAt ha hd hu (delivery_enough q t)
  rintro p rfl
  exact preview_enough q p

theorem widenedCoverage (ha : Advertised t q) (hu : Rotation.Fits q.key q.instances) :
    ∃ gi a r, Delivered (deliveryBudget q t) q t gi a r := by
  obtain ⟨gi,hd,_⟩ := DeciderRequest.Input.resolve ha.positive t
  exact ⟨gi,delivered ha hd hu⟩

#assert_axioms deliveredAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivered [propext, Classical.choice, Quot.sound] native []
#assert_axioms widenedCoverage [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
