import Midfall.Compiler.Coverage.SyntaxStageGenerated
import Midfall.Compiler.Coverage.ReceiptPreview

/-! Select the evaluator using the independent preview pass before issuing a receipt. -/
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

open DeciderRequest.Bootstrap (preview provisional target)

variable {job : Decider.Build} {runtime : Bytes}

def evaluatorFile (fuel : Nat) (q : DeciderRequest.Input) (t : Decider.Target) : Option Bytes :=
  match t with
  | .external _ => (preview q.key.domain.k fuel (DeciderRequest.encode q)).map Prod.snd
  | _ => none

def widenedJob (fuel : Nat) (q : DeciderRequest.Input) (t : Decider.Target) : Delivery.Job :=
  ⟨DeciderRequest.encode q,if q.setup.isSome then .ceremony else .publicTest,t,
    evaluatorFile fuel q t,q.key.domain.k,fuel⟩

theorem widenedProfile (fuel : Nat) (q : DeciderRequest.Input) (t : Decider.Target) :
    (widenedJob fuel q t).profile.frame = q.setup.isSome := by
  simp only [widenedJob]
  cases q.setup.isSome <;> rfl

theorem Advertised.provisional {pin : Evaluator.Pin} (ha : Advertised (.external pin) q) :
    Advertised DeciderRequest.Bootstrap.provisional q :=
  ⟨ha.circuit,ha.setup,ha.carried,by decide +kernel⟩

theorem previewed (ha : Advertised t q) (hd : q.Denotes t gi)
    (hu : Rotation.Fits q.key q.instances) (hf : ∀ p, t = .external p → Adequate q provisional fuel)
    (hg : Decider.generate fuel gi t = some job) :
    evaluatorFile fuel q t = job.files.evaluator := by
  cases t with
  | external pin =>
    obtain ⟨gi₀,hd₀,_⟩ := DeciderRequest.Input.resolve ha.positive provisional
    obtain ⟨first,hfirst⟩ := pinnedGenerated ha.provisional hd₀ hu (hf pin rfl)
    obtain ⟨src,he,hp⟩ := Preview.source ha hd₀ hd hfirst hg (le_refl _)
    rw [evaluatorFile,hp,he]
    rfl
  | qvm | direct | optimized =>
    obtain ⟨v,hv⟩ := Decider.built hg
    have hc := hv.callee
    cases he : job.files.evaluator with
    | none => rfl
    | some src => rw [he] at hc; contradiction

theorem bootstrapped (ha : Advertised (target runtime) q)
    (hd : q.Denotes (target runtime) gi)
    (hu : Rotation.Fits q.key q.instances) (hf : Adequate q provisional fuel)
    (hg : Decider.generate fuel gi (target runtime) = some job) :
    DeciderRequest.Bootstrap.generate q.key.domain.k fuel (DeciderRequest.encode q) runtime =
      some (q.frame,job) := by
  obtain ⟨gi₀,hd₀,_⟩ := DeciderRequest.Input.resolve ha.positive provisional
  obtain ⟨first,hfirst⟩ := pinnedGenerated ha.provisional hd₀ hu hf
  exact Preview.bootstrap ha hd₀ hd hfirst hg (le_refl _)

#assert_axioms widenedProfile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.provisional [propext, Classical.choice, Quot.sound] native []
#assert_axioms previewed [propext, Classical.choice, Quot.sound] native []
#assert_axioms bootstrapped [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
