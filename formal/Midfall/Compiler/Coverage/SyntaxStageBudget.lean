import Midfall.Compiler.Coverage.SyntaxStageAttempt
import Midfall.Compiler.Compact.PublicPlan
import Midfall.Compiler.Compact.Plan

/-! An executable preflight budget derived from the request and its syntax sizes. -/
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

open DeciderRequest.Bootstrap (provisional)

end
section
/-- Compute the inexpensive planning pass on the serialized request. Neither
generation nor file validation runs as part of this size calculation. -/
def candidatePlan (q : DeciderRequest.Input) (t : Decider.Target) (rel : Bool) : Option Bundle :=
  match q.setup with
  | none => Compact.plan (Compact.testInput (q.seed t)) (Compact.testSums pairingC.g₁) t.mode rel
  | some (xs,p) =>
    let u := q.publicInput t xs p
    u.plan u.sums t.mode rel

def candidateBudget (q : DeciderRequest.Input) (t : Decider.Target) (rel : Bool) : Nat :=
  match candidatePlan q t rel with
  | none => 0
  | some B => measured q (q.seed t) ((blindCount q.key.cs).getD 0) B

def passBudget (q : DeciderRequest.Input) (t : Decider.Target) : Nat :=
  max 132000 (max (candidateBudget q t false) (candidateBudget q t true))

/-- Include the independent evaluator preview for pinned deployments. -/
def deliveryBudget (q : DeciderRequest.Input) (t : Decider.Target) : Nat :=
  max (passBudget q t)
    (if t.pin.isSome then passBudget q DeciderRequest.Bootstrap.provisional else 0)

end
noncomputable section

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {fuel : Nat} {rel : Bool}

theorem candidatePlan_eq (hd : q.Denotes t gi) (hp : DeciderRequest.Positive q.frame)
    (rel : Bool) : candidatePlan q t rel = Decider.plan gi t.mode rel := by
  unfold candidatePlan DeciderRequest.Input.Denotes at *
  cases hs : q.setup with
  | none =>
    rw [hs] at hd
    subst gi
    exact Compact.plan_eq (Compact.test_input_matches (q.seed t)) _ _
  | some x =>
    rcases x with ⟨xs,p⟩
    rw [hs] at hd
    obtain ⟨s,hu,rfl⟩ := hd
    rw [DeciderRequest.Input.frame_public hs t,DeciderRequest.Positive] at hp
    have hh := (q.publicInput t xs p).attested_iff.mp hp
    exact Compact.Public.plan_eq (q.publicInput t xs p).sums_ok hh hu _ _

theorem measured_eq (hd : q.Denotes t gi) (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (B : Bundle) : measured q (q.seed t) ((blindCount q.key.cs).getD 0) B = measured q gi b B := by
  have hb := hi.dimensions.blind.1
  rw [hd.fields.1] at hb
  have hc : (renderOf (q.seed t) B.base.output).slice .pcs =
      (renderOf gi B.base.output).slice .pcs := by
    simp only [Render.slice,Render.pv,renderOf,hd.fields.2.1]
    rfl
  simp only [measured,traceDepth,weightDepth,pcsDepth,hc,hb,Option.getD_some]

theorem candidateBudget_eq (ha : Advertised t q) (hd : q.Denotes t gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hp : Decider.plan gi t.mode rel = some B) :
    candidateBudget q t rel = measured q gi b B := by
  rw [candidateBudget,candidatePlan_eq hd ha.positive,hp]
  exact measured_eq hd hi B

theorem candidateBudget_le (q : DeciderRequest.Input) (t : Decider.Target) (rel : Bool) :
    candidateBudget q t rel ≤ passBudget q t := by
  apply le_trans _ (le_max_right _ _)
  cases rel
  · exact le_max_left _ _
  · exact le_max_right _ _


def Adequate (q : DeciderRequest.Input) (t : Decider.Target) (fuel : Nat) : Prop :=
  passBudget q t ≤ fuel ∨ 2^108 ≤ fuel

theorem Adequate.enough (hf : Adequate q t fuel) : 132000 ≤ fuel := by
  rcases hf with he|he
  · exact (le_max_left _ _).trans he
  · exact (show 132000 ≤ 2^108 by decide).trans he

theorem Assembly.measuredEnough (h : Assembly q t gi b cs cfg B)
    (ha : Advertised t q) (hs : Payload.Sites gi.vk b cs)
    (hp : Decider.plan gi t.mode rel = some B)
    (hf : Adequate q t fuel) : measured q gi b B ≤ fuel := by
  rcases hf with he|he
  · rw [← candidateBudget_eq ha h.denotes h.frame.initial hp]
    exact (candidateBudget_le ..).trans he
  · exact (h.measuredBound hs).trans he

theorem delivery_enough (q : DeciderRequest.Input) (t : Decider.Target) :
    Adequate q t (deliveryBudget q t) := Or.inl (le_max_left _ _)

theorem preview_enough (q : DeciderRequest.Input) (p : Evaluator.Pin) :
    Adequate q DeciderRequest.Bootstrap.provisional (deliveryBudget q (.external p)) :=
  Or.inl (le_max_right _ _)

#assert_axioms Adequate.enough [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.measuredEnough [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivery_enough [propext, Classical.choice, Quot.sound] native []
#assert_axioms preview_enough [propext, Classical.choice, Quot.sound] native []
#assert_axioms candidatePlan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms measured_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms candidateBudget_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms candidateBudget_le [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
