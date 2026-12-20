import Midfall.Compiler.Coverage.Flow.PcsSimTrace

/-! The actual allocator chooses all three array locations together. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open PlanNew (pn)
open Permissions (boundary)
open Opening (Context wordAt unitPoint Point Row)
open Pcs.Render (rotations powerCount)
open PcsProof (atPlan Specs Frame)
open Vm.Execution (selectorSlot resultSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {l : Vm.Plan} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {ctx : Context} {s t u : State}
    {v : Key} {n a k i j p q m : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {z : Site} {o : CertOut}
    {δ : Fr r} {pro : Opening.Program}
    {α β γ : Opening.Heap} {P Q : Point} {rows : List Row}
    {es : List CommitmentEntry} {c : CommitmentEntry} {wd : Generator.Word}
    {rs : List Int} {r' : Int}


def Place (m : VerifierMemoryLayout) (t : Nat) :=
  (Spill.needed m.pcs = false ∧
   pn m.rotPointsMptr = t+1664 ∧ pn m.x1PowersMptr = t+2560 ∧ pn m.qEvalSetMptr = t+4640) ∨
  (pn m.rotPointsMptr = Spill.start m ∧ pn m.x1PowersMptr = Spill.powers m ∧
   pn m.qEvalSetMptr = Spill.evals m)

theorem adjusted {m : VerifierMemoryLayout} {p : Nat}
    (hr : m.rotPointsMptr = Layout.atOffset (p+1664))
    (hp : m.x1PowersMptr = Layout.atOffset (p+2560))
    (he : m.qEvalSetMptr = Layout.atOffset (p+4640)) :
    Place (Spill.adjust m) p := by
  cases hs : Spill.needed m.pcs with
  | false =>
    rw [Spill.retained hs]
    exact .inl ⟨hs,(congrArg pn hr).trans (pn_offset _),
      (congrArg pn hp).trans (pn_offset _),(congrArg pn he).trans (pn_offset _)⟩
  | true =>
    obtain ⟨ha,hb,hc,_⟩ := Spill.reserved hs
    exact .inr ⟨(congrArg pn ha).trans (pn_offset _),
      (congrArg pn hb).trans (pn_offset _),(congrArg pn hc).trans (pn_offset _)⟩

theorem locations (h : Origin z l cfg) : Place l.memory z.t := by
  have ht : thetaBase (pn (Layout.atOffset z.v)) l.vk.len = z.t := by
    rw [pn_offset,← h.bytes]; rfl
  rw [h.memory,←ht]
  exact adjusted rfl rfl rfl

#assert_axioms adjusted [propext, Classical.choice, Quot.sound] native []
#assert_axioms locations [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
