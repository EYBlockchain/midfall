import Midfall.Compiler.Coverage.Flow.PcsSimBands

/-! Ordinary source words and points are separate from the guarded G2, accumulator and pointer cells. -/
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


open PcsProof (model evalAddr scalar)
open Opening (slots)
open PairInputs (pi generator)
open Layout (atOffset)
def Special (z : Site) (p : Nat) :=
  p = z.v ∨ p = z.v+480 ∨ p = z.v+736 ∨
  p = z.t+576 ∨ p = z.t+704 ∨ p = z.t+6432

theorem ordered (z : Site) : z.t+7040 ≤ z.a ∧ z.a ≤ z.edge ∧ z.edge ≤ temp z :=
  ⟨le_trans (Nat.le_add_right _ _) z.evals_le,Nat.le_add_right _ _,before_temp z⟩

theorem ScalarSite.live (hp : ScalarSite z p) (h : Geometry z l out bs) :
    Live z p 32 := by
  have := ordered z
  have := h.theta
  unfold ScalarSite at hp
  unfold Live
  omega

theorem PointBand.live (hp : PointBand z p) (h : Geometry z l out bs) :
    Live z p 128 := by
  have := ordered z
  have := h.theta
  unfold PointBand at hp
  unfold Live
  omega

theorem ScalarSite.normal (hp : ScalarSite z p) (h : Geometry z l out bs) :
    ¬Special z p := by
  have := ordered z
  have := h.theta
  unfold ScalarSite at hp
  unfold Special
  omega

theorem PointBand.normal (hp : PointBand z p) (h : Geometry z l out bs) :
    ¬Special z p := by
  have := ordered z
  have := h.theta
  unfold PointBand at hp
  unfold Special
  omega

theorem PointBand.exclusive (hp : PointBand z p) (h : Geometry z l out bs) :
    ¬ScalarSite z p := by
  have := ordered z
  have := h.theta
  unfold PointBand at hp
  unfold ScalarSite
  omega

theorem Geometry.qPtr (h : Geometry z l out bs) :
    Live z (Interpolation.ptr l) 32 := by
  have := ordered z
  have := h.theta
  rw [Interpolation.ptr,h.addrs.qEvalCptr,pn_offset]
  unfold Live
  omega

theorem Geometry.key (h : Geometry z l out bs) :
    Live z (pn l.memory.vkMptr) 32 := by
  have := ordered z
  have := h.theta
  rw [h.addrs.vk,pn_offset]
  unfold Live
  omega

theorem Geometry.g2 (h : Geometry z l out bs) :
    Live z (Opening.header l .g2Base) 256 ∧ Live z (Opening.header l .negSG2Base) 256 := by
  have := ordered z
  have := h.theta
  rw [Opening.header,Opening.header,h.addrs.vk,pn_offset]
  change Live z (z.v+480) 256 ∧ Live z (z.v+736) 256
  unfold Live
  omega

theorem Geometry.acc (h : Geometry z l out bs) :
    Live z (Accumulator.lhs l) 128 ∧ Live z (Accumulator.rhs l) 128 := by
  have := ordered z
  have := h.theta
  rw [Accumulator.lhs,Accumulator.rhs,h.addrs.accLhs,h.addrs.accRhs,pn_offset,pn_offset]
  unfold Live
  omega

#assert_axioms ScalarSite.live [propext, Classical.choice, Quot.sound] native []
#assert_axioms PointBand.live [propext, Classical.choice, Quot.sound] native []
#assert_axioms ScalarSite.normal [propext, Classical.choice, Quot.sound] native []
#assert_axioms PointBand.normal [propext, Classical.choice, Quot.sound] native []
#assert_axioms PointBand.exclusive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.qPtr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.g2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.acc [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

