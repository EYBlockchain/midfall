import Midfall.Compiler.Coverage.Flow.PcsSimRegions

/-! All bounded source, temporary and accumulator regions satisfy the permission range test. -/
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

theorem Live.outside (hp : Live z p n) (hq : z.t+1216 ≤ q ∧ q+m ≤ z.t+6432) :
    Outside p n q m := by unfold Live at hp; unfold Outside; omega

theorem Live.above (hp : Live z p n) (hq : temp z ≤ q) :
    Outside p n q m := .inl (hp.2.1.trans hq)

theorem Live.below (hp : Live z p n) (hq : q+m ≤ z.v) :
    Outside p n q m := .inr (hq.trans hp.1)

theorem Writes.early (h : Writes α β q m) (hq : q+m ≤ z.v) : Keeps z α β :=
  fun _ _ hp hn => h hn (hp.below hq)

theorem Writes.localBand (h : Writes α β q m) (hq : z.t+1216 ≤ q ∧ q+m ≤ z.t+6432) :
    Keeps z α β := fun _ _ hp hn => h hn (hp.outside hq)

theorem Writes.late (h : Writes α β q m) (hq : temp z ≤ q) : Keeps z α β :=
  fun _ _ hp hn => h hn (hp.above hq)

theorem Geometry.rotation_safe (h : Geometry z l out bs) :
    Safe (Walkers.baseAddr l) (width out) := by
  obtain ⟨hr,hp,he,hl,_⟩ := h.windows
  have := h.start
  have := h.theta
  unfold Safe Permissions.boundary
  omega

theorem Geometry.powers_safe (h : Geometry z l out bs) :
    Safe (Powers.addr l) (powersSize bs) := by
  obtain ⟨hr,hp,he,hl,_⟩ := h.windows
  have := h.start
  have := h.theta
  unfold Safe Permissions.boundary
  omega

theorem Geometry.evals_safe (h : Geometry z l out bs) :
    Safe (Evaluations.addr l) (evalSize out) := by
  obtain ⟨hr,hp,he,hl,_⟩ := h.windows
  have := h.start
  have := h.theta
  unfold Safe Permissions.boundary
  omega

theorem Geometry.table_safe (h : Geometry z l out bs) :
    Safe (Evaluations.tableBase l) (Evaluations.capacity out bs) := by
  have hc : Evaluations.capacity out bs ≤ 4000000*32 := Nat.mul_le_mul_right _ h.sizes.source
  rw [h.table]
  have := h.start
  have := h.theta
  have := first_early z
  have := h.limit
  unfold Safe Permissions.boundary
  omega

theorem Geometry.msm_safe (h : Geometry z l out bs) :
    Safe (Fused.baseAddr l) (msmSize l bs) := by
  have hc : msmSize l bs ≤ 87040000160 := h.sizes.final
  rw [h.final]
  have := h.start
  have := h.theta
  have := first_early z
  have := h.limit
  unfold Safe Permissions.boundary
  omega

#assert_axioms Live.outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Writes.localBand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.rotation_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.powers_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.evals_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.table_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.msm_safe [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

