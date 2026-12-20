import Midfall.Compiler.Coverage.Flow.PcsSimSource
import Midfall.Compiler.Coverage.Flow.PcsSimLinear

/-! Prepare the final MSM directly from the native input distribution and the generated address plan. -/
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

variable {tail : Opening.Heap} {xs : List Nat} {f : Nat → Opening.Cell}

open PcsProof (Prepared)

attribute [local instance] Pcs.ecTest Pcs.ecLaw
open Fused (setup)
variable {y : Vm.Term} {col : EcPoint}

variable {tab : Source.Table}
/-- The compiler inputs fix every field, including the native program, independently of
the result of symbolic interpretation. -/
structure Assembly (v : Key) (n a : Nat) (chunks : Array Nat) (k : Nat)
    (cfg : VerifierMemoryLayoutConfig) (o : CertOut) (out : Generator.IntermediateSets)
    (bs : Pcs.Render.Grouping) (δ : Fr r) (pro : Opening.Program) (cs : Source.Table) : Prop where
  specs : Specs v n a chunks k cfg o.out.plan
  planned : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs
  prepared : Prepared v o (schedule v a chunks) δ out bs pro
  geometry : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs
  literals : Literals cs o.out.plan
  gas : PairInputs.Gas cs

theorem Assembly.selector (h : Assembly v n a chunks k cfg o out bs δ pro cs)
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (he : (j,i) ∈ enumIdx o.out.plan.meta_.simpleSelectorCols) :
    Fused.Selector (setup cs ctx o.out.plan bs y s) j i := by
  obtain ⟨hm,hk⟩ := selector_index h.specs.toFrame he
  have hb := PcsProof.selectors h.specs.toAssembler _ hm
  rw [fixed_size h.specs.toFrame] at hb
  refine ⟨?_,hk,point_source h.geometry hi ?_,word_source h.geometry hi ?_⟩
  · change slot cs 63 (ptrExpr (o.out.plan.data.fixedComms.getD i g1Identity).base) = _
    rw [h.specs.fixedSites,ecRange,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range hb,Option.map_some,Option.getD_some]
    exact concrete_slot
  · exact .inr (.inr (.inr (.inl (slot_mem (Nat.lt_add_right _ hb)))))
  · erw [←hk]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm))

theorem Assembly.assets (h : Assembly v n a chunks k cfg o out bs δ pro cs)
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hp : Powers.Values o.out.plan (powerCount bs) s.heap) :
    Fused.Assets (setup cs ctx o.out.plan bs y s) := by
  have hg := h.geometry
  exact ⟨h.literals,hg.msm_safe,hp,hg.powers_safe,hg.powers_away.2.2.2.2,
    fun _ hj => point_source hg hi (limb_site h.specs.toFrame hj),
    fun ⟨_,_⟩ he => h.selector hi he,point_source hg hi (.inr (.inl rfl))⟩

theorem Assembly.head (h : Assembly v n a chunks k cfg o out bs δ pro cs)
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap) (hs : s.vars = []) :
    Fused.Head cs o.out.plan s := by
  refine ⟨hs,h.literals,(hi.words _ ?_).2,(hi.words _ ?_).2,(hi.words _ ?_).2,
    h.geometry.qPtr.safe h.geometry,hi.ptr⟩
  · simp [Opening.scalarInputs]
  · rw [split_addr h.specs.toFrame]
    simp [Opening.scalarInputs]
  · rw [split_addr h.specs.toFrame]
    simp [Opening.scalarInputs]

#assert_axioms Assembly.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.assets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.head [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
