import Midfall.Compiler.Coverage.Flow.PcsSimAssemble

/-! Start symbolic execution with the rotation walk and the masked challenge powers. -/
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

variable (h : Assembly v n a chunks k cfg o out bs δ pro cs)
structure First (z : Site) (l : Vm.Plan) (out : Generator.IntermediateSets)
    (bs : Pcs.Render.Grouping) (s t : State) : Prop where
  vars : t.vars = []
  table : t.table = []
  guards : t.guards = s.guards
  keeps : Keeps z s.heap t.heap
  placed : ∀ r ∈ rotations out, Walkers.Placed l (rotations out) t r
  powers : Powers.Values l (powerCount bs) t.heap

include h in
theorem Assembly.first (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hs : s.vars = []) (ht : s.table = []) :
    ∃ t, Series cs (pro.ctx v o.out.plan) s
      [PcsCode.walk out,pcsBlock2Ast (powerCount bs) true] t ∧
      First (atPlan v n a chunks k o.out.plan) o.out.plan out bs s t := by
  let l := o.out.plan
  let z := atPlan v n a chunks k l
  have hg := h.geometry
  have ha : Walkers.Input cs o.out.plan (rotations out) s :=
    ⟨h.literals,hs,ht,(hi.words _ (by simp [Opening.scalarInputs])).2,
      (hi.words _ (by simp [Opening.scalarInputs])).2,
      (hi.words _ (by simp [Opening.scalarInputs])).2,hg.rotation_safe⟩
  obtain ⟨t,hr,htv,htt,hg₁,hw₁,ha₁⟩ := Walkers.complete ha (pro.ctx v l)
  have hk₁ : Keeps z s.heap t.heap := fun _ _ hp hn => hw₁ hn (hg.rotation_away.1 hp)
  have hi' := hi.keep hg hk₁
  have hb : Powers.Input cs (pro.ctx v l) o.out.plan (powerCount bs) t :=
    ⟨h.literals,htv,htt,(hi'.words _ (by simp [Opening.scalarInputs])).2,hg.powers_safe,
      (context_masks h.specs.toFrame h.planned h.prepared).1,
      Pcs.Render.power_positive h.planned,Evaluations.power_limit h.planned⟩
  obtain ⟨u,hr',huv,hut,hg₂,hw₂,ha₂⟩ := Powers.complete hb
  have hk₂ : Keeps z t.heap u.heap := fun _ _ hp hn => hw₂ hn (hg.powers_away.1 hp)
  refine ⟨u,hr.cons hr',huv,hut,hg₂.trans hg₁,hk₁.trans hk₂,?_,ha₂⟩
  intro r hr
  exact hw₂.load (hg.rotation_away.2.1.symm.shrink
    (cell_bound (List.idxOf_lt_length_of_mem hr))).symm (ha₁ r hr)

include h in
theorem Assembly.evaluation (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hp : Powers.Values o.out.plan (powerCount bs) s.heap) :
    Evaluations.Input cs o.out.plan out bs s := by
  have hg := h.geometry
  have hc := fun (c : CommitmentEntry) (he : c ∈ out.commitments) (w : Generator.Word)
    (hw : w ∈ c.evals) => cell h.specs h.literals hi h.planned he hw
  exact ⟨h.literals,h.planned,hp,hg.powers_safe,hg.powers_away.2.1,hg.evals_safe,hg.table_safe,
    hg.evals_away.2.1,fun c he w hw => (hc c he w hw).2,
    fun c he w hw => hg.evals_away.1 (hc c he w hw).1⟩

#assert_axioms Assembly.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.evaluation [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

