import Midfall.Compiler.Coverage.Flow.PcsSimSetData

/-! Connect evaluation, interpolation, final MSM and pairing using their actual intermediate heaps. -/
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
def front (l : Vm.Plan) (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) :=
  [PcsCode.walk out,pcsBlock2Ast (powerCount bs) true] ++
    PcsText.slots out (Evaluations.tableBase l) bs

structure Middle (z : Site) (cs : Source.Table) (ctx : Context) (l : Vm.Plan)
    (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping)
    (rows : List Row) (s t : State) : Prop where
  vars : Interpolation.Input cs l (rotations out) t
  sets : Interpolation.Sets cs ctx l out bs rows t
  table : t.table = []
  guards : t.guards = s.guards
  keeps : Keeps z s.heap t.heap
  powers : Powers.Values l (powerCount bs) t.heap

include h in
theorem Assembly.middle (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hs : s.vars = []) (ht : s.table = []) :
    ∃ t, Series cs (pro.ctx v o.out.plan) s (front o.out.plan out bs) t ∧
      Middle (atPlan v n a chunks k o.out.plan) cs (pro.ctx v o.out.plan)
        o.out.plan out bs (pro.rows v o.out.plan) s t := by
  obtain ⟨t,hr,hf⟩ := h.first hi hs ht
  have he := h.evaluation (hi.keep h.geometry hf.keeps) hf.powers
  obtain ⟨u,hr',hp⟩ := Evaluations.run (ctx := pro.ctx v o.out.plan) he hf.vars hf.table
  obtain ⟨hk,ha⟩ := h.after_evaluation hi hf hp
  exact ⟨u,hr.append hr',ha,h.sets he hp,hp.table,hp.guards.trans hf.guards,hk,
    (he.frame hp.change).powers⟩

include h in
theorem Assembly.fused
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hp : Powers.Values o.out.plan (powerCount bs) s.heap)
    (ho : Interpolation.Output (pro.ctx v o.out.plan) o.out.plan (pro.rows v o.out.plan) s t) :
    Fused.Input cs (pro.ctx v o.out.plan) o.out.plan bs (pro.f v o.out.plan) t := by
  have hg := h.geometry
  have ht := hi.keep hg (hg.after_interp ho rfl)
  have hn : 0 < bs.length := by rw [h.planned.groups.size]; exact h.planned.positive
  exact ⟨h.head ht ho.vars,ho.table,hn,(context_masks h.specs.toFrame h.planned h.prepared).2,
    context_queries h.specs.toFrame h.planned,hg.f_eval,ho.stored,
    h.assets ht (h.after_interpolation hp ho),
    fun _ he _ hc => sources h.specs h.planned hg ht he hc,
    hg.final_safe,hg.v_safe,hg.final_apart⟩

include h in
theorem Assembly.pair
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (ho : Fused.Output o.out.plan bs (powerCount bs) y s t) :
    ∃ P, PairInputs.Input cs o.out.plan y P t ∧
      Opening.samePoint P (Fused.target o.out.plan (powerCount bs) bs) = true := by
  have hg := h.geometry
  have ht := hi.keep hg (hg.after_fused ho)
  obtain ⟨P,hp,he⟩ := ho.point
  exact ⟨P,⟨h.literals,h.gas,ho.vars,ho.table,hg.layout,(ht.points _ (.inr (.inr (.inl rfl)))).2,
    (ht.points _ (.inl rfl)).2,(ht.words _ (by simp [Opening.scalarInputs])).2,
    hg.final_safe,hg.v_safe,hp,ho.value⟩,he⟩

#assert_axioms Assembly.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.fused [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pair [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

