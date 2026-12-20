import Midfall.Compiler.Coverage.Flow.PcsSimStages

/-! Supply interpolation data from the actual evaluation prefix and carry protected reads through its writes. -/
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
include h in
theorem Assembly.sets (hi : Evaluations.Input cs o.out.plan out bs s)
    (ht : Evaluations.Prefix o.out.plan out bs s bs.length t) :
    Interpolation.Sets cs (pro.ctx v o.out.plan) o.out.plan out bs
      (pro.rows v o.out.plan) t := by
  refine ⟨Interpolation.indexed h.specs h.planned h.prepared,rfl,?_⟩
  intro i ps es hp he
  have heq := hi.size he hp
  have hu := (List.getElem?_eq_some_iff.mp he).choose
  have hq := context_queries (pro := pro) (v := v) h.specs.toFrame h.planned
  have hs := Evaluations.offset_small (l := o.out.plan) hp
  refine ⟨heq,h.literals,hq.bound _ hu,hq.cells _ hu,?_,ht.saved i es he hu,?_⟩
  · rw [heq]
    exact h.geometry.evals_safe.inside hs
  · rw [heq]
    exact (h.geometry.evals_away.2.2.symm.shrink hs).symm

include h in
theorem Assembly.after_evaluation
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hf : First (atPlan v n a chunks k o.out.plan) o.out.plan out bs s t)
    (hp : Evaluations.Prefix o.out.plan out bs t bs.length u) :
    Keeps (atPlan v n a chunks k o.out.plan) s.heap u.heap ∧
    Interpolation.Input cs o.out.plan (rotations out) u := by
  have hg := h.geometry
  have hk := hf.keeps.trans (β := t.heap) (γ := u.heap)
    (fun _ _ hp' hn => hp.change hn (hg.evals_away.1 hp'))
  have hu := hi.keep hg hk
  refine ⟨hk,hp.vars,h.literals,(hu.words _ (by simp [Opening.scalarInputs])).2,
    (hu.words _ (by simp [Opening.scalarInputs])).2,hg.qPtr.safe hg,hu.ptr,hg.rotation_safe,
    ?_,PcsProof.rotations_nd out⟩
  intro r hr
  have hx := hg.rotation_away.2.2.inside (cell_bound (List.idxOf_lt_length_of_mem hr))
  exact (hp.change (by decide) hx).load (hf.placed r hr)

include h in
theorem Assembly.after_interpolation (hp : Powers.Values o.out.plan (powerCount bs) s.heap)
    (ho : Interpolation.Output (pro.ctx v o.out.plan) o.out.plan (pro.rows v o.out.plan) s t) :
    Powers.Values o.out.plan (powerCount bs) t.heap := by
  obtain ⟨β,ha,hb⟩ := ho.writes
  obtain ⟨_,_,h₁,h₂,_⟩ := h.geometry.powers_away
  intro i hi hj
  exact hb.load (h₂.symm.shrink (cell_bound hj)).symm
    (ha.load (h₁.symm.shrink (cell_bound hj)).symm (hp i hi hj))

#assert_axioms Assembly.sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.after_evaluation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.after_interpolation [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

