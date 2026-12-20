import Midfall.Compiler.Coverage.Flow.PcsSimPorts
import Midfall.Compiler.Opening.Rebuild

/-! Recover the arity of each symbolic input range from the verifier schedule. -/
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
theorem shape (h : Frame v n a chunks k cfg l) : Shape v (atPlan v n a chunks k l) := by
  have hc := h.native
  rw [h.origin.offsets] at hc
  exact shape_of h.initial hc

theorem fixed_size (h : Frame v n a chunks k cfg l) :
    v.fixedCommitments.size = (schedule v a chunks).fixed :=
  h.initial.key.domain.wf.fixedCommitmentsMatch

theorem permutation_size (h : Frame v n a chunks k cfg l) :
    v.permutation.commitments.size = (schedule v a chunks).columns.length := by
  rw [h.initial.key.domain.wf.permutationCommitmentsMatch]
  change _ = v.cs.permutation.columns.toList.length
  rw [Array.length_toList]

theorem lookup_size (h : Frame v n a chunks k cfg l) :
    (model v (schedule v a chunks) l δ).lookups.length = (schedule v a chunks).chunks.length := by
  rw [h.l_terms,List.length_map,←h.lookup_count,List.length_map]

theorem helper_size (h : Frame v n a chunks k cfg l) :
    ((model v (schedule v a chunks) l δ).lookups.map (·.helperEvals.size)).sum =
      (schedule v a chunks).chunks.sum := by
  simp only [h.l_terms,List.map_map,Function.comp_def,PcsProof.lEval,List.size_toArray,List.length_map]
  rw [h.lookup_count]

theorem trash_size (h : Frame v n a chunks k cfg l) :
    (model v (schedule v a chunks) l δ).trash.length = (schedule v a chunks).trash := by
  rw [h.t_terms,List.length_map,h.allocated]
  change (Allocation.tPart _ _).length = _
  rw [Allocation.tPart,Allocation.span,List.length_map,List.length_range]

theorem z_size (h : Frame v n a chunks k cfg l) :
    (model v (schedule v a chunks) l δ).sets.length = (schedule v a chunks).sets := by
  rw [h.z_terms,List.length_map,h.z_size]

theorem quotient_size (h : Frame v n a chunks k cfg l) :
    readAlgebraQuotientCount Features.solidity v = (schedule v a chunks).quotient :=
  (shape h).quotient

#assert_axioms shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms permutation_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms helper_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms trash_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms z_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms quotient_size [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

