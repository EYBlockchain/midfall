import Midfall.Compiler.Coverage.Flow.BindAddress

/-! Discharge the complete static Lagrange input check from source and plan data. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Bind
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig}


open Midfall.LoweringV3 (chunkedOf)
variable (δ : Fr r)

theorem chunked (h : Initial v n a cs) :
    ∃ cl, chunkedOf v.csDegree v.cs.lookups.toList = some cl ∧
      cs.toList = cl.map LogupChunkedArgument.numChunks := by
  have hm := h.mapped
  rw [Coverage.chunks] at hm
  have he (l : LogupBatchedArgument (Fr r)) :
      (do let c ← l.chunkByDegree v.csDegree; Except.ok c.numChunks) =
        (l.chunkByDegree v.csDegree).map LogupChunkedArgument.numChunks := by
    cases l.chunkByDegree v.csDegree <;> rfl
  simp only [he] at hm
  exact LoweringV3.mapExceptArray_chunk _ _ hm

theorem profile (hi : Initial v n a cs) {cl : List (LogupChunkedArgument (Fr r))}
    (he : cs.toList = cl.map LogupChunkedArgument.numChunks) :
    Weights.shape (Weights.atImage v.cs (readAt (schedule v a cs) l δ)) =
      Weights.profile v cl := by
  have hs : (schedule v a cs).columns.length = v.permutation.commitments.size := by
    rw [hi.key.domain.wf.permutationCommitmentsMatch]
    exact Array.length_toList
  have hl : (schedule v a cs).chunks = cl.map LogupChunkedArgument.numChunks := he
  simp only [Weights.shape,Weights.atImage,readAt,symbolic,Inputs.queries,Direct.inputs,
    Array.toList_map,List.length_map,Array.length_toList,run_length,z_lengths,l_lengths,
    tTerms,Weights.profile,sets_eq v a cs,hs,hl,List.map_map]
  rfl

theorem readable (h : Initial v n a cs) : Weights.Readable v.cs := by
  refine ⟨h.key.domain.wf.singlePhase,?_,h.key.queries.ordinary⟩
  intro q hq
  have hp := List.mem_map_of_mem (f := columnSite) hq
  rw [h.key.queries.inputs] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false,columnSite,Prod.mk.injEq] at hp
  omega

theorem Seated.locations (h : Seated v n a cs k l)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length) :
    Weights.Locations v l (binding v (schedule v a cs) l δ) :=
  ⟨rfl,h.spills δ he,selector_terms ..,h.instance_public δ,
    fun _ hp => (ordered (h.cells δ he)).mem_iff.mp hp⟩

theorem Seated.weights (h : Seated v n a cs k l)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length) :
    Weights.check v l (binding v (schedule v a cs) l δ) = true := by
  obtain ⟨cl,hc,hs⟩ := chunked h.init
  rw [Weights.check,hc]
  exact decide_eq_true ⟨readable h.init,h.locations δ he,profile δ h.init hs⟩

#assert_axioms Seated.weights [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
