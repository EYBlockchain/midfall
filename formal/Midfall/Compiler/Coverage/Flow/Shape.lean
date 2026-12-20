import Midfall.Compiler.Coverage.Flow.Draws
import Midfall.Compiler.Coverage.Flow.Safety
import Midfall.Compiler.Coverage.Flow.Addresses
import Midfall.Compiler.Coverage.Metadata
import Midfall.Compiler.Decider.Assemble

/-! Connect the verifier and planner dimensions to the numerical parser schedule. -/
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

open NativeSchedule (permCount evalCount)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open PlanNew (pn)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n a k : Nat} {cs : Array Nat} {l : Vm.Plan} {z : Site}

def ofInput (vk : Key) (n a : Nat) (cs : Array Nat) (k bytes : Nat) : Site :=
  ⟨schedule vk a cs, abiVerifyProofProofCptr,k,n,bytes⟩

def flowFuel (_ : Key) (n : Nat) := n + 36000

theorem sizes_of (h : Initial vk n a cs) : Parser.lookupSizes vk = cs.toList := by
  have hm := h.mapped
  rw [Coverage.chunks] at hm
  have he (l : LogupBatchedArgument (Fr r)) :
      (do let c ← l.chunkByDegree vk.csDegree; Except.ok c.numChunks) =
        (l.chunkByDegree vk.csDegree).map LogupChunkedArgument.numChunks := by
    cases l.chunkByDegree vk.csDegree <;> rfl
  simp only [he] at hm
  obtain ⟨cl,hc,hsize⟩ := LoweringV3.mapExceptArray_chunk _ _ hm
  rw [Parser.lookupSizes,Parser.chunks,hc,Option.getD_some,hsize]

theorem sets_eq (vk : Key) (a : Nat) (cs : Array Nat) :
    permCount vk = (schedule vk a cs).sets := by
  simp only [permCount,Permutation.numChunksOf,schedule,LoweringV3.if_list_isEmpty_divCeil]
  rw [Array.length_toList]

structure Shape (vk : Key) (z : Site) : Prop where
  adv : vk.cs.numAdviceColumns = z.s.adv
  lookups : vk.cs.lookups.size = z.s.chunks.length
  perm : permCount vk = z.s.sets
  groups : Parser.lookupSizes vk = z.s.chunks
  trash : vk.cs.trashcans.size = z.s.trash
  quotient : readAlgebraQuotientCount Features.solidity vk = z.s.quotient
  evals : evalCount vk = z.s.evals.length
  committed : LoweringV3.parseTraceReadCount vk +
    readAlgebraQuotientCount Features.solidity vk = z.s.commitments.length

theorem shape_of (h : Initial vk n a cs)
    {len : Nat} (hc : NativeSchedule.check vk (ofInput vk n a cs k len).offsets = true) :
    Shape vk (ofInput vk n a cs k len) := by
  obtain ⟨hh,he,_⟩ := (NativeSchedule.check_iff ..).mp hc
  rw [Site.prefix_eq] at hh
  refine ⟨rfl,?_,sets_eq vk a cs,sizes_of h,rfl,h.key.domain.wf.domainConsistent.2,he,hh⟩
  exact h.length.symm.trans Array.length_toList.symm

theorem fits_of (h : Initial vk n a cs) {len : Nat} (hk : k ≤ 2000) (hl : len < 2^200) :
    (ofInput vk n a cs k len).Fits := by
  have ht := h.top_bound hk
  have hi := h.key.instances
  have hp := h.commitments
  have he := h.evals
  constructor
  · simp only [Site.stop,Site.q,Site.afterEval,Site.afterCom,ofInput,cap,
      show abiVerifyProofProofCptr = 100 from rfl]
    omega
  · simp only [Site.edge,Site.a,Site.evals,Site.t,Site.v,ofInput,alignUp,cap]
    omega

theorem fuel_of (h : Initial vk n a cs) (len : Nat) (hk : k ≤ 2000) :
    (ofInput vk n a cs k len).cost ≤ flowFuel vk n := by
  have hp := h.commitments
  have he := h.evals
  simp only [Site.cost,ofInput,flowFuel]
  omega

#assert_axioms shape_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms fits_of [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
