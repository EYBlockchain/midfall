import Midfall.Compiler.Coverage.Pcs.NativeOrder

/-! All proof counts except the point-set width follow from the native key. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}


open NativeSchedule (Opening adviceSlots instanceSlots permSlots lookupRow lookupSlots trashSlots
  fixedSlots sigmaSlots openings permCount evalCount)

open Midfall.Assumptions (r)
open Midfall.LoweringV3 (chunkedOf lookupEvalCount lookupCommitReadCount adviceReadCount
  readAlgebraQuotientCount parseTraceReadCount protocol_parseCounts adviceReadCount_eq_phaseSize)
open WirePlan (offsets)

theorem native_chunks (h : Initial vk n b cs) :
    ∃ cl, chunkedOf vk.csDegree vk.cs.lookups.toList = some cl ∧
      cs.toList = cl.map LogupChunkedArgument.numChunks :=
  (protocol_parseCounts vk h.key.domain.wf h.protocol).2.1

theorem plus_sum {α : Type} (xs : List α) (f : α → Nat) (n : Nat) :
    (xs.map (fun x => f x + n)).sum = (xs.map f).sum + n * (xs.map f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]; omega

theorem chunk_counts (h : Initial vk n b cs) :
    lookupCommitReadCount vk.csDegree vk.cs.lookups.toList = cs.toList.sum + cs.toList.length ∧
    lookupEvalCount vk.csDegree vk.cs.lookups.toList = cs.toList.sum + 3*cs.toList.length := by
  obtain ⟨cl,hc,he⟩ := native_chunks h
  simp only [lookupCommitReadCount,lookupEvalCount,hc,Option.getD_some,he]
  exact ⟨by simpa only [one_mul] using plus_sum cl LogupChunkedArgument.numChunks 1,plus_sum ..⟩

theorem native_prefix (h : Initial vk n b cs) :
    parseTraceReadCount vk + readAlgebraQuotientCount Features.solidity vk =
      (schedule vk b cs).commitments.length := by
  have hq := (protocol_parseCounts vk h.key.domain.wf h.protocol).2.2.2.2.1
  have hc := h.key.domain.wf.advicePhaseTotal
  rw [parseTraceReadCount,adviceReadCount_eq_phaseSize vk hc,hc,
    (chunk_counts h).1,← hq,Streams.length_commitments,count_perm h]
  simp only [schedule,plan,permCount,Array.length_toList,h.length]

theorem native_scalars (h : Initial vk n b cs) :
    evalCount vk = (schedule vk b cs).evals.length := by
  have hi : (vk.cs.instanceQueries.toList.filter (fun q => q.1.index < 1)).length =
      (schedule vk b cs).committed.length := by
    simp only [committed,schedule,List.filter_map,List.length_map]; rfl
  rw [evalCount,hi,(chunk_counts h).2,length_evals,h.key.ordinary,count_perm h,
    h.key.domain.wf.permutationCommitmentsMatch]
  have hz (n : Nat) : zCount n = 3*n-1 := by cases n <;> rfl
  simp only [hz,schedule,List.length_map,Array.length_toList]

theorem before (s : Streams) (pc e k : Nat) :
    (RepackedProofLayoutPlan.fromProofLayout (offsets s pc e k)).prefixG1Count =
      s.commitments.length := by
  have he := WirePlan.total_g1 s pc e k
  change (offsets s pc e k).commitmentG1Count + 2 = _ at he
  exact (Midfall.Lowering.sum_commitmentReadGroups _).trans (Nat.add_right_cancel he)

theorem all_counts (h : Initial vk n b cs) (k : Nat)
    (hw : NativeSchedule.pointSetCount? vk = some k) (pc : Nat) :
    let s := schedule vk b cs
    NativeSchedule.check vk (offsets s pc s.evals.length k) = true := by
  intro s
  apply (NativeSchedule.check_iff ..).mpr
  exact ⟨(native_prefix h).trans (before s _ _ _).symm,native_scalars h,hw⟩

end Pcs


#assert_axioms Pcs.native_chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.plus_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.chunk_counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.native_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.native_scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.before [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.all_counts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
