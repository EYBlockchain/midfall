import Midfall.Compiler.Coverage.Pcs.NativeCounts

/-! Exact native point-set check and refusal criterion for keys with only one site per slot. -/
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

def point (vk : Key) (j : Int) := vk.domain.rotateOmega 1 (.value j)

theorem at_one (vk : Key) (x : Opening) : NativeSchedule.openAt vk.domain 1 x =
    Scan.convert (point vk) (logical x) := by
  simp only [NativeSchedule.openAt,Scan.convert,logical,point,EvaluationDomain.rotateOmega]
  rfl

theorem same_trace (h : Initial vk n b cs) :
    NativeSchedule.schedule vk.domain 1 (openings vk b (permCount vk) cs.toList) =
      (order (schedule vk b cs)).map (Scan.convert (point vk)) := by
  rw [logical_order h,references,NativeSchedule.schedule,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · exact List.map_congr_left (fun a _ => at_one _ a)
  · simp [Scan.convert,point,EvaluationDomain.rotateOmega,Rotation.int,powVartime]

theorem native_width (h : Initial vk n b cs) :
    NativeSchedule.pointSetCount? vk =
      NativeSchedule.width? ((order (schedule vk b cs)).map (Scan.convert (point vk))) := by
  obtain ⟨cl,hc,he⟩ := native_chunks h
  rw [NativeSchedule.pointSetCount?,(blindCount_iff ..).mp h.dimensions.blind.1,hc]
  rw [← same_trace h,he]

theorem native_exact (h : Initial vk n b cs)
    (hs : Scan.Distinct ((references vk b cs).map Prod.snd) (point vk)) :
    NativeSchedule.pointSetCount? vk = some (needed (schedule vk b cs)) ↔
    ¬((references vk b cs).map Prod.fst).Nodup := by
  rw [native_width h,← logical_order h]
  rw [← logical_order h] at hs
  exact Scan.width_iff _ hs (form h)

theorem native_check (h : Initial vk n b cs)
    (hs : Scan.Distinct ((references vk b cs).map Prod.snd) (point vk))
    (hd : ¬((references vk b cs).map Prod.fst).Nodup) (pc : Nat) :
    let s := schedule vk b cs
    NativeSchedule.check vk (offsets s pc s.evals.length (needed s)) = true :=
  all_counts h _ ((native_exact h hs).mpr hd) pc

theorem single_width (h : Initial vk n b cs)
    (hd : ((references vk b cs).map Prod.fst).Nodup) : NativeSchedule.pointSetCount? vk = none := by
  rw [native_width h,logical_order h]
  unfold NativeSchedule.width?
  split
  · rfl
  next he =>
    exact (Scan.count_none.mp he ((Scan.repeat_slot (point vk)).mpr hd)).elim

end Pcs


#assert_axioms Pcs.at_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.same_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.native_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.native_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.native_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.single_width [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
