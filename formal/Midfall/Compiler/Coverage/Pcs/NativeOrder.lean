import Midfall.Compiler.Coverage.Pcs.OpenRefs

/-! Correspondence with the full native query sequence, including its synthetic last commitment. -/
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

theorem across {α β : Type} (as : Array α) (g : α → List β) :
    ((List.range as.size).zip as.toList).flatMap (fun p => g p.2) = as.toList.flatMap g := by
  rw [← List.flatMap_map Prod.snd g,List.map_snd_zip (by simp)]

theorem of_advice (vk : Key) (b : Nat) (cs : Array Nat) :
    let s := schedule vk b cs
    (s.adviceQ.map PcsQuerySource.advice).map (ref s) = (adviceSlots vk.cs).map logical := by
  intro s
  let f := fun q : Column × Rotation => [(CommitSlot.advice 0 q.1.index, q.2)]
  have hx : adviceSlots vk.cs = vk.cs.adviceQueries.toList.flatMap f := across _ f
  rw [hx,show f = (fun q => [(CommitSlot.advice 0 q.1.index,q.2)]) from rfl,flat_single]
  simp only [s,schedule,List.map_map]
  rfl

theorem of_inst (vk : Key) (b : Nat) (cs : Array Nat) :
    let s := schedule vk b cs
    (s.committed.map PcsQuerySource.committedInstance).map (ref s) = (instanceSlots vk.cs).map logical := by
  intro s
  let f := fun q : Column × Rotation =>
    if q.1.index < 1 then [(CommitSlot.instance_ 0 q.1.index,q.2)] else []
  have hx : instanceSlots vk.cs = vk.cs.instanceQueries.toList.flatMap f := across _ f
  rw [hx]
  simp only [s,committed,schedule,List.filter_map,List.map_map,Function.comp_def,
    Coverage.site,QueryKey.new,ref]
  induction vk.cs.instanceQueries.toList with
  | nil => rfl
  | cons q qs ih =>
    by_cases hk : q.1.index < 1
    · simp only [List.filter_cons,decide_eq_true_eq,hk,ite_true,List.map_cons,
        List.flatMap_cons,f,List.cons_append,List.nil_append,ih]
      rfl
    · simp only [List.filter_cons,decide_eq_true_eq,hk,ite_false,List.flatMap_cons,
        f,List.nil_append,ih]

theorem of_fixed (h : Initial vk n b cs) :
    let s := schedule vk b cs
    (s.ordinary.map PcsQuerySource.fixed).map (ref s) = (fixedSlots vk.cs).map logical := by
  intro s
  let g := fun q : Column × Rotation => !vk.cs.hasSimpleSelectorCol q.1.index
  have he : s.ordinary = (vk.cs.fixedQueries.toList.filter g).map Coverage.site := by
    rw [ordinary]
    change ((vk.cs.fixedQueries.toList.map _).filter _) = _
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x hx
    have hb := (h.key.queries.fixed _ hx).2.1
    simp [s,schedule,Coverage.site,QueryKey.new,g,hb]
  have hi : ((List.range vk.cs.fixedQueries.size).zip vk.cs.fixedQueries.toList).map Prod.snd =
      vk.cs.fixedQueries.toList := List.map_snd_zip (by simp)
  rw [he,← hi,List.filter_map,fixedSlots]
  simp only [List.map_map]
  rfl

def references (vk : Key) (b : Nat) (cs : Array Nat) : List Ref :=
  (openings vk b (permCount vk) cs.toList).map logical ++ [(none,0)]

theorem logical_order (h : Initial vk n b cs) : order (schedule vk b cs) = references vk b cs := by
  have hp := of_perm (schedule vk b cs) (b := b) (times h.dimensions.blind.2).symm
  rw [count_perm h] at hp
  have hs := of_sigma (form h)
  have hz : (schedule vk b cs).columns.length = vk.permutation.commitments.size := by
    rw [h.key.domain.wf.permutationCommitmentsMatch]; exact Array.length_toList
  rw [hz] at hs
  simp only [order,ZData.permuted,leading,trailing,List.map_append,of_advice,of_inst,count_perm h,hp,of_lookups,
    of_trash,of_fixed h,hs,references,openings,List.append_assoc,List.map_singleton]
  rfl

end Pcs


#assert_axioms Pcs.across [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_inst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.logical_order [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
