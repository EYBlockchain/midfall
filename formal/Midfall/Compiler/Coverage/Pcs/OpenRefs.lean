import Midfall.Compiler.Coverage.Pcs.Separation

/-! Logical openings for every permutation, lookup, trash and sigma column. -/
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

def logical (a : Opening) : Ref := (some a.1,a.2.int)

theorem times (h : b < 2^31) :
    Permutation.negI32 (Permutation.asI32 (b+1)) = -((b:Int) + 1) := by
  unfold Permutation.negI32 Permutation.asI32 Permutation.wrapI32
  dsimp only
  rw [show Int.ofNat (b+1) = (b:Int)+1 from rfl]
  split_ifs <;> omega

theorem count_perm (h : Initial vk n b cs) :
    (schedule vk b cs).sets = permCount vk := by
  have hd := h.dimensions.degree.1
  simp only [schedule,permCount,Permutation.numChunksOf,Array.length_toList]
  split
  next he =>
    have hs : vk.cs.permutation.columns.size = 0 := by
      simpa using congrArg List.length (List.isEmpty_iff.mp he)
    rw [hs,divCeil,Nat.zero_add,Nat.div_eq_of_lt (by omega)]
  next => rfl

theorem no_extra {xs : List Nat} (h : ∀ i ∈ xs, i+1 ≠ s.sets) :
    xs.flatMap (extra s) = xs.map (fun i => .permutationZ i .last) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,extra,ite_eq_left (bne_iff_ne.mpr h.1),ih h.2]
    rfl

theorem last_block (s : Streams) :
    ((List.range s.sets).flatMap (extra s)).reverse =
    ((List.range s.sets).reverse.drop 1).map (fun i => PcsQuerySource.permutationZ i .last) := by
  cases he : s.sets with
  | zero => rfl
  | succ k =>
    have hl : ∀ i ∈ List.range k, i+1 ≠ s.sets := by
      intro i hi
      have := List.mem_range.mp hi
      omega
    rw [List.range_succ,List.flatMap_append,no_extra hl]
    simp [extra,he]

theorem flat_single {α β : Type} (xs : List α) (g : α → β) :
    (xs.flatMap fun x => [g x]) = xs.map g := by
  induction xs <;> simp_all

theorem of_perm (s : Streams) (h : s.rotation = Permutation.negI32 (Permutation.asI32 (b+1))) :
    (swept s (List.range s.sets)).map (ref s) = (permSlots s.sets b).map logical := by
  rw [swept,last_block,permSlots,List.map_append,List.map_append]
  apply congrArg₂ List.append
  · simp [List.map_flatMap,pair,logical,ref,Rotation.int]
  · rw [flat_single]
    simp [List.map_map,Function.comp_def,logical,ref,Rotation.int,h]

theorem of_lookups (s : Streams) :
    (s.indexed.map lSources).flatten.map (ref s) = (lookupSlots s.chunks).map logical := by
  rw [← List.flatMap_def,lookupSlots]
  simp [indexed,List.map_flatMap,lSources,lookupRow,List.map_map,Function.comp_def,logical,ref,
    Rotation.int]

theorem of_trash (s : Streams) :
    ((List.range s.trash).map PcsQuerySource.trash).map (ref s) = (trashSlots s.trash).map logical := by
  rw [trashSlots,flat_single,List.map_map,List.map_map]
  rfl

theorem of_sigma (h : Form s) :
    (s.columns.map PcsQuerySource.permutationCommon).map (ref s) = (sigmaSlots s.columns.length).map logical := by
  rw [sigmaSlots,List.map_map,List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  simp only [Function.comp_def,ref,logical,Rotation.int,h.permutation.idxOf_getElem]

end Pcs


#assert_axioms Pcs.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.count_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.no_extra [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.last_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.flat_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_lookups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.of_sigma [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
