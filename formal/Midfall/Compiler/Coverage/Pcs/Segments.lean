import Midfall.Compiler.Coverage.Pcs.Facts

/-! Disjoint structured segments in the logical opening schedule. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}


theorem rows_nd {α β : Type} {xs : List α} (g : α → List β)
    (a : α → Nat) (b : β → Nat) (h : (xs.map a).Nodup)
    (hu : ∀ i ∈ xs, (g i).Nodup) (hh : ∀ i ∈ xs, ∀ p ∈ g i, b p = a i) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.forall_mem_cons] at hu hh
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hu.1,ih h.2 hu.2 hh.2,?_⟩
    intro p hp q hq he
    obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
    subst q
    exact h.1 (List.mem_map.mpr ⟨i,hi,(hh.2 i hi p hq).symm.trans (hh.1 p hp)⟩)

abbrev Ref := Slot × Int

def band : Ref → Nat
  | (some (.advice ..),_) => 0
  | (some (.instance_ ..),_) => 1
  | (some (.permProduct ..),_) => 2
  | (some (.lookupM ..),_) | (some (.lookupAcc ..),_) | (some (.lookupHelper ..),_) => 3
  | (some (.trash ..),_) => 4
  | (some (.fixed ..),_) => 5
  | (some (.sigma ..),_) => 6
  | (none,_) => 7
  | _ => 8

def serial : Ref → Nat
  | (some (.permProduct _ i),_) | (some (.lookupM _ i),_) |
    (some (.lookupAcc _ i),_) | (some (.lookupHelper _ i _),_) => i
  | _ => 0

structure Uniform (k : Nat) (xs : List Ref) : Prop where
  nd : xs.Nodup
  sort : ∀ a ∈ xs, band a = k

structure Banded (k : Nat) (xs : List Ref) : Prop where
  nd : xs.Nodup
  before : ∀ a ∈ xs, band a < k

theorem Banded.more {k : Nat} {xs ys : List Ref} (h : Banded k xs) (g : Uniform k ys) :
    Banded (k+1) (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨h.nd,g.nd,?_⟩,?_⟩
  · rintro a ha b hb rfl
    exact (Nat.ne_of_lt (h.before _ ha)) (g.sort _ hb)
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact Nat.lt_succ_of_lt (h.before _ ha)
    · rw [g.sort _ ha]; omega

theorem Uniform.start {xs : List Ref} (h : Uniform 0 xs) : Banded 1 xs :=
  ⟨h.nd,fun _ ha => (h.sort _ ha).le.trans_lt (Nat.lt_succ_self _)⟩

theorem z_uniform (h : Form s) :
    Uniform 2 (((List.range s.sets).map s.zSources).flatten.map (ref s)) := by
  rw [← List.flatMap_def,List.map_flatMap]
  constructor
  · refine rows_nd _ id serial (by simp [List.nodup_range]) ?_ ?_
    · intro i _
      unfold zSources
      split <;> simp [ref]
      have := h.negative
      omega
    · intro i _ p hp
      unfold zSources at hp
      split at hp <;> simp [ref] at hp <;> rcases hp with (rfl|rfl|rfl) <;> rfl
  · intro p hp
    obtain ⟨i,_,hp⟩ := List.mem_flatMap.mp hp
    unfold zSources at hp
    split at hp <;> simp [ref] at hp <;> rcases hp with (rfl|rfl|rfl) <;> rfl

theorem l_uniform (s : Streams) :
    Uniform 3 ((s.indexed.map lSources).flatten.map (ref s)) := by
  rw [← List.flatMap_def,List.map_flatMap]
  constructor
  · refine rows_nd _ Prod.fst serial (by rw [indexed_fst]; exact List.nodup_range) ?_ ?_
    · rintro ⟨i,j⟩ _
      simp [lSources,ref,List.nodup_append,Function.comp_def]
      apply List.Nodup.map_on _ List.nodup_range
      intro x _ y _
      simp
    · rintro ⟨i,j⟩ _ p hp
      simp [lSources,ref,Function.comp_def] at hp
      rcases hp with rfl|⟨k,_,rfl⟩|rfl|rfl <;> rfl
  · intro p hp
    obtain ⟨⟨i,j⟩,_,hp⟩ := List.mem_flatMap.mp hp
    simp [lSources,ref,Function.comp_def] at hp
    rcases hp with rfl|⟨k,_,rfl⟩|rfl|rfl <;> rfl

end Pcs


#assert_axioms Pcs.rows_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Banded.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Uniform.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.z_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.l_uniform [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
