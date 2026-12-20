import Midfall.Compiler.Coverage.Pcs.Pairs

/-! Every point set receives a unique number and a usable lookup. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

open Midfall.LoweringV3 (span_fst_append_snd btreeMapEntryOrInsert_of_mem)

structure Catalog (t : Index) : Prop where
  primary : (t.map Prod.fst).Nodup
  number : (t.map Prod.snd).Perm (List.range t.length)

variable {t : Index} {p : List Nat × Nat} {k : Nat}

theorem Catalog.insert (h : Catalog t) (xs : List Nat) :
    Catalog (btreeMapEntryOrInsert t xs) := by
  cases he : t.any fun e => e.1 == xs with
  | true => rwa [btreeMapEntryOrInsert_of_mem _ _ he]
  | false =>
    let a := (xs,t.length)
    have hp : (btreeMapEntryOrInsert t xs).Perm (a :: t) := by
      let f (u : List Nat × Nat) := natListCmp u.1 xs == .lt
      have hm : ((t.span f).1 ++ a :: (t.span f).2).Perm (a :: t) := by
        convert (List.perm_middle (l₁ := (t.span f).1) (l₂ := (t.span f).2) (a := a)) using 1
        rw [span_fst_append_snd]
      unfold btreeMapEntryOrInsert
      change (if t.any (fun u => u.1 == xs) then t else (t.span f).1 ++ a :: (t.span f).2).Perm _
      rw [he]
      exact hm
    constructor
    · apply (hp.map Prod.fst).nodup_iff.mpr
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,h.primary⟩
      intro hm
      obtain ⟨u,hu,hx⟩ := List.mem_map.mp hm
      have hx' : u.1 = xs := hx
      have ht : (t.any fun e => e.1 == xs) = true := List.any_eq_true.mpr
        ⟨u,hu,by simp [hx']⟩
      rw [he] at ht
      contradiction
    · rw [hp.length_eq,List.length_cons,List.range_succ]
      refine (hp.map Prod.snd).trans ?_
      rw [List.map_cons]
      refine (h.number.cons _).trans ?_
      change ([t.length] ++ List.range t.length).Perm _
      exact List.perm_append_comm

theorem Catalog.built (h : Catalog t) (rs : List Row) : Catalog (build rs t) := by
  induction rs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (h.insert (key x))

theorem catalog (rs : List Row) : Catalog (build rs) :=
  Catalog.built (t := []) ⟨by simp,by simp⟩ rs

theorem Catalog.one (h : Catalog t) (hp : p ∈ t) : btreeMapGet t p.1 = some p.2 := by
  change (t.find? fun x => x.1 == p.1).map Prod.snd = _
  cases he : t.find? fun x => x.1 == p.1 with
  | none => exact (List.find?_eq_none.mp he _ hp (by simp)).elim
  | some u =>
    have hu := List.mem_of_find?_eq_some he
    have he' := List.find?_some he
    have e : u.1 = p.1 := eq_of_beq he'
    cases injective_on h.primary hu hp e
    rfl

theorem Catalog.second (h : Catalog t) : (t.map Prod.snd).Nodup :=
  h.number.nodup_iff.mpr List.nodup_range

theorem Catalog.all (h : Catalog t) (hk : k < t.length) : ∃ a, (a,k) ∈ t := by
  obtain ⟨⟨a,i⟩,ha,rfl⟩ := List.mem_map.mp (h.number.mem_iff.mpr (List.mem_range.mpr hk))
  exact ⟨a,ha⟩

end Pcs


#assert_axioms Pcs.Catalog.insert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Catalog.built [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.catalog [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Catalog.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Catalog.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Catalog.all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
