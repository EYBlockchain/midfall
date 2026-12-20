import Midfall.Compiler.Coverage.Pcs.Align

/-! Set insertion bounds and lookup totality for KZG opening sets. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

open Midfall.LoweringV3 (btreeMapEntryOrInsert_length_of_not_mem btreeMapEntryOrInsert_of_mem
  btreeMapEntryOrInsert_any_of_not_mem)

abbrev Index := List (List Nat × Nat)
def key (r : Row) : List Nat := btreeSetFromList natCmp r.2.1
def build (rs : List Row) (ini : Index := []) : Index :=
  rs.foldl (fun m r => btreeMapEntryOrInsert m (key r)) ini

structure Good (n : Nat) (t : Index) : Prop where
  ok : ∀ p ∈ t, p.2 < t.length ∧ ∀ i ∈ p.1, i < n

variable {n : Nat} {t : Index}

theorem Good.get (h : Good n t) {xs : List Nat} (hx : xs ∈ t.map Prod.fst) :
    ∃ i, btreeMapGet t xs = some i ∧ i < t.length := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  change ∃ i, (t.find? fun q => q.1 == p.1).map Prod.snd = some i ∧ _
  cases hs : t.find? fun q => q.1 == p.1 with
  | none => exact (List.find?_eq_none.mp hs _ hp (by simp)).elim
  | some q => exact ⟨_,rfl,(h.ok _ (List.mem_of_find?_eq_some hs)).1⟩

theorem insert_ok (h : Good n t) (xs : List Nat) (hxs : ∀ i ∈ xs, i < n) :
    let t' := btreeMapEntryOrInsert t xs
    Good n t' ∧ t'.length ≤ t.length + 1 ∧
      ∀ z, z ∈ t'.map Prod.fst ↔ z = xs ∨ z ∈ t.map Prod.fst := by
  dsimp only
  cases hb : t.any fun q => q.1 == xs with
  | true =>
    rw [btreeMapEntryOrInsert_of_mem _ _ hb]
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp hb
    have hm : xs ∈ t.map Prod.fst := List.mem_map.mpr ⟨p,hp,eq_of_beq he⟩
    exact ⟨h, Nat.le_succ _,fun z => ⟨.inr,fun x => x.elim (fun h => h ▸ hm) id⟩⟩
  | false =>
    have hl := btreeMapEntryOrInsert_length_of_not_mem _ _ hb
    have hm (p : List Nat × Nat) :
        p ∈ btreeMapEntryOrInsert t xs ↔ p ∈ t ∨ p = (xs,t.length) := by
      have hz := btreeMapEntryOrInsert_any_of_not_mem _ _ hb (fun q => p == q)
      simpa [List.any_eq_true] using congrArg (· = true) hz
    refine ⟨⟨?_⟩,hl.le,?_⟩
    · intro p hp
      rw [hl]
      rcases (hm p).mp hp with hp|rfl
      · exact ⟨Nat.lt_succ_of_lt (h.ok p hp).1,(h.ok p hp).2⟩
      · exact ⟨Nat.lt_succ_self _,hxs⟩
    · intro z
      rw [List.mem_map,List.mem_map]
      constructor
      · rintro ⟨p,hp,rfl⟩
        rcases (hm p).mp hp with hp|rfl
        · exact .inr ⟨_,hp,rfl⟩
        · exact .inl rfl
      · rintro (rfl|⟨p,hp,rfl⟩)
        · exact ⟨_,(hm _).mpr (.inr rfl),rfl⟩
        · exact ⟨_,(hm _).mpr (.inl hp),rfl⟩

theorem table (rs : List Row) (h : Good n t)
    (hm : ∀ r ∈ rs, ∀ i ∈ r.2.1, i < n) :
    Good n (build rs t) ∧ (build rs t).length ≤ t.length + rs.length ∧
      ∀ z, z ∈ (build rs t).map Prod.fst ↔ z ∈ rs.map key ∨ z ∈ t.map Prod.fst := by
  induction rs generalizing t with
  | nil => exact ⟨h,le_rfl,by simp [build]⟩
  | cons r rs ih =>
    obtain ⟨ht,hl,hk⟩ := insert_ok h (key r)
      (fun i hi => hm r List.mem_cons_self i ((tree_mem _ _).mp hi))
    obtain ⟨hu,hs,he⟩ := ih ht (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    refine ⟨hu,hs.trans (by simp; omega),?_⟩
    intro z
    rw [List.map_cons,List.mem_cons]
    exact (he z).trans (by rw [hk z]; tauto)

end Pcs


#assert_axioms Pcs.Good.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.insert_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.table [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
