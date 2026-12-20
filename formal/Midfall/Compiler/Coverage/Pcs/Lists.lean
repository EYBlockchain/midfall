import Midfall.Compiler.Coverage.Stable
import Midfall.LoweringV3.KzgQueryMap

/-! Totality tools for the PCS construction with exact failure semantics. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

variable {A B : Type} {P : B → Prop} {xs : List A} {n : Nat}

theorem put (xs : List A) (i : Nat) (x : A) (site : String) (hi : i < xs.length) :
    listSetMut xs i x site = .ok (xs.set i x) := by
  rw [listSetMut_eq_ok _ _ _ _ hi,List.set_eq_take_append_cons_drop,ite_eq_left hi,
    List.append_assoc]
  rfl

theorem read {x : A} (h : xs[n]? = some x) (site : String) : listGetMut xs n site = .ok x := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact listGetMut_eq_ok _ _ _ hi

theorem find [BEq A] [LawfulBEq A] {x : A} (h : x ∈ xs) :
    ∃ i, i < xs.length ∧ (xs.findIdx? fun a => a == x) = some i := by
  have ex : ∃ a ∈ xs, (a == x) = true := ⟨x,h,by simp⟩
  exact ⟨_,List.findIdx_lt_length_of_exists ex,List.findIdx?_eq_some_of_exists ex⟩

theorem at_index [BEq A] [LawfulBEq A] {i : Nat} (hn : xs.Nodup) (hi : i < xs.length) :
    (xs.findIdx? (fun a => a == xs[i])) = some i := by
  apply List.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨hi,by simp,?_⟩
  intro j hj he
  exact (Nat.ne_of_lt hj) ((List.Nodup.getElem_inj_iff hn).mp (eq_of_beq he))

theorem each {g : A → Except Fault B}
    (ok : ∀ x ∈ xs, ∃ y, g x = .ok y ∧ P y) :
    ∃ ys, xs.mapM g = .ok ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, P y := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,hg,hp⟩ := ok x List.mem_cons_self
    obtain ⟨ys,hs,hl,hy⟩ := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    refine ⟨y::ys,?_,by simp [hl],?_⟩
    · rw [List.mapM_cons,hg,hs]; rfl
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact hp
      · exact hy b h

theorem traverse {g : A → Except Fault B}
    (ok : ∀ x ∈ xs, ∃ y, g x = .ok y) :
    ∃ ys, xs.mapM g = .ok ys ∧ ys.length = xs.length := by
  obtain ⟨a,h,l,_⟩ := each (g := g) (P := fun _ => True)
    (xs := xs) (fun x hx => let ⟨y,hy⟩ := ok x hx; ⟨y,hy,trivial⟩)
  exact ⟨a,h,l⟩

theorem fold {g : B → A → Except Fault B} {init : B}
    (ok : ∀ acc x, P acc → x ∈ xs → ∃ next, g acc x = .ok next ∧ P next)
    (h : P init) : ∃ out, xs.foldlM g init = .ok out ∧ P out := by
  induction xs generalizing init with
  | nil => exact ⟨init,rfl,h⟩
  | cons x xs ih =>
    obtain ⟨y,he,hp⟩ := ok init x h List.mem_cons_self
    obtain ⟨out,ho,hout⟩ := ih
      (fun a x h hx => ok a x h (List.mem_cons_of_mem _ hx)) hp
    rw [List.foldlM_cons,he]
    exact ⟨out,ho,hout⟩

theorem consume {e : Except Fault A} {v : A} {g : A → Except Fault B} {out : B}
    (he : e = .ok v) (hg : g v = .ok out) : (e >>= g) = .ok out := by rw [he]; exact hg

end Pcs


#assert_axioms Pcs.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.find [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.at_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.each [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.traverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.consume [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
