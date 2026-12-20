import Midfall.Compiler.Coverage.Pcs.Catalog

/-! The assignment pass populates every catalog entry at its declared slot. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
variable {α β : Type} {xs : List α} {ys : List β}
  {a : α} {b : β} {i n : Nat} {qs : List Query}
  {pts : List Int} {rs : List Row} {t : Index}
  {s : IntermediateSets} {c : CommitmentEntry}

/-- Successful writes into a table indexed without repetition. Each written
index has precisely its specified value. Unmentioned cells do not move. -/
theorem place (f : List β → α → Except Fault (List β)) (slot : α → Nat)
    (P : α → β → Prop) (xs : List α) (init : List β)
    (hn : (xs.map slot).Nodup)
    (step : ∀ x ∈ xs, slot x < init.length ∧ ∃ v, P x v ∧
      ∀ acc : List β, acc.length = init.length → f acc x = .ok (acc.set (slot x) v)) :
    ∃ out, xs.foldlM f init = .ok out ∧ out.length = init.length ∧
      (∀ x ∈ xs, ∃ v, P x v ∧ out[slot x]? = some v) ∧
      (∀ j, j ∉ xs.map slot → out[j]? = init[j]?) := by
  induction xs generalizing init with
  | nil => exact ⟨init,rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    obtain ⟨h,v,hv,hf⟩ := step x List.mem_cons_self
    have hl : (init.set (slot x) v).length = init.length := List.length_set ..
    obtain ⟨out,ho,ho',hall,hrest⟩ := ih (init.set (slot x) v) hn.2 (by
      rw [hl]
      exact fun y hy => step y (List.mem_cons_of_mem _ hy))
    refine ⟨out,?_,ho'.trans hl,?_,?_⟩
    · rw [List.foldlM_cons,hf _ rfl]
      exact ho
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · refine ⟨v,hv,?_⟩
        rw [hrest _ hn.1]
        simp [h]
      · exact hall y hy
    · intro j hj
      simp only [List.map_cons,List.mem_cons,not_or] at hj
      rw [hrest _ hj.2,List.getElem?_set_ne (Ne.symm hj.1)]

def Retrieval (pts : List Int) (ix : List Nat) (ps : List Int) : Prop :=
  List.Forall₂ (fun i x => pts[i]? = some x) ix ps

theorem corresponding (h : Good pts.length t) (hc : Catalog t) :
    ∃ ps, t.foldlM (putSet pts) (List.replicate t.length []) = .ok ps ∧
      ps.length = t.length ∧ ∀ p ∈ t, ∃ rot, Retrieval pts p.1 rot ∧ ps[p.2]? = some rot := by
  let init := List.replicate t.length ([] : List Int)
  have hl : init.length = t.length := List.length_replicate ..
  suffices ∃ ps, t.foldlM (putSet pts) init = .ok ps ∧ ps.length = init.length ∧
      (∀ p ∈ t, ∃ rot, Retrieval pts p.1 rot ∧ ps[p.2]? = some rot) ∧
      (∀ j, j ∉ t.map Prod.snd → ps[j]? = init[j]?) by
    obtain ⟨ps,hp,he,hr,_⟩ := this
    exact ⟨ps,hp,he.trans hl,hr⟩
  refine place _ Prod.snd (fun p rot => Retrieval pts p.1 rot) t init hc.second ?_
  rintro ⟨ix,j⟩ hk
  obtain ⟨hj,hi⟩ := h.ok _ hk
  have steps (i : Nat) (hix : i ∈ ix) :
      ∃ r, listGetMut pts i "proofs/solidity-verifier/src/lowering/kzg/mod.rs:502" = .ok r :=
    ⟨_,listGetMut_eq_ok _ _ _ (hi i hix)⟩
  obtain ⟨rs',hr,hr'⟩ := traverse steps
  refine ⟨hl.symm ▸ hj,rs',?_,?_⟩
  · apply (mapped_pairs hr).imp
    intro i x hx
    unfold listGetMut at hx
    cases he : pts[i]? with
    | none => simp [he] at hx
    | some y => simp [he] at hx; exact congrArg some hx
  · intro acc ha
    simp only [putSet]
    exact consume hr (put _ _ _ _ ((ha.trans hl).symm ▸ hj))

end Pcs


#assert_axioms Pcs.place [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.corresponding [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
