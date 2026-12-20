import Midfall.Compiler.Coverage.Pcs.Packing

/-! The sorted point sets retain exactly the first occurrence of every PCS query commitment. -/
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


attribute [local instance] ecTest ecLaw

theorem along {γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (h : List.Forall₂ R xs ys) (he : ∀ a b, R a b → f a = g b) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hv _ ih => rw [List.map_cons,List.map_cons,he _ _ hv,ih]

theorem comm_entry {u : Row} (ok : entry t u = .ok c) : c.comm = u.1 := by
  obtain ⟨p,is,vs⟩ := u
  rw [entry] at ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  cases ok
  rfl

theorem comm_update {u : CommitmentEntry} {m : List Nat}
    (ok : update m u = .ok c) : c.comm = u.comm := by
  rw [update] at ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  cases ok
  rfl

theorem comm_impl (h : Unique qs) (ok : constructIntermediateSetsImpl qs = .ok s) :
    s.commitments.map CommitmentEntry.comm = firsts (keys qs) := by
  rw [impl,first_pass h] at ok
  change assemble _ = _ at ok
  rw [assemble] at ok
  obtain ⟨cs,hc,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  cases ok
  change (rows qs).mapM (entry _) = .ok cs at hc
  have he := along (f := Prod.fst) (g := CommitmentEntry.comm)
    (mapped_pairs hc) (fun _ _ h => (comm_entry h).symm)
  rw [rows,List.map_map] at he
  exact he.symm.trans (List.map_id _)

theorem comm_sort {out : IntermediateSets} (ok : sortSets s = .ok out) :
    out.commitments.map CommitmentEntry.comm = s.commitments.map CommitmentEntry.comm := by
  rw [sortSets] at ok
  obtain ⟨m,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨cs,hc,ok⟩ := Certified.cert_except_bind_ok ok
  cases ok
  change s.commitments.mapM (update m) = .ok cs at hc
  exact along (f := CommitmentEntry.comm) (g := CommitmentEntry.comm)
    (mapped_pairs hc) (fun _ _ h => (comm_update h).symm) |>.symm

theorem comm_sets {m : ConstraintSystemMeta} {d : Data} (h : Unique qs)
    (hq : queries m d = .ok qs) (hd : d.dummyEvalWords = [])
    (ok : intermediateSets m d = .ok s) :
    s.commitments.map CommitmentEntry.comm = firsts (keys qs) := by
  obtain ⟨z,hz,hi⟩ := indexed h
  obtain ⟨w,hw,_⟩ := hi.sorted
  have he : intermediateSets m d = .ok w := by
    simp only [intermediateSets,hq,hd,List.isEmpty_nil,↓reduceIte]
    exact consume (v := qs) rfl (consume (v := qs) rfl (consume hz hw))
  cases Except.ok.inj (he.symm.trans ok)
  exact (comm_sort hw).trans (comm_impl h hz)

end Pcs


#assert_axioms Pcs.along [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.comm_entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.comm_update [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.comm_impl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.comm_sort [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.comm_sets [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
