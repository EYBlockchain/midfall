import Midfall.Compiler.Coverage.Pcs.Guard

/-! Discharge of the original generator's upstream assertion and identity filter. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {is : List Nat}


variable {d : Data}

theorem mapped {α β : Type} {xs : List α} {f : α → β} {g : α → Except Fault β}
    (h : ∀ x ∈ xs, g x = .ok (f x)) : xs.mapM g = .ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.mapM_cons,h.1,ih h.2]; rfl

def Resolved (s : Streams) (d : Data) (f : PcsQuerySource → Query) : Prop :=
  ∀ a ∈ s.pcs, queryFromPlan a s.metadata d = .ok (f a)

def Proper (s : Streams) (f : PcsQuerySource → Query) : Prop :=
  ∀ a ∈ s.pcs, (f a).comm = g1Identity → isCommittedInstanceSource a = true

theorem checked (z : ZData s f) (ok : Resolved s d f) (h : Unique (s.pcs.map f)) :
    assertPermutationQueryOrderIsUpstreamEquivalent s.metadata d (s.pcs.map f) = .ok () := by
  have h₁ : (ZData.permuted s).mapM (fun src => queryFromPlan src s.metadata d) =
      .ok ((ZData.permuted s).map f) := mapped fun _ ha => ok _ ((ZData.perm s).mem_iff.mp ha)
  obtain ⟨out,ho,_⟩ := intermediate h
  have hu := (z.equivalence h).symm.trans ho
  rw [assertPermutationQueryOrderIsUpstreamEquivalent]
  have he : s.metadata.protocol.pcsQueries = s.pcs := rfl
  simp only [he,z_locations]
  split
  · rfl
  · rw [ite_eq_left (consecutive s)]
    refine consume (inspected s) ?_
    rw [partition]
    refine consume (replaced s) (consume h₁ (consume ho (consume hu ?_)))
    simp only [beq_self_eq_true,ite_true]
    exact compared _

theorem not_identity (h : Proper s f) :
    (s.pcs.zip (s.pcs.map f)).any (fun p =>
      ecPointBeq p.2.comm g1Identity && !isCommittedInstanceSource p.1) = false := by
  suffices ∀ xs : List PcsQuerySource, (∀ a ∈ xs, a ∈ s.pcs) →
      (xs.zip (xs.map f)).any (fun p =>
        ecPointBeq p.2.comm g1Identity && !isCommittedInstanceSource p.1) = false from
    this _ (fun _ hx => hx)
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro hs
    rw [List.map_cons,List.zip_cons_cons,List.any_cons,ih (fun _ hx => hs _ (List.mem_cons_of_mem _ hx))]
    have ha := h a (hs _ List.mem_cons_self)
    cases hb : ecPointBeq (f a).comm g1Identity with
    | false => simp
    | true => simp [ha ((ec_true _ _).mp hb)]

theorem answer (z : ZData s f) (ok : Resolved s d f) (h : Unique (s.pcs.map f)) (hb : Proper s f) :
    queries s.metadata d = .ok (s.pcs.map f) := by
  have hm : s.pcs.mapM (fun a => queryFromPlan a s.metadata d) = .ok (s.pcs.map f) := mapped ok
  rw [queries]
  refine consume hm ?_
  split
  next bad => exact (Bool.eq_false_iff.mp (not_identity hb) bad).elim
  next => exact consume (checked z ok h) rfl

end Pcs


#assert_axioms Pcs.mapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.not_identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.answer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
