import Midfall.Compiler.Coverage.Pcs.Buckets

/-! Explicit bounds for the trace and final multi-scalar multiplication windows. -/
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

theorem maximum {z : Nat} {xs : List Nat} (hz : z ≤ n) (h : ∀ x ∈ xs, x ≤ n) :
    xs.foldl max z ≤ n := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih (max_le hz (h x List.mem_cons_self)) (fun _ ha => h _ (List.mem_cons_of_mem _ ha))

theorem sum {z : Nat} {xs : List Nat} (h : ∀ x ∈ xs, x ≤ n) :
    xs.foldl (· + ·) z ≤ z + xs.length * n := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    exact (ih (z := z+x) (fun _ ha => h _ (List.mem_cons_of_mem _ ha))).trans
      (by have := h x List.mem_cons_self; omega)

theorem mass {xs : List (List α)} (h : ∀ x ∈ xs, x.length ≤ n) :
    (xs.flatMap id).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))) (h _ List.mem_cons_self)

theorem tree_max (cmp : α → α → Ordering) (xs : List α) :
    (btreeSetFromList cmp xs).length ≤ xs.length := by
  have put (x : α) (ys : List α) : (btreeSetInsert cmp x ys).length ≤ ys.length + 1 := by
    induction ys with
    | nil => exact le_rfl
    | cons y ys ih =>
      rw [btreeSetInsert]
      split <;> simp only [List.length_cons] <;> omega
  suffices ∀ ys, (xs.foldl (fun z a => btreeSetInsert cmp a z) ys).length ≤ ys.length + xs.length by
    simpa only [btreeSetFromList,List.length_nil,Nat.zero_add] using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    rw [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by have := put x ys; omega)

variable {m : ConstraintSystemMeta} {d : Data} {bs : List (List CommitmentEntry)}
  {cs : List CommitmentEntry}

theorem qterms (m : ConstraintSystemMeta) (d : Data) (h : linearizationTermCount m ≤ 136)
    (cs : List CommitmentEntry) : qComTermsForSet m d cs ≤ cs.length * 136 := by
  unfold qComTermsForSet
  dsimp only
  apply le_trans (sum (n := 136) ?_)
  · simp
  · intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    split
    · decide
    · split
      · exact h
      · decide

theorem trace_max (hd : Indexed 2000 s) (hb : Groups s bs)
    (hl : linearizationTermCount m ≤ 136) :
    (FinalMsmShape.fromTerms (qComTraceTerms m d bs)).inputBytes ≤ 43520000 := by
  have h : qComTraceTerms m d bs ≤ 2000 * 136 := by
    refine maximum (by decide) ?_
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact (qterms _ _ hl _).trans (Nat.mul_le_mul_right _ (hb.limits hd hp).2)
  change qComTraceTerms m d bs * 160 ≤ _
  omega

theorem final_max (hd : Indexed 2000 s) (hb : Groups s bs)
    (hl : linearizationTermCount m ≤ 136) :
    (finalMsmShape m d bs).inputBytes ≤ 87040000160 := by
  let f (e : CommitmentEntry) := if ecPointBeq e.comm g1Identity then none
      else some (if ecPointBeq e.comm (linearizationComm d) then linearizationTermCount m else 1)
  have he : ∀ i ∈ (bs.flatMap id).filterMap f, i ≤ 136 := by
    intro i hi
    obtain ⟨c,hc,hf⟩ := List.mem_filterMap.mp hi
    unfold f at hf
    split at hf
    · contradiction
    · cases hf
      split
      · exact hl
      · decide
  have hsize : bs.length ≤ 2000 := hb.size.le.trans hd.width
  have hw := mass (xs := bs) (n := 2000) (fun _ h => (hb.limits hd h).2)
  have ht := sum (z := 0) he
  have hh : ((bs.flatMap id).filterMap f).length ≤ (bs.flatMap id).length :=
    List.length_filterMap_le ..
  change (((bs.flatMap id).filterMap f).foldl (· + ·) 0 + 1) * 160 ≤ _
  omega

end Pcs


#assert_axioms Pcs.maximum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.mass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.tree_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.qterms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.trace_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.final_max [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
