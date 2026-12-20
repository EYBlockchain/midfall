import Midfall.Compiler.Coverage.Arena.Model

/-! Location and whole-word bounds for the phase scratch allocators. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

namespace Spec

variable {z : Spec} {i j : Nat}

theorem le_align (n : Nat) : n ≤ alignUp n 32 := by unfold alignUp; omega
theorem aligned (n : Nat) : alignUp n 32 % 32 = 0 := Nat.mul_mod_left _ _

theorem maxBound (xs : List Nat) (a : Nat) :
    a ≤ natMaximumNonempty a xs ∧ ∀ i ∈ xs, i ≤ natMaximumNonempty a xs := by
  unfold natMaximumNonempty
  induction xs generalizing a with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons b xs ih =>
    obtain ⟨hu,hv⟩ := ih (Nat.max a b)
    exact ⟨(le_max_left ..).trans hu,List.forall_mem_cons.mpr ⟨(le_max_right ..).trans hu,hv⟩⟩

theorem ceiling (z : Spec) (h : i ∈ z.limits) : i ≤ z.trace :=
  ((maxBound _ _).2 _ h).trans (le_align _)

theorem space (z : Spec) :
    z.offset+z.keyBytes ≤ z.challenge ∧ z.challenge ≤ z.theta ∧
    z.theta+7040+z.evals*32 ≤ z.advice ∧ z.advice+z.commitments*128 ≤ z.sel := by
  refine ⟨le_align _,le_align _,?_,?_⟩
  · rw [advice,decoded]; exact le_align _
  · rw [sel,edge,decoded]; exact le_align _

theorem range (z : Spec) :
    z.sel+z.selectors*32 ≤ z.tmp ∧ z.tmp+z.state*32 ≤ z.stackStart ∧
    z.sel+z.invBytes ≤ z.den ∧ z.sel ≤ z.accBase := by
  refine ⟨le_align _,le_align _,le_align _,?_⟩
  have h : z.edge ≤ Nat.max z.edge 28672 := le_max_left ..
  unfold sel accBase alignUp
  omega

theorem ceiling_hi (z : Spec) :
    z.sel+z.smoke ≤ z.trace ∧ z.sel+z.selectors*32 ≤ z.trace ∧
    z.sel+z.invBytes ≤ z.trace ∧ z.den+z.batch*32 ≤ z.trace ∧
    z.stackStart+z.stackBytes ≤ z.trace ∧ z.tmp+z.pcs.qEvalSourceTableWords*32 ≤ z.trace ∧
    z.tmp+z.qBytes ≤ z.trace ∧ z.tmp+z.fBytes ≤ z.trace ∧ z.accBase+z.acc*160 ≤ z.trace := by
  have h : ∀ i ∈ z.limits, i ≤ z.trace := fun _ => ceiling z
  simp only [limits,List.forall_mem_cons] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hs,hi,hd,hv,hp,hq,hf,hm,ha,_⟩ := h
  exact ⟨hm,hs,hi,hd,hv,hp,hq,hf,ha⟩

theorem max_mod (xs : List Nat) (a : Nat) (ha : a%32 = 0) (hx : ∀ i ∈ xs, i%32 = 0) :
    natMaximumNonempty a xs % 32 = 0 := by
  unfold natMaximumNonempty
  induction xs generalizing a with
  | nil => exact ha
  | cons b xs ih =>
    obtain ⟨hb,ht⟩ := List.forall_mem_cons.mp hx
    apply ih _ _ ht
    change max a b % 32 = 0
    rcases le_total a b with h|h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]

theorem multiples (h : z.OK) : z.qBytes%32 = 0 ∧ z.fBytes%32 = 0 ∧
    z.stackBytes%32 = 0 ∧ z.smoke%32 = 0 := by
  have hq : z.qBytes%32 = 0 := by rw [qBytes,h.pcs.traceBytes]; omega
  have hf : z.fBytes%32 = 0 := by rw [fBytes,h.pcs.finalBytes]; omega
  refine ⟨hq,hf,?_,max_mod _ _ (by decide) ?_⟩
  · change max (z.stack*32) 192 % 32 = 0; omega
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨hq,hf,by omega,by omega,trivial⟩

end Spec

end Arena


#assert_axioms Arena.Spec.le_align [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.maxBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.ceiling [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.space [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.range [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.ceiling_hi [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.max_mod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.multiples [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
