import Midfall.Compiler.Coverage.Pcs.Segments
import Midfall.Compiler.Coverage.Pcs.Answer

/-! No duplicate logical site, hence no KZG generation failure at an arbitrary address. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}


theorem classify {α : Type} {xs : List α} (f : α → Ref) {k : Nat}
    (nd : (xs.map f).Nodup) (h : ∀ x, band (f x) = k) : Uniform k (xs.map f) := by
  refine ⟨nd,?_⟩
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact h x

theorem adv_uniform (h : Form s) : Uniform 0 ((s.adviceQ.map PcsQuerySource.advice).map (ref s)) := by
  rw [List.map_map]
  refine classify _ (sub_inj _ h.advice ?_) (fun _ => rfl)
  intro a _ b _ he
  simpa [ref,QueryKey.tuple] using he

theorem inst_uniform (h : Form s) : Uniform 1 ((s.committed.map PcsQuerySource.committedInstance).map (ref s)) := by
  rw [List.map_map]
  refine classify _ (sub_inj _ h.instances ?_) (fun _ => rfl)
  intro a _ b _ he
  simpa [ref,QueryKey.tuple] using he

theorem fix_uniform (h : Form s) : Uniform 5 ((s.ordinary.map PcsQuerySource.fixed).map (ref s)) := by
  rw [List.map_map]
  refine classify _ (sub_inj _ h.fixed ?_) (fun _ => rfl)
  intro a _ b _ he
  simpa [ref,QueryKey.tuple] using he

theorem tr_uniform (s : Streams) :
    Uniform 4 (((List.range s.trash).map PcsQuerySource.trash).map (ref s)) := by
  rw [List.map_map]
  refine classify _ (List.Nodup.map_on ?_ List.nodup_range) (fun _ => rfl)
  intro x _ y _
  simp [ref]

theorem perm_uniform (h : Form s) :
    Uniform 6 ((s.columns.map PcsQuerySource.permutationCommon).map (ref s)) := by
  rw [List.map_map]
  refine classify _ (List.Nodup.map_on ?_ h.permutation) (fun _ => rfl)
  intro x hx y hy he
  simp [ref] at he
  apply Option.some.inj
  rw [← List.getElem?_idxOf hx,← List.getElem?_idxOf hy,he]

theorem Form.unique (h : Form s) : (s.pcs.map (ref s)).Nodup := by
  have hlast : Uniform 7 ([PcsQuerySource.linearization].map (ref s)) :=
    ⟨List.nodup_singleton _,by simp [ref,band]⟩
  have h₁ := (adv_uniform h).start.more (inst_uniform h)
  have h₂ := (h₁.more (z_uniform h)).more (l_uniform s)
  have h₃ := (h₂.more (tr_uniform s)).more (fix_uniform h)
  simp only [pcs,List.map_append]
  exact ((h₃.more (perm_uniform h)).more hlast).nd

theorem Form.number (h : Form s) {v : Halo2VerifyingKey}
    (hf : v.fixedComms.length = s.fixed) (hp : v.permutationComms.length = s.columns.length)
    (n off : Nat) : ∃ k, numPointSets s.metadata (Layout.raw s n v off) = .ok k ∧ k ≤ s.pcs.length :=
  ⟨_, (h.available hf hp n 0 off verifierMemoryLayoutConfigDefault).count h.unique rfl⟩

end Pcs


#assert_axioms Pcs.classify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.adv_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.inst_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.fix_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.tr_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.perm_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.number [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
