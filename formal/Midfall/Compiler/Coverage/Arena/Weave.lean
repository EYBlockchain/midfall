import Midfall.Compiler.Coverage.Arena.Front
import Midfall.Compiler.Coverage.Arena.High
import Midfall.Compiler.Coverage.Arena.Windows

/-! Permute the disjoint slices back to the generator's exact registration order. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

namespace Spec

variable {z : Spec} {i j : Nat}

def ordered (z : Spec) (inside : List MemoryRegion) :=
  z.front ++ z.core ++ inside ++ z.endBlock ++ z.high ++ [z.traceWord]

def registered (z : Spec) (inside : List MemoryRegion) :=
  [z.pairInput, z.transWindow, z.pcsFrame, z.retWord, z.qRet, z.batchFrame,
   z.vkPayload, z.scalarBuffer, z.challenges, z.thetaBlock] ++
  inside ++ z.endBlock ++ z.high ++ [z.accBatch,z.traceWord]

theorem order (z : Spec) (inside : List MemoryRegion) :
    (z.ordered inside).Perm (z.registered inside) := by
  iterate 6 apply List.Perm.cons
  refine List.perm_cons_append_cons (l₁ := [z.vkPayload])
    (l₂ := [z.challenges,z.thetaBlock] ++ inside ++ z.endBlock ++ z.high ++
          [z.accBatch,z.traceWord]) _ ?_
  refine List.perm_cons_append_cons
    (l₁ := z.core ++ inside ++ z.endBlock ++ z.high) (l₂ := [z.traceWord]) _ ?_
  exact List.Perm.refl _

theorem register_moved (z : Spec) :
    (z.registered [z.qCom] ++ z.extras).Perm (z.regions true) := by
  iterate 10 apply List.Perm.cons
  refine List.perm_cons_append_cons (l₁ := [z.rotations true,z.powers true])
    (l₂ := [z.evalTable true] ++ z.endBlock ++ z.high ++ [z.accBatch,z.traceWord]) _ ?_
  exact List.perm_append_comm (l₁ := z.endBlock ++ z.high ++ [z.accBatch,z.traceWord])
    (l₂ := z.extras)

theorem join (h : z.OK) {xs : List MemoryRegion}
    (hx : Slice (z.theta+1664) (z.theta+6432) xs) :
    Slice 4096 (z.trace+32) (z.registered xs) := by
  obtain ⟨ha,hb,hc,hd⟩ := z.space
  have hlo := h.low
  have hhi := z.ceiling_hi.1
  have trace_ok : Slice z.trace (z.trace+32) [z.traceWord] :=
    Slice.single ⟨aligned _,show 32 % 32 = 0 by decide⟩ le_rfl le_rfl
  have a := (front_ok h).link (core_ok h) (by omega) (by omega)
  have b := a.link hx (by omega) (by omega)
  have c := b.link z.end_ok (by omega) (by omega)
  have d := c.link (high_ok h) (by omega) (by omega)
  exact (d.link trace_ok (by omega) (by omega)).perm (z.order xs)

theorem valid (h : z.OK) : ∃ hi, Slice 4096 hi (z.regions (Spill.needed z.pcs)) := by
  cases hm : Spill.needed z.pcs with
  | false => exact ⟨_,join h (middle_ok h hm)⟩
  | true =>
    have ht : z.trace+32 ≤ z.lastEnd := by unfold lastEnd nextEnd firstEnd; omega
    have hl : 4096 ≤ z.trace+32 := by
      obtain ⟨ha,hb,hc,hd⟩ := z.space
      have hlo := h.low
      have hhi := z.ceiling_hi.1
      omega
    exact ⟨_,((join h (empty_ok h)).link z.extras_ok hl ht).perm z.register_moved⟩

end Spec

end Arena


#assert_axioms Arena.Spec.order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.register_moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
