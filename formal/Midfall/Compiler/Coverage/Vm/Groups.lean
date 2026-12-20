import Midfall.Compiler.Coverage.Vm.Depth
import Midfall.Compiler.Coverage.Vm.Parallel

/-! The helper expressions read exactly the rows of an admitted lookup argument. Both the table and each compressed tuple use at most 32 coordinates. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}


namespace Reader

def Rows (v : Key) (x : Chunk) := x.size ≤ 32 ∧ ∀ es ∈ x.toList, Row v es

structure Group (v : Key) (lk : LogupChunkedArgument FrR) : Prop where
  selector : lk.selector ∈ expressions v.cs
  table : Row v lk.tableExpressions
  rows : ∀ x ∈ lk.inputExpressionChunks.toList, Rows v x

theorem groups (hi : Initial v n b cs) :
    Gives (Direct.chunk v) (fun ds => ∀ g ∈ ds.toList, Group v g) := by
  have shape (x : LogupBatchedArgument FrR) (hx : x ∈ v.cs.lookups.toList) :
      Gives (x.chunkByDegree v.csDegree) (Group v) := by
    obtain ⟨g,hg,he⟩ := Qvm.Callback.chunked hi hx
    rw [hg]
    apply Gives.ok
    have hn := hi.dimensions.lookupShapes x hx
    have hm : ∀ e ∈ x.selector :: x.tableExpressions.toList ++
        x.inputExpressions.toList.flatMap Array.toList, e ∈ expressions v.cs := by
      intro e hy
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hy⟩))
    constructor
    · rw [he.selector]; exact hm _ (List.mem_append_left _ List.mem_cons_self)
    · rw [he.table]
      exact ⟨hn.2.2.2.1,fun _ hu => hm _ (List.mem_append_left _
        (List.mem_cons_of_mem _ hu))⟩
    · intro xs hxs
      refine ⟨(he.width _ hxs).2,?_⟩
      intro es hu
      refine ⟨(he.same xs hxs es hu).trans_le hn.2.2.2.1,?_⟩
      intro e hy
      exact hm _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨es,(he.groups xs hxs).rows hu,hy⟩))
  exact (Gives.array (as := v.cs.lookups) (Q := Group v)
    (f := fun x : LogupBatchedArgument FrR => x.chunkByDegree v.csDegree) shape).post (fun _ h => h.2)

theorem denominators_ok (h : Reader v B) (hi : Initial v n b cs) {x : Chunk}
    (hx : Rows v x) :
    Gives (denominators (vals v B) B.input.theta B.input.beta x)
      (fun ds => ds.toList.length ≤ 32 ∧ ∀ t ∈ ds.toList, Good B 321 t) := by
  unfold denominators
  apply Gives.post (P := fun ds => ds.size = x.size ∧ ∀ t ∈ ds.toList, Good B 321 t)
  · refine Gives.array (fun e he => ?_)
    exact Gives.step (h.compressed hi (hx.2 e he)) fun t ht => Gives.ok (ht.plus h.beta)
  · rintro ds ⟨hl,ht⟩
    exact ⟨by rw [Array.length_toList,hl]; exact hx.1,ht⟩

theorem product_size {xs : List Vm.Term} (ht : ∀ t ∈ xs, Good B 321 t) :
    Good B (321+xs.length) (product xs) := by
  induction xs with
  | nil => exact (Good.lit B _).mono (show 1 ≤ 321+0 by decide)
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ht
    rw [product,List.length_cons]
    exact (ht.1.times (ih ht.2)).mono (by omega)

theorem derivative_size {xs : List Vm.Term} (ht : ∀ t ∈ xs, Good B 321 t) :
    Good B (321+2*xs.length) (derivative xs) := by
  induction xs with
  | nil => exact (Good.lit B _).mono (show 1 ≤ 321+2*0 by decide)
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ht
    rw [derivative,List.length_cons]
    exact ((product_size ht.2).plus (ht.1.times (ih ht.2))).mono (by omega)

end Reader

#assert_axioms Reader.groups [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.denominators_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.product_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.derivative_size [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

