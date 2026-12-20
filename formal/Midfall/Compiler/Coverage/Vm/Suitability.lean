import Midfall.Compiler.Coverage.Vm.Transitions

/-! Closure of native symbolic evaluation under admitted expression depth and all protocol sizes. The same proof applies to both layouts, including the exact number of Horner updates or weighted terms. -/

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


open Reader (Produced Counted)

structure Suitable (l : Vm.Plan) (B : Bindings) (O : Output) : Prop where
  guards : ∀ x ∈ O.guards, Good B 321 x
  permutation : Counted B l.meta_.protocol.quotient.permutation O.permutation
  lookup : Counted B l.meta_.protocol.quotient.lookup O.lookup
  trash : Counted B l.meta_.protocol.quotient.trash O.trash

theorem Suitable.terms (h : Suitable l B O) : Produced B 400 O.terms :=
  (h.permutation.1.append h.lookup.1).append h.trash.1

theorem Suitable.coverage (h : Suitable l B O) :
    O.terms.toList.all (covered B) = true :=
  List.all_eq_true.mpr fun _ ht => (h.terms _ ht).1

theorem Suitable.length (h : Suitable l B O) :
    l.meta_.protocol.quotient.total = l.meta_.protocol.quotient.gates + O.terms.size := by
  rw [Output.terms,Array.size_append,Array.size_append,h.permutation.2,h.lookup.2,h.trash.2]
  unfold QuotientIdentityPlan.total
  omega

theorem suitable (hi : Initial v n b cs)
    (hm : l.meta_.protocol = (schedule v b cs).plan)
    (hb : bindings v δ l = some B) (hc : Direct.Structured.compile v B.input = .ok O) :
    Suitable l B O := by
  have h := reader hb
  obtain ⟨ds,hd,_⟩ := Qvm.Emit.native_chunks hi
  have ht := Qvm.Emit.arities hi hm
  unfold Vm.arities at ht
  rw [hd] at ht
  have hp : Vm.counts v B.input.widths ds =
      (l.meta_.protocol.quotient.permutation,l.meta_.protocol.quotient.lookup,
        l.meta_.protocol.quotient.trash) := by
    rw [(bindings_ok hb).2.2.1]
    exact of_decide_eq_true ht
  have hx := h.permutation hi ds
  have hy := h.lookup_all hi hd
  have hz := h.trash_all hi
  rw [hp] at hx hy
  have hs : min B.input.te.size v.cs.trashcans.size = l.meta_.protocol.quotient.trash :=
    congrArg (fun c : Nat × Nat × Nat => c.2.2) hp
  rw [hs] at hz
  have hg : Gives (Direct.Structured.compile v B.input) (Suitable l B) := by
    unfold Direct.Structured.compile
    dsimp only
    unfold Direct.chunk at hd
    rw [hd]
    refine Gives.step hx fun perm hm => ?_
    simp only [bind,Except.bind]
    exact Gives.step hy fun look hl => Gives.step hz fun t ht =>
      Gives.ok ⟨hl.1,hm,hl.2,ht⟩
  exact hg _ hc

#assert_axioms Suitable.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suitable.coverage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suitable.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms suitable [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

