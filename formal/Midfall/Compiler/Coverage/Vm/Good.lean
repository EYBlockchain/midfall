import Midfall.Compiler.Coverage.Vm.Tree
import Midfall.Compiler.Coverage.Flow.GuardPermutation

/-! Result invariants for the symbolic native evaluation pass. The checker tracks both memory dependencies and the height of the exact emitted expression. -/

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


def Good (B : Bindings) (d : Nat) (t : Vm.Term) : Prop :=
  covered B t = true ∧ depth (asTree t) ≤ d

theorem Good.mono (h : Good B i x) (hi : i ≤ j) : Good B j x := ⟨h.1,h.2.trans hi⟩

theorem Good.shape (h : Good B i x) (hw : ∀ p ∈ B.addresses, Word p) : Shape i (asTree x) :=
  ⟨Reads.of_covered hw h.1,h.2⟩

theorem Good.lit (B : Bindings) (c : FrR) : Good B 1 (.lit c) := ⟨rfl,le_rfl⟩

theorem Good.neg (h : Good B i x) : Good B (i+2) (.neg x) :=
  ⟨h.1,Nat.add_le_add_right h.2 2⟩

theorem Good.plus (h : Good B i x) (k : Good B j y) : Good B (max i j+1) (.add x y) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨h.1,k.1⟩,Nat.add_le_add_right (max_le_max h.2 k.2) 1⟩

theorem Good.times (h : Good B i x) (k : Good B j y) : Good B (max i j+1) (.mul x y) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨h.1,k.1⟩,Nat.add_le_add_right (max_le_max h.2 k.2) 1⟩

theorem Good.minus (h : Good B i x) (k : Good B j y) :
    Good B (max i (j+2)+1) (Direct.Structured.minus x y) := h.plus k.neg

def Gives (e : Except Fault α) (P : α → Prop) : Prop := ∀ x, e = .ok x → P x

namespace Gives

variable {e : Except Fault α} {f : α → Except Fault β} {P : α → Prop} {Q : β → Prop}

theorem ok {x : α} (h : P x) : Gives (.ok x) P := by rintro _ ⟨⟩; exact h

theorem step (h : Gives e P) (k : ∀ a, P a → Gives (f a) Q) : Gives (e >>= f) Q := by
  cases e with
  | error _ => intro x he; cases he
  | ok a => exact k a (h a rfl)

theorem bind (k : ∀ a, Gives (f a) Q) : Gives (e >>= f) Q :=
  step (P := fun _ => True) (fun _ _ => trivial) (fun x _ => k x)

theorem post (h : Gives e P) {R : α → Prop} (k : ∀ a, P a → R a) : Gives e R :=
  fun x hx => k x (h x hx)

theorem list {as : List α} (h : ∀ x ∈ as, Gives (f x) Q) :
    Gives (as.mapM f) (fun ys => ys.length = as.length ∧ ∀ y ∈ ys, Q y) := by
  induction as with
  | nil => exact ok ⟨rfl,by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine step (h x List.mem_cons_self) fun y hy => ?_
    refine step (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))) ?_
    rintro ys ⟨hl,ht⟩
    exact ok ⟨congrArg Nat.succ hl,List.forall_mem_cons.mpr ⟨hy,ht⟩⟩

theorem array {as : Array α} (h : ∀ x ∈ as.toList, Gives (f x) Q) :
    Gives (mapExceptArray f as) (fun ys => ys.size = as.size ∧ ∀ y ∈ ys.toList, Q y) := by
  suffices ∀ (xs : List α) (acc : Array β), (∀ x ∈ xs, Gives (f x) Q) →
      (∀ y ∈ acc.toList, Q y) → Gives (mapExceptArray.go f xs acc)
        (fun ys => ys.size = acc.size + xs.length ∧ ∀ y ∈ ys.toList, Q y) by
    simpa only [Array.size_empty,Nat.zero_add,Array.length_toList,mapExceptArray] using
      this as.toList #[] h (by simp)
  intro xs
  induction xs with
  | nil => intro acc _ ha; exact ok ⟨rfl,ha⟩
  | cons x xs ih =>
    intro acc he ha
    rw [mapExceptArray.go]
    refine step (he x List.mem_cons_self) fun y hy => ?_
    have hh : ∀ z ∈ (acc.push y).toList, Q z := by
      simp only [Array.toList_push,List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨ha,hy⟩
    exact (ih _ (fun z hz => he z (List.mem_cons_of_mem _ hz)) hh).post fun _ hw =>
      ⟨by rw [hw.1,Array.size_push,List.length_cons]; omega,hw.2⟩

theorem index {as : Array α} {i : Nat} {name : String} (h : ∀ x ∈ as.toList, P x) :
    Gives (Permutation.atIndex as i name) P := by
  intro x hx
  unfold Permutation.atIndex at hx
  split at hx
  · rename_i he
    cases hx
    exact h _ (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact he :
      as.toList[i]? = some x))
  · contradiction

end Gives

#assert_axioms Good.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.post [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.list [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.array [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.index [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

