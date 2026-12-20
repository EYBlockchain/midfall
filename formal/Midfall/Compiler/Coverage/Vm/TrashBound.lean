import Midfall.Compiler.Coverage.Vm.Guarded

/-! Indexed invariants through the native list folds, including compression of the full trash relation. -/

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


theorem Gives.fold {f : β → α → Except Fault β} {P : Nat → β → Prop} {init : β}
    (hp : P i init) (h : ∀ x ∈ xs, ∀ j a, P j a → Gives (f a x) (P (j+1))) :
    Gives (xs.foldlM f init) (P (i+xs.length)) := by
  induction xs generalizing i init with
  | nil => exact ok hp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.foldlM_cons,List.length_cons,show i + (xs.length+1) = i + 1 + xs.length by omega]
    exact (h.1 i _ hp).step fun _ hy => ih hy h.2

theorem Gives.loop {f : α → β → Except Fault (ForInStep β)} {P : Nat → β → Prop} {init : β}
    (hp : P i init) (h : ∀ x ∈ xs, ∀ j a, P j a → Gives (f x a)
      (fun b => ∃ y, b = .yield y ∧ P (j+1) y)) :
    Gives (forIn xs init f) (P (i+xs.length)) := by
  induction xs generalizing i init with
  | nil => exact ok hp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.forIn_cons,List.length_cons,show i + (xs.length+1) = i + 1 + xs.length by omega]
    refine (h.1 i _ hp).step ?_
    rintro _ ⟨y,rfl,hy⟩
    exact ih hy h.2

namespace Reader

def Stage (B : Bindings) (j : Nat) := Good B (256+2*j)

theorem trash_one (h : Reader v B) (hi : Initial v n b cs)
    {ev : Trash.Eval Vm.Term} (he : Good B 2 ev.trashEval)
    {x : TrashArgument FrR} (hx : x ∈ v.cs.trashcans.toList) :
    Gives (trashTerms (vals v B) B.input.trash ev x) (Counted B 1) := by
  have hv : ∀ e ∈ x.selector :: x.constraintExpressions.toList, e ∈ expressions v.cs :=
    fun _ hm => List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,hm⟩)
  rw [List.forall_mem_cons] at hv
  unfold trashTerms
  dsimp only
  have hb : Stage B 0 (.lit 0) := (Good.lit B 0).mono (by decide)
  refine Gives.step (Gives.fold hb ?_) (fun u hu => Gives.step (h.expression hi hv.1) ?_)
  · intro e hm j a ha
    refine Gives.step (h.expression hi (hv.2 _ hm)) fun t ht => Gives.ok ?_
    unfold Stage at ha ⊢
    exact ((ha.times h.challenge).plus ht).mono (by omega)
  · intro q hq
    refine Gives.ok ⟨Produced.one ?_,rfl⟩
    unfold Stage at hu
    have hlen := (hi.dimensions.trashShapes x hx).2
    exact (hu.minus (((Good.lit B 1).minus hq).times he)).mono
      (by rw [Array.length_toList]; omega)

theorem trash_all (h : Reader v B) (hi : Initial v n b cs) :
    Gives (trashList (vals v B) B.input
      (B.input.te.toList.zip v.cs.trashcans.toList) #[])
      (Counted B (min B.input.te.size v.cs.trashcans.size)) := by
  have hb : Counted B 0 #[] := ⟨by simp [Produced],rfl⟩
  have hl : min B.input.te.size v.cs.trashcans.size =
      0 + (B.input.te.toList.zip v.cs.trashcans.toList).length := by simp
  rw [hl,trashList]
  refine Gives.fold hb ?_
  intro p hm j acc ha
  refine Gives.step (h.trash_one hi (h.trash _ (List.of_mem_zip hm).1)
    (List.of_mem_zip hm).2) ?_
  rintro es ⟨he,hs⟩
  exact Gives.ok ⟨ha.1.append he,by rw [Array.size_append,ha.2,hs]⟩

end Reader

#assert_axioms Gives.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Gives.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.trash_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.trash_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

