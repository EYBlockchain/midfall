import Midfall.Compiler.Coverage.Vm.Groups

/-! The native log-derivative recurrence produces only bounded expressions. The product derivative is expanded symbolically, without treating division by zero as a field operation. -/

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


def Tracked (B : Bindings) (e : Except Fault (Guarded α)) (P : α → Prop) : Prop :=
  Gives e (fun y => (∀ t ∈ y.guards, Good B 321 t) ∧ P y.value)

theorem Tracked.chain {e : Except Fault (Guarded α)} {f : α → Except Fault (Guarded β)}
    {P : α → Prop} {Q : β → Prop}
    (h : Tracked B e P) (k : ∀ a, P a → Tracked B (f a) Q) : Tracked B (chain e f) Q := by
  unfold Tracked Direct.Structured.chain
  refine Gives.step h fun a ha => Gives.step (k a.value ha.2) fun b hb => Gives.ok ?_
  exact ⟨List.forall_mem_append.mpr ⟨ha.1,hb.1⟩,hb.2⟩

theorem Tracked.pure {x : α} {P : α → Prop} (h : P x) :
    Tracked B (.ok ⟨[],x⟩) P := Gives.ok ⟨fun _ hx => (List.not_mem_nil hx).elim,h⟩

namespace Reader

def Produced (B : Bindings) (d : Nat) (es : Array Vm.Term) : Prop :=
  ∀ t ∈ es.toList, Good B d t

theorem Produced.append {es fs : Array Vm.Term} (h : Produced B d es) (k : Produced B d fs) :
    Produced B d (es ++ fs) := by
  rw [Produced,Array.toList_append,List.forall_mem_append]; exact ⟨h,k⟩

theorem Produced.one (h : Good B d x) : Produced B d #[x] :=
  List.forall_mem_singleton.mpr h

theorem Produced.push {es : Array Vm.Term} (h : Produced B d es) (k : Good B d x) :
    Produced B d (es.push x) := by
  rw [Produced,Array.toList_push,List.forall_mem_append]
  exact ⟨h,List.forall_mem_singleton.mpr k⟩

theorem active (h : Reader v B) :
    Good B 6 (minus (.lit 1) (.add B.input.tri.lLast B.input.tri.lBlind)) :=
  (Good.lit B _).minus (h.last.plus h.blind)

theorem helper_term (hz : Good B 2 z) {xs : List Vm.Term}
    (hx : xs.length ≤ 32) (ht : ∀ t ∈ xs, Good B 321 t) :
    Good B 400 (minus (.mul z (product xs)) (derivative xs)) :=
  ((hz.times (product_size ht)).minus (derivative_size ht)).mono (by omega)

def HAcc (B : Bindings) (d i : Nat) (u : Helpers Vm.Term) :=
  Good B d u.1 ∧ Produced B 400 u.2 ∧ u.2.size = i

theorem helper_one (h : Reader v B) (hi : Initial v n b cs)
    {p : Chunk × Vm.Term} (hp : Rows v p.1 ∧ Good B 2 p.2)
    {u : Helpers Vm.Term} (hu : HAcc B d i u) (hd : 2 ≤ d) :
    Tracked B (helper (vals v B) B.input.theta B.input.beta p u) (HAcc B (d+1) (i+1)) := by
  unfold Tracked helper
  refine Gives.step (h.denominators_ok hi hp.1) ?_
  rintro ds ⟨hl,ht⟩
  refine Gives.ok ⟨ht,(hu.1.plus hp.2).mono (by omega),
    hu.2.1.push (helper_term hp.2 hl ht),?_⟩
  exact (Array.size_push ..).trans (congrArg Nat.succ hu.2.2)

theorem helper_all (h : Reader v B) (hi : Initial v n b cs)
    {ps : List (Chunk × Vm.Term)} (hp : ∀ p ∈ ps, Rows v p.1 ∧ Good B 2 p.2)
    {u : Helpers Vm.Term} (hu : HAcc B d i u) (hd : 2 ≤ d) :
    Tracked B (helpers (vals v B) B.input.theta B.input.beta ps u)
      (HAcc B (d+ps.length) (i+ps.length)) := by
  induction ps generalizing u d i with
  | nil => exact Tracked.pure hu
  | cons p ps ih =>
    rw [helpers,List.forall_mem_cons] at *
    rw [List.length_cons,show d + (ps.length+1) = d + 1 + ps.length by omega,
      show i + (ps.length+1) = i + 1 + ps.length by omega]
    exact (h.helper_one hi hp.1 hu hd).chain fun _ hh => ih hp.2 hh (by omega)

end Reader

#assert_axioms Tracked.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracked.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.Produced.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.Produced.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.Produced.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.helper_term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.helper_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.helper_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

