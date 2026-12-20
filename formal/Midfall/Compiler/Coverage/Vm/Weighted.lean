import Midfall.Compiler.CallbackWeighted
import Midfall.Compiler.Coverage.Vm.Replies

/-! Bounds on literal Direct initialization and weighted native stores. The input key bound and the verified Direct geometry imply concrete 256-bit read and write offsets. -/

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

open Direct (Layout Gates gatePrefix initializeAt powerStep setPrime chain clear
  addTo gateWrites tree pool coefficients)

variable {p : Layout} {gs rs : Gates} {q : Option Nat} {yp : Nat}

structure Printed (p : Layout) (gs : Gates) : Prop where
  valid : p.Valid gs
  lower : 128 ≤ p.selector
  const : 128 ≤ p.constBase
  slots : ∀ r ∈ gs, ∀ s ∈ Vm.slots r.2, 128 ≤ p.ptr s
  height : ∀ r ∈ gs, Qvm.depth r.2 ≤ 128

namespace Printed

theorem inside (h : Printed p gs) {a : Nat} (ha : p.internal a) : Word a := by
  obtain ⟨_,hs,hp,he,_⟩ := h.valid
  have := h.lower
  unfold Layout.internal at ha
  unfold Layout.power at ha hp
  unfold Word
  omega

theorem bucket (h : Printed p gs) (hq : q ∈ p.buckets) : Word (p.bucket q) :=
  h.inside (Layout.bucket_internal hq)

theorem main (h : Printed p gs) : Word p.state := h.bucket (q := none) List.mem_cons_self

theorem power (h : Printed p gs) (hk : k < p.count) : Word (p.power k) :=
  h.inside (Layout.power_internal hk)

theorem prime (h : Printed p gs) : Word p.prime :=
  h.inside (.inr (by unfold Layout.prime Layout.power; omega))

theorem step (h : Printed p gs) (hy : Word yp) (hk : k < p.count) :
    Fits 3 (powerStep p yp k) := by
  refine ⟨h.power hk,?_⟩
  cases k with
  | zero => exact ⟨trivial,by simp [depth,powerStep]⟩
  | succ j =>
    refine ⟨⟨h.power (Nat.lt_of_succ_lt hk),hy⟩,?_⟩
    simp [powerStep,depth]

theorem powers (h : Printed p gs) (hy : Word yp) (hk : k ≤ p.count) :
    Valid 3 (chain p yp k) := by
  induction k with
  | zero => simp [Direct.chain,Valid]
  | succ j ih =>
    rw [Direct.chain,Valid,List.forall_mem_append]
    exact ⟨ih (by omega),by simpa using h.step hy hk⟩

theorem init (h : Printed p gs) (hy : Word yp) : Valid 3 (initializeAt p yp) := by
  rw [initializeAt,Valid,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,h.powers hy le_rfl⟩
  · intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    exact ⟨h.bucket hq,trivial,by simp [depth,clear]⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨h.prime,trivial,by simp [depth,setPrime]⟩

theorem add (h : Printed p gs) (hq : q ∈ p.buckets) (hk : k < p.count)
    {t : Tree} (ht : Shape d t) (hd : 2 ≤ d) :
    Fits (d+2) (addTo p q k t) := by
  exact ⟨h.bucket hq,⟨h.bucket hq,h.power hk,ht.1⟩,
    by simp only [addTo,depth]; have := ht.2; omega⟩

theorem middle (h : Printed p gs) (ha : ∀ a ∈ B.addresses, Word a)
    {ts : List Vm.Term} (hn : ts.length ≤ p.count)
    (ht : ∀ t ∈ ts, Good B 400 t) : Valid 402 (Callback.weighted p ts) := by
  induction ts with
  | nil => simp [Callback.weighted,Valid]
  | cons x xs ih =>
    rw [Callback.weighted,Valid,List.forall_mem_cons]
    rw [List.length_cons] at hn
    exact ⟨h.add List.mem_cons_self hn ((ht _ List.mem_cons_self).shape ha) (by decide),
      ih (by omega) (fun _ hu => ht _ (List.mem_cons_of_mem _ hu))⟩

theorem last (h : Printed p gs) (hd : Word d) : Fits 4 (Direct.finalWrite p d) :=
  ⟨hd,h.main,by simp [Direct.finalWrite,depth]⟩

end Printed

#assert_axioms Printed.inside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.bucket [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.last [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

