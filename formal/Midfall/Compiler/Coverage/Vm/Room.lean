import Midfall.Compiler.Coverage.Vm.Store
import Midfall.Compiler.Coverage.Vm.Geometry
import Midfall.Compiler.Evaluator.Generate

/-! Geometry of program windows, coefficient words and mutable authorized regions. Address arithmetic uses natural numbers with explicit preconditions before narrowing to words. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

def coeff (l : Vm.Plan) (j : Nat) : Nat := 32 * (l.vk.quotientConstOffsetWords.getD 0 + j)
def startPC (l : Vm.Plan) : Nat := vkBase l + offset l
def pool (l : Vm.Plan) : Nat := vkBase l + coeff l 0
def chip (l : Vm.Plan) (j : Nat) : U256 := window l.vk (offset l+j)

structure Region (l : Vm.Plan) (g : PlannedQuotient) : Prop where
  span : offset l + 32 * spanWords g ≤ l.vk.len
  words : ∀ j < g.build.consts.length, coeff l j + 32 ≤ offset l

theorem Region.guard (h : Region l g) {j : Nat} (hj : j < g.program.len) :
    offset l + j + 32 ≤ l.vk.len := by
  have := h.span
  rw [spanWords] at this
  omega

theorem Region.word (h : Region l g) {j : Nat} (hj : j < g.build.consts.length) :
    coeff l j + 32 ≤ l.vk.len :=
  (h.words j hj).trans ((Nat.le_add_right ..).trans h.span)

theorem Region.code_in (h : Region l g) {j : Nat} (hj : j < g.program.len) :
    (stream l g).Inside (vkBase l + (offset l+j)) := by
  have := h.guard hj
  unfold Evaluator.Window.Inside Evaluator.Window.stop Evaluator.Window.length
  simp only [stream,spanWords]
  omega

theorem Region.const_out (h : Region l g) {j : Nat} (hj : j < g.build.consts.length) :
    ¬ (stream l g).Inside (vkBase l + coeff l j) := by
  have := h.words _ hj
  intro hc
  have hl : vkBase l + offset l ≤ vkBase l + coeff l j := hc.1
  omega

theorem Region.ops (h : Region l g) {j : Nat} (hj : j < g.program.len) :
    offset l + j ∈ offsets l.vk g :=
  List.mem_filter.mpr
    ⟨List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩),
      decide_eq_true (h.guard hj)⟩

theorem Region.args (h : Region l g) {j : Nat} (hj : j < g.build.consts.length) :
    coeff l j ∈ offsets l.vk g :=
  List.mem_filter.mpr
    ⟨List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩),
      decide_eq_true (h.word hj)⟩

theorem add_coeff (l : Vm.Plan) (i : Nat) : pool l + 32*i = vkBase l + coeff l i := by
  unfold pool coeff
  omega

def CanWrite (l : Vm.Plan) (p : Nat) : Prop :=
  p = resultSlot l ∨ l.memory.selectorAccMptr ≤ p ∧ p + 32 ≤ l.memory.quotientStackHi

def Room (l : Vm.Plan) (xs : Cells) := ∀ a ∈ xs, CanWrite l a.1

theorem Room.empty : Room l [] := by simp [Room]

theorem Room.push (h : Room l xs) (hp : CanWrite l p) :
    Room l ((p,X) :: xs) := List.forall_mem_cons.mpr ⟨hp,h⟩

theorem Room.more (h : Room l xs) (hs : Storage l B d) :
    ∀ a ∈ xs, resultSlot l ≤ a.1 := by
  intro a ha
  have := hs.result
  have hw := h _ ha
  unfold CanWrite at hw
  omega

theorem Room.past (h : Room l xs) (hs : Storage l B d) (hp : p + 32 ≤ resultSlot l)
    (he : read c.fields c.fixed [] p = some x) : read c.fields c.fixed xs p = some x := by
  have hl : xs.lookup p = none := by
    apply List.lookup_eq_none_iff.mpr
    intro a ha
    have := h.more hs _ ha
    rw [bne_iff_ne]
    omega
  have hi : ∀ a ∈ xs, a.1+32 ≤ p ∨ p+32 ≤ a.1 :=
    fun a ha => .inr (hp.trans (h.more hs _ ha))
  simp only [Vm.Execution.read,hl,List.lookup_nil] at he ⊢
  rw [ite_eq_left (Or.inr hi)]
  rw [ite_eq_left (by right; simp)] at he
  exact he

theorem Room.preserve (h : Room l xs) (hf : Free l p) (hp : p % 32 = 0)
    (he : At c [] p α) : At c xs p α := by
  induction xs with
  | nil => exact he
  | cons a xs ih =>
    obtain ⟨q,t⟩ := a
    obtain ⟨hq,hx⟩ := List.forall_mem_cons.mp h
    have hc : CanWrite l q := hq
    unfold Free at hf
    unfold CanWrite at hc
    exact (ih hx).frame hp (by omega) t

#assert_axioms Region.guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.code_in [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.const_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.ops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.args [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_coeff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.past [propext, Classical.choice, Quot.sound] native []
#assert_axioms Room.preserve [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

