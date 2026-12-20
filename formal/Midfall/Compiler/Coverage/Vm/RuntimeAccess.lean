import Midfall.Compiler.Coverage.Vm.Room

/-! Read ports used by the quotient interpreter, abstracting over concrete VK coefficients and replays that treat them as independent field inputs. -/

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

structure Access (l : Vm.Plan) (g : PlannedQuotient) (B : Bindings) (c : Context) : Prop where
  region : Region l g
  inputs : Inputs c [] B
  y : At c [] (ySlot l) (form (witnessY l))
  code : ∀ j < g.program.len, read c.fields c.fixed [] (startPC l+j) = some (.lit (chip l j))
  constants : ∀ j < g.build.consts.length, ∀ a : FrR,
    window l.vk (coeff l j) = frWord a → At c [] (pool l + 32*j) (scalar a)

namespace Access

theorem active (h : Access l g B c) (hs : Storage l B d) (hr : Room l xs) :
    Inputs c xs B := by
  intro p hp
  have hi := hs.input _ hp
  refine hr.preserve ?_ hi.2.2.2.2 (h.inputs _ hp)
  exact ⟨hi.2.2.2.1,.inl hi.2.1⟩

theorem challenge (h : Access l g B c) (hs : Storage l B d) (hr : Room l xs) :
    At c xs (ySlot l) (form (witnessY l)) := by
  refine hr.preserve ?_ hs.challenge h.y
  exact ⟨.inl hs.second,.inl (by have := hs.second; have := hs.result; omega)⟩

theorem fetch (h : Access l g B c) (hs : Storage l B d) (hr : Room l xs)
    (hp : p < g.program.len) :
    read c.fields c.fixed xs (startPC l+p) = some (.lit (chip l p)) := by
  refine hr.past hs ?_ (h.code _ hp)
  have := h.region.guard hp
  have := hs.first
  have := hs.second
  unfold startPC
  omega

theorem constantAt (h : Access l g B c) (hs : Storage l B d) (hr : Room l xs)
    (hp : p < g.build.consts.length) {a : FrR} (he : window l.vk (coeff l p) = frWord a) :
    At c xs (pool l + 32*p) (scalar a) := by
  have hh := h.constants p hp a he
  rw [add_coeff] at hh ⊢
  refine hr.preserve ?_ ?_ hh
  · have := h.region.word hp
    have := hs.first
    have := hs.second
    have := hs.result
    unfold Free
    omega
  · have := hs.aligned
    unfold coeff
    omega

end Access

theorem lookup_in (h : Storage l B d) (hp : p ∈ B.addresses) :
    (inputFields l B).lookup p = some (Direct.Structured.load p) := by
  have hh := (h.input _ hp).2.2.1
  unfold Writes.Separate at hh
  rw [inputFields,List.lookup_cons,beq_eq_false_iff_ne.mpr (show p ≠ ySlot l by omega)]
  exact lookup_input hp

theorem no_input (h : Storage l B d) (hp : p < vkBase l + l.vk.len) :
    (inputFields l B).lookup p = none := by
  apply List.lookup_eq_none_iff.mpr
  intro a ha
  rw [bne_iff_ne]
  rcases List.mem_cons.mp ha with rfl|ha
  · have := h.first
    exact ne_of_lt (hp.trans_le this)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact ne_of_lt (hp.trans_le (h.input _ hi).1)

theorem window_in {i : Nat} (hi : i ∈ offsets l.vk g) :
    (windows l g).lookup (vkBase l + i) = some (window l.vk i) :=
  lookup_map (window l.vk) (loc := (vkBase l + ·)) (fun _ _ => Nat.add_left_cancel) hi

theorem window_out (hp : vkBase l + l.vk.len ≤ p) :
    (windows l g).lookup p = none := by
  apply List.lookup_eq_none_iff.mpr
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hb : i+32 ≤ l.vk.len := of_decide_eq_true (List.mem_filter.mp hi).2
  rw [bne_iff_ne]
  exact ne_of_gt (show vkBase l + i < p by omega)

theorem fixed (h : c.fixed.lookup p = some q) :
    read c.fields c.fixed [] p = some (.lit q) := by
  simp only [Vm.Execution.read,List.lookup_nil]
  rw [ite_eq_left (by right; simp),h]

def real (l : Vm.Plan) (g : PlannedQuotient) (B : Bindings) (pow : Bool) : Context :=
  ⟨pow,inputFields l B,windows l g⟩

theorem actual (h : Storage l B d) (hg : Region l g) (pow : Bool) :
    Access l g B (real l g B pow) := by
  refine ⟨hg,?_,?_,?_,?_⟩
  · intro p hp
    exact At.initial (h.input _ hp).2.2.2.2 (window_out (h.input _ hp).1) (lookup_in h hp)
  · exact At.initial h.challenge (window_out h.first) (by simp [real,inputFields])
  · intro i hi
    rw [startPC,Nat.add_assoc]
    exact fixed (window_in (hg.ops hi))
  · intro i hi a ha
    rw [add_coeff]
    exact ⟨_,fixed (window_in (hg.args hi)),ha.symm ▸ Represents.scalarValue a⟩

#assert_axioms Access.active [propext, Classical.choice, Quot.sound] native []
#assert_axioms Access.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Access.fetch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Access.constantAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_in [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms window_in [propext, Classical.choice, Quot.sound] native []
#assert_axioms window_out [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms actual [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

