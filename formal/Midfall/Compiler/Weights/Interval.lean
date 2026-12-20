import Midfall.Compiler.Weights.Memory
import Midfall.Compiler.Opening.ScalarExec

/-! Exact byte ranges for the two Lagrange sweeps and the Montgomery
batch inversion. Bounds are half-open. Scratch is allowed to meet the
denominators exactly at their common boundary. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

variable {s t u : EvmState} {p q a b : Nat} {x : FrR} {xs ys : List FrR}

structure Writes (s t : EvmState) (lo hi : Nat) : Prop extends Frame s t where
  outside : ∀ i, i < lo ∨ hi ≤ i → t.memory i = s.memory i

theorem Writes.refl (s : EvmState) (lo hi : Nat) : Writes s s lo hi :=
  ⟨Frame.refl _, fun _ _ => rfl⟩

theorem Writes.trans (h : Writes s t a b) (k : Writes t u a b) : Writes s u a b :=
  ⟨h.toFrame.trans k.toFrame, fun i hi => (k.outside i hi).trans (h.outside i hi)⟩

theorem Writes.widen (h : Writes s t p q) (hl : a ≤ p) (hh : q ≤ b) : Writes s t a b :=
  ⟨h.toFrame, fun i hi => h.outside i (by omega)⟩

theorem Writes.merge (h : Writes s t a p) (k : Writes t u p b) (hl : a ≤ p) (hh : p ≤ b) :
    Writes s u a b := (h.widen le_rfl hh).trans (k.widen hl le_rfl)

theorem Writes.touch (s : EvmState) (lo hi p : Nat) :
    Writes s (touchMemory s p 32) lo hi :=
  ⟨⟨Yul.Bridge.WorldEq.refl _, rfl, rfl⟩, fun _ _ => rfl⟩

theorem Writes.put (s : EvmState) (p : Nat) (x : U256) :
    Writes s (store s p x) p (p+32) := by
  refine ⟨⟨Yul.Bridge.WorldEq.refl _, rfl, rfl⟩, ?_⟩
  intro i hi
  exact ite_eq_right (show ¬ (p ≤ i ∧ i < p+32) by omega)

theorem Writes.word (h : Writes s t p q) (hd : a+32 ≤ p ∨ q ≤ a) : heap t a = heap s a :=
  Yul.Word.loadWord_congr _ _ _ fun i hi => h.outside (a+i) (by omega)

theorem Writes.bytes (h : Writes s t p q) {n : Nat} (hd : a+n ≤ p ∨ q ≤ a) :
    bytesAt t a n = bytesAt s a n := by
  unfold bytesAt readBytes
  congr 2
  exact List.map_congr_left fun i hi => h.outside (a+i) (by have := List.mem_range.mp hi; omega)

theorem Writes.preserve (h : Writes s t p q) (hd : a+32*xs.length ≤ p ∨ q ≤ a)
    (hs : stored s a xs) : stored t a xs := by
  intro i v hi
  have := List.getElem?_eq_some_iff.mp hi
  obtain ⟨_,_⟩ := this
  exact (h.word (by omega)).trans (hs i v hi)

theorem Writes.cell (s : EvmState) {p : Nat} {x : U256} : heap (store s p x) p = x :=
  Yul.Word.loadWord_storeWord_same _ _ _

@[simp] theorem stored_nil (s : EvmState) (p : Nat) : stored s p [] := by
  intro i x h
  simp at h

theorem stored_cons : stored s p (x::xs) ↔ heap s p = frWord x ∧ stored s (p+32) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 x (by simp), ?_⟩
    intro i v hi
    rw [show p+32+32*i = p+32*(i+1) by omega]
    exact h (i+1) v (by simpa using hi)
  · rintro ⟨hx,ht⟩ (_|i) v hv
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      simpa [← hv]
    · rw [show p+32*(i+1) = p+32+32*i by omega]
      exact ht i v (by simpa using hv)

theorem stored_append : stored s p (xs ++ ys) ↔
    stored s p xs ∧ stored s (p + 32*xs.length) ys := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, stored_cons, ih, stored_cons, List.length_cons, and_assoc,
      show p+32+32*xs.length = p+32*(xs.length+1) by omega]

theorem stored_snoc : stored s p (xs ++ [x]) ↔
    stored s p xs ∧ heap s (p+32*xs.length) = frWord x := by
  rw [stored_append, stored_cons, and_iff_left (stored_nil _ _)]

theorem stored.touch (h : stored s p xs) (a : Nat) : stored (touchMemory s a 32) p xs := h

def Instances (s : EvmState) (p : Nat) (xs : List FrR) : Prop :=
  ∀ i v, xs[i]? = some v → wordFrom s.env.calldata (p + 32*i) = frWord v

theorem Instances.frame (h : Instances s p xs) (hf : Frame s t) : Instances t p xs := by
  unfold Instances
  rw [hf.env]
  exact h

theorem Instances.cons (h : Instances s p (x::xs)) :
    wordFrom s.env.calldata p = frWord x ∧ Instances s (p+32) xs := by
  refine ⟨by simpa using h 0 x (by simp), ?_⟩
  intro i v hi
  rw [show p+32+32*i = p+32*(i+1) by omega]
  exact h (i+1) v (by simpa using hi)

#assert_axioms Writes.preserve [propext, Quot.sound] native []
#assert_axioms stored_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms stored_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Instances.cons [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

