import Midfall.Compiler.Coverage.Vm.Represent

/-! Every typed callback expression evaluates over the same canonical symbolic inputs, and an aligned store preserves all other aligned words. -/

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

def At (c : Context) (xs : Cells) (p : Nat) (α : Formal.Algebra) : Prop :=
  ∃ x, read c.fields c.fixed xs p = some x ∧ Represents x α

def Inputs (c : Context) (xs : Cells) (B : Bindings) : Prop :=
  ∀ p ∈ B.addresses, At c xs p (form (.load (0,p)))

namespace At

theorem rewrite (h : At c xs p α) (he : α = β) : At c xs p β := he ▸ h

theorem get (h : xs.lookup p = some X) (he : form X = α) : At c xs p α := by
  exact ⟨.field X,by rw [Vm.Execution.read,h],rfl,he⟩

theorem put (he : form X = α) : At c ((p,X) :: xs) p α :=
  get (by simp) he

theorem frame (h : At c xs p α) (hp : p % 32 = 0) (hne : p ≠ k) (Y : Vm.Term) :
    At c ((k,Y) :: xs) p α := by
  have E : read c.fields c.fixed ((k,Y) :: xs) p = read c.fields c.fixed xs p := by
    simp only [Vm.Execution.read,List.lookup_cons,beq_eq_false_iff_ne.mpr hne,hp,true_or,ite_true]
  exact h.imp fun _ hx => ⟨E.trans hx.1,hx.2⟩

theorem expr (h : At c s.writes p α) (hp : p < 2^256) :
    Computes c s (.builtin .mload [num p]) α 2 := by
  obtain ⟨x,hx,hv⟩ := h
  exact Computes.cell hp hx hv

theorem atExpr (h : At c s.writes p α) (ha : Eval c s a (.lit q) d)
    (he : q.toNat = p) : Computes c s (.builtin .mload [a]) α (d+1) := by
  subst p
  obtain ⟨x,hx,hv⟩ := h
  exact ⟨x,Eval.load ha hx,hv⟩

end At

theorem Computes.store (h : Computes c s e α d) (ha : Eval c s a (.lit q) d)
    (hq : q.toNat = p) (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    ∃ X : Vm.Term, form X = α ∧ Exec c s (.stmt (.exprStmt (.builtin .mstore [a,e])))
      ⟨s.vars,(p,X) :: s.writes⟩ (d+1) := by
  obtain ⟨x,hx,hv⟩ := h
  exact ⟨x.reduce,hv.2,Exec.store ha hx hq hv.1 hp hb⟩

theorem Computes.put (h : Computes c s e α d) (hd : 1 ≤ d)
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    ∃ X : Vm.Term, form X = α ∧ Exec c s (.stmt (.exprStmt (.builtin .mstore [num p,e])))
      ⟨s.vars,(p,X) :: s.writes⟩ (d+1) := by
  obtain ⟨x,hx,hv⟩ := h
  exact ⟨x.reduce,hv.2,Exec.mstore hd hx hv.1 hp hb⟩

theorem Inputs.frame (h : Inputs c xs B) (ha : ∀ p ∈ B.addresses, p % 32 = 0)
    (hk : k ∉ B.addresses) (Y : Vm.Term) :
    Inputs c ((k,Y) :: xs) B :=
  fun p hp => (h _ hp).frame (ha _ hp) (by rintro rfl; contradiction) Y

theorem prime (hd : 1 ≤ d) : Eval c s (num r) (.lit modulus) d :=
  (Eval.literal r).mono hd

open Writes (depth)

theorem Inputs.eval (h : Inputs c s.writes B) (hx : covered B X = true) :
    Computes c s (asTree X).emit (form X) (depth (asTree X)) := by
  induction X with
  | lit v => exact Computes.lit v
  | load u =>
    obtain ⟨i,p⟩ := u
    obtain ⟨rfl,hp,hm⟩ := of_decide_eq_true
      (show decide (i = 0 ∧ p < 2^256 ∧ p ∈ B.addresses) = true from hx)
    exact (h _ hm).expr hp
  | add X Y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hx
    exact Computes.plus ((ih hx).mono (le_max_left _ (depth (asTree Y))))
      ((jh hy).mono (le_max_right _ _)) (prime ((Writes.positive _).trans (le_max_left _ _)))
  | mul X Y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hx
    exact Computes.times ((ih hx).mono (le_max_left _ (depth (asTree Y))))
      ((jh hy).mono (le_max_right _ _)) (prime ((Writes.positive _).trans (le_max_left _ _)))
  | neg X ih => exact Computes.neg (ih hx) (prime (Writes.positive _))

theorem Inputs.compute (h : Inputs c s.writes B) (hx : Writes.Good B d X) :
    Computes c s (asTree X).emit (form X) d := (h.eval hx.1).mono hx.2

#assert_axioms At.rewrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.atExpr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Inputs.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Inputs.eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Inputs.compute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

