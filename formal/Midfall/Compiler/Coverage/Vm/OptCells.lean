import Midfall.Compiler.Coverage.Vm.OptResidue

/-! Memory loads and stores for the optimized symbolic interpreter, with explicit word bounds and canonical stored values. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned.Script

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR)
open YulSemantics.EVM (U256 Op evm)
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus
  unary binary ternary read arguments plus times effect update popScope restore)
open Direct (num word Build Layout Tree Write)
open Direct.Structured (Bindings Output)
open Formal (form scalar)
open Optimized (Stack run step one evaluate testWord localValue bindOne assignOne discard invoke
  initial outputs find scopeFind)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Optimized.Emit (letOne assign load put add mul neg eachWord modulusAt)
open Interpret (nat_word)
variable {j' h : Nat} {X Y : Vm.Term}

abbrev asContext (c : Optimized.Context) : Vm.Execution.Context := ⟨false,c.fields,c.fixed⟩

abbrev At (c : Optimized.Context) (xs : Cells) (p : Nat) (α : Coeff) :=
  Interpret.At (asContext c) xs p α

theorem At.expr (hr : At c s.writes p α) (hp : p < 2^256) :
    Reduced c sc s (load (num p)) α 2 := by
  obtain ⟨x,hx,hv⟩ := hr
  exact ⟨x,Eval.cell hp hx,hv⟩

theorem At.atExpr (hr : At c s.writes p α) (ha : Eval c sc s a (.lit (word p)) d)
    (hp : p < 2^256) : Reduced c sc s (load a) α (d+1) := by
  obtain ⟨x,hx,hv⟩ := hr
  exact ⟨x,ha.loadNat hp hx,hv⟩

theorem Reduced.store (h : Reduced c sc s e α d) (ha : Eval c sc s a (.lit (word p)) d)
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    ∃ X : Vm.Term, form X = α ∧ Exec c sc s (.stmt (put a e))
      ⟨s.vars,(p,X) :: s.writes⟩ (d+1) := by
  obtain ⟨x,hx,hv⟩ := h
  exact ⟨x.reduce,hv.2,Exec.store ha hx (nat_word (by omega)) hv.1 hp hb⟩

theorem Reduced.put (h : Reduced c sc s e α d) (hd : 1 ≤ d)
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    ∃ X : Vm.Term, form X = α ∧ Exec c sc s (.stmt (Optimized.Emit.put (num p) e))
      ⟨s.vars,(p,X) :: s.writes⟩ (d+1) :=
  h.store (Eval.imm _ hd) hp hb

theorem Computes.neg (ha : Computes c sc s a α d) (hm : Eval c sc s e (.lit modulus) d) :
    Reduced c sc s (.builtin .addmod [num 0,.builtin .sub [e,a],e]) (-α) (d+2) := by
  have h0 : Computes c sc s (num 0) 0 (d+1) :=
    ⟨_,Eval.imm _ (by omega),.of_repr Interpret.Represents.zero⟩
  have hh := h0.add (ha.sub hm) (hm.mono (Nat.le_succ _))
  rwa [zero_add] at hh

#assert_axioms At.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.atExpr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reduced.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reduced.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.neg [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
