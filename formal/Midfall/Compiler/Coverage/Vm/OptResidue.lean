import Midfall.Compiler.Coverage.Vm.OptInvoke

/-! Polynomial evaluation over the canonical and intermediate unreduced representatives used in optimized arithmetic. -/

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

/-- A compact subtraction may produce the representative r for zero. All
subsequent modular operations reduce it, including the gate weight. -/
def Residue (x : Value) (α : Coeff) : Prop :=
  (∀ w, x = .lit w → w.toNat ≤ r) ∧ form x.reduce = α

theorem Residue.of_repr (h : Interpret.Represents x α) : Residue x α := by
  refine ⟨?_,h.2⟩
  rintro w rfl
  have hc := h.1
  rw [Value.canonical] at hc
  split at hc
  · omega
  · contradiction

theorem Residue.subtract (h : Residue x α) :
    ∃ y, binary .sub (.lit modulus) x = some y ∧ Residue y (-α) := by
  rw [← h.2]
  cases x with
  | field X => exact ⟨.minus X,rfl,by intro _ hh; contradiction,rfl⟩
  | minus X =>
    refine ⟨.field X,rfl,by intro _ hh; contradiction,?_⟩
    rw [Value.reduce,Value.reduce,form,neg_neg]
  | lit w =>
    have le : w.toNat ≤ modulus.toNat := by rw [Vm.Execution.modulus_toNat]; exact h.1 w rfl
    refine ⟨.lit (modulus-w),rfl,?_,?_⟩
    · intro u hu
      obtain rfl := Value.lit.inj hu
      rw [BitVec.toNat_sub_of_le le,Vm.Execution.modulus_toNat]
      omega
    · rw [Value.reduce,Value.reduce,form,form,BitVec.toNat_sub_of_le le,Nat.cast_sub le,
        Vm.Execution.modulus_toNat,ZMod.natCast_self,zero_sub,Formal.scalar_neg]

theorem Residue.add (hx : Residue x α) (hy : Residue y β) :
    Interpret.Represents (.field (plus x.reduce y.reduce)) (α+β) :=
  ⟨rfl,by rw [Value.reduce,Formal.form_plus,hx.2,hy.2]⟩

theorem Residue.mul (hx : Residue x α) (hy : Residue y β) :
    Interpret.Represents (.field (Vm.Execution.times x.reduce y.reduce)) (α*β) :=
  ⟨rfl,by rw [Value.reduce,Formal.form_times,hx.2,hy.2]⟩

def Computes (c : Optimized.Context) (sc : Stack) (s : Machine)
    (e : Expr) (α : Coeff) (d : Nat) : Prop :=
  ∃ x, Eval c sc s e x d ∧ Residue x α

def Reduced (c : Optimized.Context) (sc : Stack) (s : Machine)
    (e : Expr) (α : Coeff) (d : Nat) : Prop :=
  ∃ x, Eval c sc s e x d ∧ Interpret.Represents x α

theorem Reduced.computes (h : Reduced c sc s e α d) : Computes c sc s e α d := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hx,.of_repr he⟩

theorem Reduced.mono (h : Reduced c sc s e α d) (hd : d ≤ k) : Reduced c sc s e α k := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hx.mono hd,he⟩

theorem Computes.mono (h : Computes c sc s e α d) (hd : d ≤ k) : Computes c sc s e α k := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hx.mono hd,he⟩

theorem Computes.lit (z : FrR) : Computes c sc s (num z.val) (scalar z) 1 :=
  ⟨_,Eval.literal _,.of_repr (Interpret.Represents.scalarValue z)⟩

theorem Computes.var (hx : localValue s.vars i = some x) (h : Residue x α) (hd : 1 ≤ d) :
    Computes c sc s (.var i) α d := ⟨x,Eval.var hx hd,h⟩

theorem Computes.add (ha : Computes c sc s a α d) (hb : Computes c sc s b β d)
    (hm : Eval c sc s e (.lit modulus) d) :
    Reduced c sc s (.builtin .addmod [a,b,e]) (α+β) (d+1) := by
  obtain ⟨x,hx,h₁⟩ := ha
  obtain ⟨y,hy,h₂⟩ := hb
  exact ⟨_,hx.addmod hy hm,h₁.add h₂⟩

theorem Computes.mul (ha : Computes c sc s a α d) (hb : Computes c sc s b β d)
    (hm : Eval c sc s e (.lit modulus) d) :
    Reduced c sc s (.builtin .mulmod [a,b,e]) (α*β) (d+1) := by
  obtain ⟨x,hx,h₁⟩ := ha
  obtain ⟨y,hy,h₂⟩ := hb
  exact ⟨_,hx.mulmod hy hm,h₁.mul h₂⟩

theorem Computes.sub (ha : Computes c sc s a α d) (hm : Eval c sc s e (.lit modulus) d) :
    Computes c sc s (.builtin .sub [e,a]) (-α) (d+1) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hv⟩ := he.subtract
  exact ⟨y,Eval.second hy hm hx,hv⟩

#assert_axioms Residue.of_repr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Residue.subtract [propext, Classical.choice, Quot.sound] native []
#assert_axioms Residue.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Residue.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reduced.computes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reduced.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.var [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.sub [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
