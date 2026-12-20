import Midfall.Compiler.Coverage.Vm.Control
import Midfall.Compiler.Coverage.Vm.Good

/-! The interpreter may keep a literal, an indeterminate field term, or an intermediate negative. Only canonical representations can be stored. Field arithmetic carries the exact polynomial independently of the representation. -/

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

def Represents (x : Value) (α : Formal.Algebra) : Prop :=
  x.canonical = some x.reduce ∧ form x.reduce = α

def Computes (c : Context) (s : Machine) (e : Expr) (α : Formal.Algebra) (d : Nat) : Prop :=
  ∃ x, Eval c s e x d ∧ Represents x α

namespace Represents

theorem field (X : Vm.Term) : Represents (.field X) (form X) := ⟨rfl,rfl⟩

theorem lit {q : U256} (h : q.toNat < r) : Represents (.lit q) (scalar q.toNat) :=
  ⟨by rw [Value.canonical,ite_eq_left h]; rfl,rfl⟩

theorem scalarValue (a : FrR) : Represents (.lit (frWord a)) (scalar a) := by
  have h := lit (frWord_toNat_lt r_bound a)
  rw [frWord_toNat r_bound,ZMod.natCast_zmod_val] at h
  exact h

theorem zero : Represents (.lit 0) 0 := by
  have h := scalarValue 0
  rw [Formal.scalar_zero] at h
  exact h

theorem one : Represents (.lit 1) 1 := by
  have h := scalarValue 1
  rw [Formal.scalar_one] at h
  exact h

theorem add (ha : Represents x α) (hb : Represents y β) :
    Represents (.field (plus x.reduce y.reduce)) (α + β) :=
  ⟨rfl,by rw [Value.reduce,Formal.form_plus,ha.2,hb.2]⟩

theorem mul (ha : Represents x α) (hb : Represents y β) :
    Represents (.field (times x.reduce y.reduce)) (α * β) :=
  ⟨rfl,by rw [Value.reduce,Formal.form_times,ha.2,hb.2]⟩

theorem minus (h : Represents x α) :
    ∃ w, binary .sub (.lit modulus) x = some w ∧ form w.reduce = -α := by
  rw [← h.2]
  cases x with
  | minus => cases h.1
  | field X => exact ⟨.minus X,rfl,rfl⟩
  | lit w =>
    have hw : w.toNat < r := by
      have := h.1
      rw [Value.canonical] at this
      split at this
      · assumption
      contradiction
    have le : w.toNat ≤ modulus.toNat := by rw [modulus_toNat]; omega
    refine ⟨.lit (modulus-w),rfl,?_⟩
    rw [Value.reduce,Value.reduce,form,form,BitVec.toNat_sub_of_le le,Nat.cast_sub le,
      modulus_toNat,ZMod.natCast_self,zero_sub,Formal.scalar_neg]

end Represents

namespace Computes

theorem mono (h : Computes c s e α d) (hd : d ≤ k) : Computes c s e α k := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,hx.mono hd,he⟩

theorem rewrite (h : Computes c s e α d) (he : α = β) : Computes c s e β d := he ▸ h

theorem lit (v : FrR) : Computes c s (num (frWord v).toNat) (scalar v) 1 := by
  have h := Eval.literal (c := c) (s := s) (frWord v).toNat
  rw [word,BitVec.ofNat_toNat] at h
  exact ⟨_,h,Represents.scalarValue v⟩

theorem cell (hp : p < 2^256) (hr : read c.fields c.fixed s.writes p = some x)
    (hx : Represents x α) : Computes c s (.builtin .mload [num p]) α 2 :=
  ⟨_,Eval.cell hp hr,hx⟩

theorem plus (ha : Computes c s a α d) (hb : Computes c s b β d)
    (he : Eval c s e (.lit modulus) d) :
    Computes c s (.builtin .addmod [a,b,e]) (α+β) (d+1) := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  exact ⟨_,hx.addmod hy he,hx'.add hy'⟩

theorem times (ha : Computes c s a α d) (hb : Computes c s b β d)
    (he : Eval c s e (.lit modulus) d) :
    Computes c s (.builtin .mulmod [a,b,e]) (α*β) (d+1) := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  exact ⟨_,hx.mulmod hy he,hx'.mul hy'⟩

theorem neg (ha : Computes c s a α d) (he : Eval c s e (.lit modulus) d) :
    Computes c s (.builtin .addmod [num 0,.builtin .sub [e,a],e]) (-α) (d+2) := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨z,hz,hz'⟩ := hx'.minus
  have h0 : Eval c s (num 0) (.lit 0) (d+1) := (Eval.literal 0).mono (by omega)
  refine ⟨_,h0.addmod (Eval.second hz he hx) (he.mono (by omega)),rfl,?_⟩
  change form (Vm.Execution.plus (Value.lit 0).reduce z.reduce) = -α
  rw [Formal.form_plus,Represents.zero.2,hz',zero_add]

end Computes

#assert_axioms Represents.field [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.scalarValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Represents.minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.rewrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.times [propext, Classical.choice, Quot.sound] native []
#assert_axioms Computes.neg [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

