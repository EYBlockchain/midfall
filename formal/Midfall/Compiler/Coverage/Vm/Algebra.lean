import Midfall.Compiler.DirectFamilies.Compare
import Midfall.Compiler.VmExecution.Data

/-! The symbolic quotient is a formal polynomial over independent memory addresses. Monomials are indexed by multisets, preserving multiplicity when a slot occurs repeatedly. This proof does not require function extensionality of finite-field polynomials. -/

set_option autoImplicit false

noncomputable section

namespace Midfall.CheckedGenerator.Coverage.Formal

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct.Structured
open Vm.Poly (Factors SumOfProducts expand)
open Vm.Execution (plus times)
open AddMonoidAlgebra (single)


abbrev Var := Nat × Nat
abbrev Monomial := Multiset Var
abbrev Algebra := AddMonoidAlgebra FrR Monomial

def scalar (c : FrR) : Algebra := single 0 c

@[simp] theorem scalar_zero : scalar 0 = 0 := AddMonoidAlgebra.single_zero _
@[simp] theorem scalar_one : scalar 1 = 1 := AddMonoidAlgebra.one_def.symm
@[simp] theorem scalar_add (x y : FrR) : scalar (x+y) = scalar x + scalar y :=
  AddMonoidAlgebra.single_add _ _ _
@[simp] theorem scalar_neg (x : FrR) : scalar (-x) = -scalar x :=
  AddMonoidAlgebra.single_neg _ _
@[simp] theorem scalar_mul (x y : FrR) : scalar (x*y) = scalar x * scalar y := by
  rw [scalar,scalar,scalar,AddMonoidAlgebra.single_mul_single,zero_add]

def form : Vm.Term → Algebra
  | .lit c => scalar c
  | .load u => single {u} 1
  | .add x y => form x + form y
  | .mul x y => form x * form y
  | .neg x => -form x

@[simp] theorem form_plus (x y : Vm.Term) : form (plus x y) = form x + form y := by
  unfold plus
  split <;> (try split_ifs) <;> simp_all [form]

@[simp] theorem form_times (x y : Vm.Term) : form (times x y) = form x * form y := by
  unfold times
  split <;> (try split_ifs) <;> simp_all [form]

def entry (p : Sparse.Entry) : Algebra := single (p.1 : Monomial) p.2

def total (ps : SumOfProducts) : Algebra := (ps.map entry).sum

theorem nil : total [] = 0 := rfl

theorem cons (p : Sparse.Entry) (ps : SumOfProducts) :
    total (p :: ps) = entry p + total ps := by
  rw [total,List.map_cons,List.sum_cons,total]

theorem perm {ps qs : SumOfProducts} (h : ps.Perm qs) : total ps = total qs :=
  (h.map entry).sum_eq

theorem append (ps qs : SumOfProducts) : total (ps ++ qs) = total ps + total qs := by
  simp only [total,List.map_append,List.sum_append]

theorem scale (ks : Factors) (a : FrR) (ps : SumOfProducts) :
    total (Vm.Poly.scale ks a ps) = entry (ks,a) * total ps := by
  induction ps with
  | nil => rw [Vm.Poly.scale,List.map_nil,nil,mul_zero]
  | cons p ps ih =>
    rcases p with ⟨ls,b⟩
    rw [Vm.Poly.scale,List.map_cons,cons,cons,mul_add]
    rw [Vm.Poly.scale] at ih
    rw [ih]
    simp only [entry,AddMonoidAlgebra.single_mul_single,Multiset.coe_add]

theorem multiply (ps qs : SumOfProducts) :
    total (Vm.Poly.multiply ps qs) = total ps * total qs := by
  induction ps with
  | nil => rw [nil,zero_mul]; rfl
  | cons p ps ih =>
    rcases p with ⟨ks,a⟩
    rw [Vm.Poly.multiply,List.flatMap_cons,append,scale,cons,add_mul]
    rw [Vm.Poly.multiply] at ih
    rw [ih]

theorem expansion (t : Vm.Term) : total (expand t) = form t := by
  induction t with
  | lit c => rw [expand,cons,nil,add_zero,entry,form]; rfl
  | load u => rw [expand,cons,nil,add_zero,entry,form]; rfl
  | add x y ih jh => rw [expand,append,form,ih,jh]
  | mul x y ih jh => rw [expand,multiply,form,ih,jh]
  | neg x ih =>
    rw [expand,scale,ih,form,show entry ([],(-1:FrR)) = scalar (-1) from rfl,scalar_neg,
      scalar_one,neg_one_mul]

#assert_axioms scalar_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms form_plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms form_times [propext, Classical.choice, Quot.sound] native []
#assert_axioms cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms append [propext, Classical.choice, Quot.sound] native []
#assert_axioms scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms multiply [propext, Classical.choice, Quot.sound] native []
#assert_axioms expansion [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Formal

