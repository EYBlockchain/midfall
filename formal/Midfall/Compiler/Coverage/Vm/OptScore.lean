import Midfall.Compiler.Coverage.Vm.OptMemory

/-! The ascending power table gives each gate the same weight as the native Horner fold, including unused buckets and the subsequent argument terms. -/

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
  {j : Stmt} {body pre tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Optimized.Emit (letOne assign load put add mul neg eachWord modulusAt)
open Interpret (nat_word)
variable {j' h : Nat} {X Y : Vm.Term}
open Optimized.Emit (Stats Generated identityName)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List Expr}
  {fs : Block} {fn : String} {ps rs : List String}
open Optimized.Emit (zeroWords powerHelper sumHelper argumentDecl)
open CompactDirect (convolution)
variable {rows : Direct.Gates} {r₀ : Direct.Identity FrR}
variable {as bs ds : List Coeff} {m : Nat}
variable {cp xp yp row col : Nat} {out : Value}
open Direct.Structured (start modified Supported)
open Optimized (context consts Allowed)
variable {l : Vm.Plan} {u₀ : FrR} {bucket bucket' : Option Nat}
open Interpret (Written)
open Vm.Execution (vkBase)
open Direct (pool)
open Syntax.Access (OptimizerInput)
open Vm.Execution (Stream horner nativeRows)
variable {A A' : Option Nat → Coeff} {τ : Stream} {ts : List Vm.Term}

noncomputable def batch := form start

noncomputable def score (i : Option Nat) (τ : Stream) := form (horner i start τ)

noncomputable def credit (b : Option Nat) (v : Coeff) (j : Nat) (i : Option Nat) :=
  if b = i then batch ^ j * v else 0

noncomputable def post (A : Option Nat → Coeff) (τ : Stream) :=
  fun i => A i + score i τ

theorem fold_score (i : Option Nat) (τ : Stream) (X : Vm.Term) :
    form (τ.foldl (Vm.Execution.advance i start) X) =
      form X * batch ^ τ.length + score i τ := by
  induction τ generalizing X with
  | nil => simp [score,horner,form]
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    conv => rhs; rhs; unfold score horner; rw [List.foldl_cons,ih]
    simp only [Vm.Execution.advance,Formal.form_plus,Formal.form_times,List.length_cons,
      batch,form,Formal.scalar_zero]
    ring

theorem score_cons (i b : Option Nat) (τ : Stream) (X : Vm.Term) :
    score i ((b,X) :: τ) = credit b (form X) τ.length i + score i τ := by
  unfold score horner
  rw [List.foldl_cons,fold_score]
  simp only [Vm.Execution.advance,Formal.form_plus,Formal.form_times,form,Formal.scalar_zero,
    zero_mul,zero_add]
  by_cases hb : b = i <;> simp [credit,hb,form,score,horner,mul_comm]

theorem post_cons (A : Option Nat → Coeff) (b : Option Nat) (τ : Stream) (X : Vm.Term) :
    post A ((b,X) :: τ) =
      post (fun i => A i + credit b (form X) τ.length i) τ := by
  funext i
  rw [post,score_cons,post,add_assoc]

theorem post_append (A : Option Nat → Coeff) (τ : Stream) (b : Option Nat)
    (X : Vm.Term) (us : Stream) :
    post A (((b,X) :: τ) ++ us) =
      post (fun i => A i + credit b (form X) (τ.length+us.length) i) (τ ++ us) := by
  rw [List.cons_append,post_cons,List.length_append]

theorem post_nil (A : Option Nat → Coeff) : post A [] = A := by
  funext i
  simp [post,score,horner,form]

#assert_axioms fold_score [propext, Classical.choice, Quot.sound] native []
#assert_axioms score_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms post_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms post_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms post_nil [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
