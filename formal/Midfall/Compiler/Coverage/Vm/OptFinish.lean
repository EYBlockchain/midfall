import Midfall.Compiler.Coverage.Vm.OptTermRun

/-! The final store computes the negative main bucket, preserves every selector and gives exactly the normalized polynomials expected by the arithmetic checker. -/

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
open Writes (Good Suitable)

open Optimized (matchesAt checkedSlot)
open Optimized.Emit (finish)

theorem finalStore (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (vs : Locals) (sc : Stack) :
    ∃ X, form X = -(A none) ∧ Exec (context db B) sc ⟨vs,xs⟩
      (.stmt (finish db)) ⟨vs,(db.dest,X) :: xs⟩ 8 := by
  let code := [modulusAt db.layout,put (num db.dest) (neg (load (num db.layout.state)))]
  let c := context db B
  let σ : Machine := ⟨withPrime vs,xs⟩
  have hw := h.bounds.addresses.main.2
  have ht := hb.buckets none List.mem_cons_self
  have hh := At.expr (c := c) (sc := code :: sc) (s := σ) ht.read (by change db.layout.state < _; omega)
  have he := hh.computes.neg (Eval.var (i := "qo_r") rfl (by decide))
  obtain ⟨X,hx,hr⟩ := he.put (by decide) h.image.result_free.1 h.image.result_free.2.1
  have hg := ((h.reads hb.internal).modulus (code :: sc) vs).cons hr.single
  have hm : popScope (⟨vs,xs⟩ : Machine) ⟨withPrime vs,(db.dest,X) :: xs⟩ =
      ⟨vs,(db.dest,X) :: xs⟩ := by simp [popScope,withPrime,restore]
  exact ⟨X,hx,hm ▸ hg.scope⟩

theorem checked (hx : Written xs p (form X)) : checkedSlot xs p X = true := by
  obtain ⟨u,hu,he⟩ := hx
  rw [checkedSlot,hu]
  exact Formal.complete he

theorem finishRun (h : Geometry l db B O fs)
    (hb : Board db xs db.layout.count
      (fun i => score i (nativeRows B.input db.gs O))) (vs : Locals) (sc : Stack) :
    ∃ ys, Allowed db ys ∧ matchesAt db B O ys = true ∧
      Exec (context db B) sc ⟨vs,xs⟩ (.stmt (finish db)) ⟨vs,ys⟩ 8 := by
  obtain ⟨X,hx,hr⟩ := finalStore h hb vs sc
  refine ⟨_,?_,?_,hr⟩
  · exact List.forall_mem_cons.mpr ⟨.inr (.inr rfl),hb.internal.allowed⟩
  · simp only [matchesAt,Bool.and_eq_true,List.all_eq_true]
    refine ⟨checked (Written.push hx),?_⟩
    intro i hi
    have hh := (Layout.bucket_internal hi).apart h.image.result_free
    unfold Direct.Apart at hh
    exact checked ((hb.buckets i hi).frame (by omega))

#assert_axioms finalStore [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms finishRun [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
