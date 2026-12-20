import Midfall.Compiler.Coverage.Vm.OptSums

/-! Execution of the shared dot helper from the actual declaration, through every memory read and cursor update, to the returned field value. -/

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
open Optimized.Emit (Stats Generated identityName)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List Expr}
  {fs : Block} {fn : String} {ps rs : List String}
open Optimized.Emit (zeroWords powerHelper sumHelper argumentDecl)
open CompactDirect (convolution)
variable {rows : Direct.Gates} {r₀ : Direct.Identity FrR}
variable {as bs ds : List Coeff} {m : Nat}

def dotLocals (p q n : Nat) (x : Value) : Locals :=
  [("qo_coeffs",.lit (word p)),("qo_vec",.lit (word q)),("qo_n",.lit (word (32*n))),("qo_out",x)]

def dotState (p q n : Nat) (xs : Cells) (x : Value) : Machine :=
  ⟨withPrime (dotLocals p q n x),xs⟩

def dotBody : Block :=
  [assign "qo_out" (Optimized.Emit.plus (.var "qo_out")
    (mul (load (add (.var "qo_coeffs") (.var "qo_i")))
      (load (add (.var "qo_vec") (.var "qo_i")))))]

def DotLoop (p q n : Nat) (as bs : List Coeff) (xs : Cells) (j : Nat) (s : Machine) : Prop :=
  ∃ x, s = dotState p q n xs x ∧ Interpret.Represents x (partialSum (dotAt as bs) j)

theorem dotStep (_h : Reads db c xs) (ha : Span c xs p as) (hb : Span c xs m bs)
    (h₁ : as.length = n) (h₂ : bs.length = n)
    (hj : j' < n) (hs : DotLoop p m n as bs xs j' s) (sc : Stack) :
    ∃ t, DotLoop p m n as bs xs (j'+1) t ∧
      Exec c sc (cursor "qo_i" j' s) (.stmt (.block dotBody)) (cursor "qo_i" j' t) 8 := by
  obtain ⟨v,rfl,hv⟩ := hs
  let σ := cursor "qo_i" j' (dotState p m n xs v)
  have hi := cursor_var (c := c) (sc := dotBody :: sc) "qo_i" j' (dotState p m n xs v)
  have hcx := (Eval.at_local (c := c) (sc := dotBody :: sc) (s := σ) (i := "qo_coeffs")
    (x := .lit (word p)) rfl).addNat hi
  have hcy := (Eval.at_local (c := c) (sc := dotBody :: sc) (s := σ) (i := "qo_vec")
    (x := .lit (word m)) rfl).addNat hi
  have hx := index_legal ha (by omega) hcx
  have hy := index_legal hb (by omega) hcy
  have hp := hx.computes.mul hy.computes (Eval.var (i := "qo_r") rfl (by decide))
  have ho := Computes.var (c := c) (sc := dotBody :: sc) (s := σ) (i := "qo_out") rfl
    (.of_repr hv) (by decide : 1 ≤ 4)
  obtain ⟨y,hy',he⟩ := ho.add hp.computes (Eval.var (i := "qo_r") rfl (by decide))
  let t := dotState p m n xs y
  have hu := Exec.assign hy' (i := "qo_out") (vs := (cursor "qo_i" j' t).vars) rfl
  exact ⟨t,⟨y,rfl,by rw [partial_succ]; exact he⟩,hu.single.same rfl⟩

theorem dotCalc (h : Reads db c xs) (ha : Span c xs p as) (hb : Span c xs m bs)
    (h₁ : as.length = n) (h₂ : bs.length = n) (hn : n ≤ 256) (sc : Stack) :
    ∃ out, Interpret.Represents out (Tuned.inner as bs) ∧
      Exec c sc ⟨dotLocals p m n (.lit 0),xs⟩
        (.stmt (.block [modulusAt db.layout,eachWord "qo_i" (.var "qo_n") dotBody]))
        ⟨dotLocals p m n out,xs⟩ 268 := by
  let code := [modulusAt db.layout,eachWord "qo_i" (.var "qo_n") dotBody]
  have hi : DotLoop p m n as bs xs 0 (dotState p m n xs (.lit 0)) :=
    ⟨_,rfl,Interpret.Represents.zero⟩
  have hh := each (c := c) (sc := code :: sc) (i := "qo_i") (e := .var "qo_n")
    (body := dotBody) (d := 8) (by decide) (by omega) hi
    (by rintro _ _ _ ⟨_,rfl,_⟩; exact Eval.at_local rfl)
    (fun _ hj _ hs => dotStep h ha hb h₁ h₂ hj hs _)
    (by rintro _ ⟨_,rfl,_⟩; rfl)
  obtain ⟨t,⟨out,rfl,ho⟩,hr⟩ := hh
  rw [inner_eq h₁ h₂] at ho
  have hg := (h.modulus (code :: sc) (dotLocals p m n (.lit 0))).cons hr.single
  exact ⟨out,ho,hg.scope.mono (by omega)⟩

theorem dotCall (hf : Named sc (sumHelper db.layout)) (h : Reads db c xs)
    (ha : Span c xs p as) (hb : Span c xs m bs)
    (h₁ : as.length = n) (h₂ : bs.length = n) (hn : n ≤ 256) :
    ∃ y, Interpret.Represents y (Tuned.inner as bs) ∧
      Call c sc xs "qo_sum_exprs" [.lit (word p),.lit (word m),.lit (word (32*n))] [y] xs 268 := by
  obtain ⟨inner,hf⟩ := hf
  obtain ⟨out,hv,he⟩ := dotCalc h ha hb h₁ h₂ hn inner
  exact ⟨out,hv,Call.of_block (vals := [.lit (word p),.lit (word m),.lit (word (32*n))])
    (results := [out]) hf rfl he rfl⟩

#assert_axioms dotStep [propext, Classical.choice, Quot.sound] native []
#assert_axioms dotCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms dotCall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
