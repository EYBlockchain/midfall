import Midfall.Compiler.Coverage.Vm.OptSums

/-! The inner matrix loop reads each coefficient at degree i+j and computes its complete weighted row while preserving the original write log. -/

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
variable {cp xp yp row col : Nat} {out : Value}

def matrixLocals (cp xp yp n : Nat) (out : Value) : Locals :=
  [("qc_coeffs",.lit (word cp)),("qc_xs",.lit (word xp)),("qc_ys",.lit (word yp)),
   ("qc_n",.lit (word (32*n))),("qc_out",out)]

def matrixState (cp xp yp n : Nat) (xs : Cells) (out : Value) : Machine :=
  ⟨withPrime (matrixLocals cp xp yp n out),xs⟩

def rowState (cp xp yp n row : Nat) (xs : Cells) (out x acc : Value) : Machine :=
  let σ := cursor "qc_i" row (matrixState cp xp yp n xs out)
  ⟨("qc_s",acc) :: ("qc_x",x) :: σ.vars,xs⟩

def rowBody : Block :=
  [letOne "qc_k" (load (add (.var "qc_coeffs") (add (.var "qc_i") (.var "qc_j")))),
   assign "qc_s" (Optimized.Emit.plus (.var "qc_s")
     (mul (.var "qc_k") (load (add (.var "qc_ys") (.var "qc_j")))))]

def rowLoop (cp xp yp n row : Nat) (ds bs : List Coeff) (xs : Cells) (out x : Value)
    (col : Nat) (s : Machine) : Prop :=
  ∃ acc, s = rowState cp xp yp n row xs out x acc ∧
    Interpret.Represents acc (partialSum (termAt ds bs row) col)

theorem rowStep (_h : Reads db c xs) (hc : Span c xs cp ds) (hb : Span c xs yp bs)
    (h₁ : ds.length = 2*n-1) (h₂ : bs.length = n)
    (hi : row < n) (hj : col < n)
    (hs : rowLoop cp xp yp n row ds bs xs out x col s) (sc : Stack) :
    ∃ t, rowLoop cp xp yp n row ds bs xs out x (col+1) t ∧
      Exec c sc (cursor "qc_j" col s) (.stmt (.block rowBody)) (cursor "qc_j" col t) 9 := by
  obtain ⟨acc,rfl,hacc⟩ := hs
  let σ := cursor "qc_j" col (rowState cp xp yp n row xs out x acc)
  have he : Eval c (rowBody :: sc) σ (add (.var "qc_i") (.var "qc_j"))
      (.lit (word (32*(row+col)))) 2 := by
    rw [Nat.mul_add]
    exact (Eval.at_local rfl).addNat (Eval.at_local rfl)
  have hp := (Eval.var (c := c) (sc := rowBody :: sc) (s := σ) (i := "qc_coeffs")
    (x := .lit (word cp)) rfl (by decide : 1 ≤ 2)).addNat he
  obtain ⟨k,hk,hv⟩ := index_legal hc (by omega) hp
  let τ : Machine := ⟨("qc_k",k) :: σ.vars,xs⟩
  have hw : Eval c (rowBody :: sc) τ (add (.var "qc_ys") (.var "qc_j"))
      (.lit (word (yp+32*col))) 2 := (Eval.at_local rfl).addNat (Eval.at_local rfl)
  have hy := index_legal hb (by omega) hw
  have hz := Computes.var (c := c) (sc := rowBody :: sc) (s := τ) (i := "qc_k") rfl
    (.of_repr hv) (by decide : 1 ≤ 3)
  have hg := hz.mul hy.computes (Eval.var (i := "qo_r") rfl (by decide))
  have hs := Computes.var (c := c) (sc := rowBody :: sc) (s := τ) (i := "qc_s") rfl
    (.of_repr hacc) (by decide : 1 ≤ 4)
  obtain ⟨y,hy',hq⟩ := hs.add hg.computes (Eval.var (i := "qo_r") rfl (by decide))
  let t := rowState cp xp yp n row xs out x y
  have hu := Exec.assign hy' (i := "qc_s")
    (vs := ("qc_k",k) :: (cursor "qc_j" col t).vars) rfl
  have hr := (Exec.letVal hk "qc_k").cons hu.single
  exact ⟨t,⟨y,rfl,by rw [partial_succ]; exact hq⟩,hr.scope⟩

theorem rowCalc (h : Reads db c xs) (hc : Span c xs cp ds) (hb : Span c xs yp bs)
    (h₁ : ds.length = 2*n-1) (h₂ : bs.length = n)
    (hi : row < n) (hn : n ≤ 32) (xp : Nat) (out x : Value) (sc : Stack) :
    ∃ y, Interpret.Represents y (partialSum (termAt ds bs row) n) ∧
      Exec c sc (rowState cp xp yp n row xs out x (.lit 0))
        (.stmt (eachWord "qc_j" (.var "qc_n") rowBody))
        (rowState cp xp yp n row xs out x y) 42 := by
  have hs : rowLoop cp xp yp n row ds bs xs out x 0
      (rowState cp xp yp n row xs out x (.lit 0)) := ⟨_,rfl,Interpret.Represents.zero⟩
  obtain ⟨t,⟨y,rfl,hy⟩,hr⟩ := each (c := c) (sc := sc)
    (i := "qc_j") (e := .var "qc_n") (body := rowBody) (d := 9) (by decide) (by omega) hs
    (by rintro _ _ _ ⟨_,rfl,_⟩; exact Eval.at_local rfl)
    (fun _ hj _ hs => rowStep h hc hb h₁ h₂ hi hj hs _)
    (by rintro _ ⟨_,rfl,_⟩; rfl)
  exact ⟨y,hy,hr.mono (by omega)⟩

#assert_axioms rowStep [propext, Classical.choice, Quot.sound] native []
#assert_axioms rowCalc [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
