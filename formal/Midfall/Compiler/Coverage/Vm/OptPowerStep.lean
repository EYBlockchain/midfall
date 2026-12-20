import Midfall.Compiler.Coverage.Vm.OptSetup

/-! A step of each generated power-table loop writes the current prefix power, multiplies by the live challenge and advances the chosen cursor. -/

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

theorem powerIndex (db : Build) (compact : Bool) (j : Nat) (y x : Value) (xs : Cells) :
    Eval c sc (powerMachine db compact j y x xs) (.var (indexName compact))
      (.lit (word (indexWord db compact j))) 1 := by
  apply Eval.at_local
  cases compact <;> rfl

theorem powerAddress (db : Build) (compact : Bool) (j : Nat) (y x : Value) (xs : Cells) :
    Eval c sc (powerMachine db compact j y x xs) (powerAddr db compact)
      (.lit (word (db.layout.power j))) 2 := by
  cases compact with
  | false =>
    have he := (Eval.literal (db.layout.power 0)).addNat
      (powerIndex (c := c) (sc := sc) db false j y x xs)
    have hh : db.layout.power 0 + indexWord db false j = db.layout.power j := by
      simp [Layout.power,indexWord]
    rw [hh] at he
    exact he
  | true => exact (powerIndex db true j y x xs).mono (by decide)

theorem powerNext (db : Build) (compact : Bool) (j : Nat) (y x : Value) (xs : Cells) :
    Exec c sc (powerMachine db compact j y x xs)
      (.stmt (.block (advance (indexName compact))))
      (powerMachine db compact (j+1) y x xs) 5 := by
  have hh := (powerIndex (c := c) (sc := advance (indexName compact) :: sc)
    db compact j y x xs).addNat (Eval.literal 32)
  have he : indexWord db compact j + 32 = indexWord db compact (j+1) := by
    cases compact <;> simp only [indexWord,Layout.power,Bool.false_eq_true,ite_true,ite_false] <;> omega
  rw [he] at hh
  have ha := Exec.assign hh (i := indexName compact)
    (vs := (powerMachine db compact (j+1) y x xs).vars) (by cases compact <;> rfl)
  have hr := ha.single.same (by cases compact <;> rfl)
  cases compact <;> exact hr

theorem powerStep (h : Geometry l db B O fs)
    (hn : j' < db.layout.count) (hx : Interpret.Represents x (batch ^ j'))
    (hy : Interpret.Represents y batch) (hb : Board db xs j' A)
    (compact : Bool) (sc : Stack) :
    ∃ ys x', Board db ys (j'+1) A ∧ Interpret.Represents x' (batch ^ (j'+1)) ∧
      Exec (context db B) sc (powerMachine db compact j' y x xs)
        (.stmt (.block (powerBody db compact))) (powerMachine db compact j' y x' ys) 7 := by
  let c := context db B
  let stack := powerBody db compact :: sc
  let σ := powerMachine db compact j' y x xs
  let ys := (db.layout.power j',x.reduce) :: xs
  let τ := powerMachine db compact j' y x ys
  have he := powerAddress (c := c) (sc := stack) db compact j' y x xs
  have hw := (h.bounds.addresses.power hn).2
  have hr := Exec.store he (Eval.var (s := σ) (i := "qo_a") (x := x)
    (by cases compact <;> rfl) (by decide)) (nat_word (by omega)) hx.1 (h.power j') hw
  have hmid : Exec c stack σ (.stmt (put (powerAddr db compact) (.var "qo_a"))) τ 3 := by
    cases compact <;> exact hr
  have h₁ := Eval.at_local (c := c) (sc := stack) (s := τ) (i := "qo_a")
    (x := x) (by cases compact <;> rfl)
  have h₂ := Eval.at_local (c := c) (sc := stack) (s := τ) (i := "qo_y")
    (x := y) (by cases compact <;> rfl)
  have hg := h₁.mulmod h₂ (Eval.at_local (i := "qo_r") (by cases compact <;> rfl))
  let x' := Value.field (Vm.Execution.times x.reduce y.reduce)
  have ha := Exec.assign hg (i := "qo_a") (vs := (powerMachine db compact j' y x' ys).vars)
    (by cases compact <;> rfl)
  have hs := (hmid.cons ha.single).same (by cases compact <;> rfl)
  refine ⟨ys,x',hb.power h.supported.1 hn hx.2,by rw [pow_succ]; exact hx.mul hy,?_⟩
  cases compact <;> exact hs.mono (by decide)

#assert_axioms powerIndex [propext, Classical.choice, Quot.sound] native []
#assert_axioms powerAddress [propext, Classical.choice, Quot.sound] native []
#assert_axioms powerNext [propext, Classical.choice, Quot.sound] native []
#assert_axioms powerStep [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
