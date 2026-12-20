import Midfall.Compiler.Coverage.Vm.OptLookups

/-! The generated fifth-power function computes x⁵ and leaves memory unchanged on every permitted intermediate representative. -/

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

structure Reads (db : Build) (c : Optimized.Context) (xs : Cells) : Prop where
  valid : Writes.Printed db.layout db.gs
  prime : read c.fields c.fixed xs db.layout.prime = some (.lit modulus)
  input : ∀ {p α}, InputCell db p α → At c xs p α

def withPrime (vs : Locals) : Locals := ("qo_r",.lit modulus) :: vs

theorem Reads.modulus (h : Reads db c xs) (sc : Stack) (vs : Locals) :
    Exec c sc ⟨vs,xs⟩ (.stmt (modulusAt db.layout)) ⟨withPrime vs,xs⟩ 3 := by
  have hp := h.valid.prime.2
  exact Exec.letVal (Eval.cell (by omega) h.prime) _

def fifthStart (x out : Value) : Locals := [("qo_x",x),("qo_out",out)]

def fifthSecond (x sq out : Value) : Locals :=
  ("qo_x2",sq) :: withPrime (fifthStart x out)

theorem fifthCalc (hx : Residue x α) (h : Reads db c xs) (sc : Stack) :
    ∃ out, Interpret.Represents out (α^5) ∧ Exec c sc ⟨fifthStart x (.lit 0),xs⟩
      (.stmt (.block [modulusAt db.layout,letOne "qo_x2" (mul (.var "qo_x") (.var "qo_x")),
        assign "qo_out" (mul (.var "qo_x") (mul (.var "qo_x2") (.var "qo_x2")))]))
      ⟨fifthStart x out,xs⟩ 8 := by
  let code := [modulusAt db.layout,letOne "qo_x2" (mul (.var "qo_x") (.var "qo_x")),
    assign "qo_out" (mul (.var "qo_x") (mul (.var "qo_x2") (.var "qo_x2")))]
  let first : Machine := ⟨withPrime (fifthStart x (.lit 0)),xs⟩
  have hx₁ := Computes.var (c := c) (sc := code :: sc) (s := first) (i := "qo_x") rfl hx le_rfl
  obtain ⟨sq,hsq,hs⟩ := hx₁.mul hx₁ (Eval.at_local (i := "qo_r") rfl)
  let second : Machine := ⟨fifthSecond x sq (.lit 0),xs⟩
  have hx₂ := Computes.var (c := c) (sc := code :: sc) (s := second) (i := "qo_x") rfl hx
    (by decide : 1 ≤ 2)
  have hy := Computes.var (c := c) (sc := code :: sc) (s := second) (i := "qo_x2") rfl
    (.of_repr hs) le_rfl
  have ht := hy.mul hy (Eval.at_local (i := "qo_r") rfl)
  obtain ⟨out,hv,he⟩ := hx₂.mul ht.computes (Eval.var (i := "qo_r") rfl (by decide))
  have ha := Exec.assign hv (i := "qo_out") (vs := fifthSecond x sq out) rfl
  have hb := Exec.letVal hsq "qo_x2"
  have hc := (h.modulus (code :: sc) (fifthStart x (.lit 0))).cons (hb.cons ha.single)
  rw [show α * (α * α * (α * α)) = α^5 by ring] at he
  exact ⟨out,he,hc.scope⟩

theorem fifthCall (hf : Named sc (powerHelper db.layout)) (h : Reads db c xs)
    (hx : Residue x α) :
    ∃ y, Interpret.Represents y (α^5) ∧ Call c sc xs "qo_pow5" [x] [y] xs 8 := by
  obtain ⟨inner,hf⟩ := hf
  obtain ⟨out,hv,he⟩ := fifthCalc hx h inner
  exact ⟨out,hv,Call.of_block (vals := [x]) (results := [out]) hf rfl he rfl⟩

#assert_axioms Reads.modulus [propext, Classical.choice, Quot.sound] native []
#assert_axioms fifthCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms fifthCall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
