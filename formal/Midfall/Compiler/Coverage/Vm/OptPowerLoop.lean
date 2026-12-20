import Midfall.Compiler.Coverage.Vm.OptPowerStep

/-! Both power-table loops terminate in linear fuel with all powers stored. The compact cursor finishes exactly at the exclusive bound. -/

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

theorem powerIterations (h : Geometry l db B O fs)
    (hn : j'+k = db.layout.count) (hx : Interpret.Represents x (batch ^ j'))
    (hy : Interpret.Represents y batch) (hb : Board db xs j' A)
    (compact : Bool) (sc : Stack) :
    ∃ ys x', Board db ys db.layout.count A ∧
      Exec (context db B) sc (powerMachine db compact j' y x xs)
        (powerCode db compact) (powerMachine db compact db.layout.count y x' ys) (7+k) := by
  induction k generalizing j' x xs with
  | zero =>
    rw [Nat.add_zero] at hn
    subst j'
    have hh := (powerIndex (c := context db B) (sc := sc) db compact db.layout.count y x xs)
      |>.lessOff (Eval.literal _)
    exact ⟨xs,x,hb,(Exec.endLoop hh _ _).mono (by decide)⟩
  | succ k ih =>
    have hj : j' < db.layout.count := by omega
    obtain ⟨ys,u,hu,ha,hr⟩ := powerStep h hj hx hy hb compact sc
    obtain ⟨zs,v,hv,hs⟩ := ih (by omega) ha hu
    have hlt : indexWord db compact j' < indexWord db compact db.layout.count := by
      cases compact <;> simp only [indexWord,Layout.power,Bool.false_eq_true,ite_true,ite_false] <;> omega
    have hlim : indexWord db compact db.layout.count < 2^256 := by
      have hh := h.power_hi le_rfl
      unfold Layout.power at hh
      cases compact <;> simp only [indexWord,Layout.power,Bool.false_eq_true,ite_true,ite_false] <;> omega
    have he := (powerIndex (c := context db B) (sc := sc) db compact j' y x xs).less
      (Eval.literal _) hlt hlim
    exact ⟨zs,v,hv,Exec.iterate (d := 7+k) (he.mono (by omega)) (by decide) (hr.mono (by omega))
      ((powerNext db compact j' y u ys).mono (by omega)) hs⟩

theorem powerRun (h : Geometry l db B O fs) (hb : Board db xs 0 A)
    (hy : Interpret.Represents y batch) (compact : Bool) (sc : Stack) :
    ∃ ys x', Board db ys db.layout.count A ∧
      Exec (context db B) sc ⟨powerVars db compact 0 y (.lit 1),xs⟩
        (.stmt (.forLoop (powerInit compact) (powerTest db compact)
          (advance (indexName compact)) (powerBody db compact)))
        ⟨powerVars db compact db.layout.count y x',ys⟩ (8+db.layout.count) := by
  have hi : Interpret.Represents (.lit 1) (batch ^ 0) := by
    rw [pow_zero]
    exact Interpret.Represents.one
  obtain ⟨ys,x',hh,hr⟩ := powerIterations h (Nat.zero_add _) hi hy hb compact (powerInit compact :: sc)
  have he : Exec (context db B) (powerInit compact :: sc)
      ⟨powerVars db compact 0 y (.lit 1),xs⟩ (.stmts (powerInit compact))
      (powerMachine db compact 0 y (.lit 1) xs) 3 := by
    cases compact with
    | false => exact (Exec.letVal (Eval.literal 0) "qo_i").single
    | true => exact Exec.nil.mono (by decide)
  have hg := Exec.loop he hr
  refine ⟨ys,x',hh,?_⟩
  cases compact <;> exact hg.mono (by omega)

#assert_axioms powerIterations [propext, Classical.choice, Quot.sound] native []
#assert_axioms powerRun [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
