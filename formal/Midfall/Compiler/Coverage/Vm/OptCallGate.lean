import Midfall.Compiler.Coverage.Vm.OptGate

/-! The actual gate call resolves its lexical declaration and passes the optional compact base pointer, then returns with the same caller locals. -/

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

theorem singleton_find {decl : YulSemantics.FDecl evm}
    (h : find [body] fn = some (decl,inner)) : inner = [body] := by
  rw [Optimized.find] at h
  split at h
  · exact (Prod.mk.inj (Option.some.inj h)).2.symm
  · contradiction

def gateValues (db : Build) (compact : Bool) : List Value :=
  if compact then [.lit (word (db.layout.power db.layout.count))] else []

def callAt (compact : Bool) (j : Nat) : Stmt :=
  .exprStmt (.call (identityName j) (if compact then [.var "qc_base"] else []))

def callRange (compact : Bool) (j n : Nat) : Block :=
  (List.range' j n).map (callAt compact)

abbrev ready (db : Build) (compact : Bool) (xs : Cells) : Machine :=
  ⟨readyVars db compact db.layout.count,xs⟩

theorem callGate (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (hi : bucket ∈ db.layout.buckets) (hk : k < db.layout.count)
    (hd : Derives db compact st d e α) (hn : d ≤ 32768)
    (hf : Helpers db compact st [body])
    (hg : Named [body] (gate db compact bucket e j'))
    (he : db.layout.count - 1 - j' = k) :
    ∃ ys, Board db ys db.layout.count (fun i => A i + credit bucket α k i) ∧
      Exec (context db B) [body] (ready db compact xs)
        (.stmt (callAt compact j')) (ready db compact ys) 66001 := by
  rw [gate] at hg
  obtain ⟨inner,hg⟩ := hg
  obtain rfl := singleton_find hg
  rw [he] at hg
  obtain ⟨ys,hy,hr⟩ := gateCalc h hb hi hk hd hn hf
  refine ⟨ys,hy,?_⟩
  have hc : Call (context db B) [body] xs (identityName j') (gateValues db compact) [] ys 66000 := by
    refine Call.of_block (t := ⟨gateLocals db compact,ys⟩) hg ?_ ?_ rfl
    · cases compact <;> rfl
    · cases compact <;> exact hr
  apply Exec.call _ hc
  cases compact with
  | false => exact Args.nil
  | true => exact Args.cons (Eval.var rfl (by decide)) .nil

#assert_axioms singleton_find [propext, Classical.choice, Quot.sound] native []
#assert_axioms callGate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
