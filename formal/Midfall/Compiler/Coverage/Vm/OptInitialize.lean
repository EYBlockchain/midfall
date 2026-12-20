import Midfall.Compiler.Coverage.Vm.OptPowerLoop

/-! The actual optimized setup initializes all buckets and challenge powers, leaves only the optional end cursor and fits the advertised table bounds. -/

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

theorem powerBlock (h : Geometry l db B O fs) (hb : Board db xs 0 A)
    (compact : Bool) (sc : Stack) :
    ∃ ys, Board db ys db.layout.count A ∧
      Exec (context db B) sc ⟨readyVars db compact 0,xs⟩
        (.stmt (.block (powerSetup db compact)))
        ⟨readyVars db compact db.layout.count,ys⟩ (13+db.layout.count) := by
  let c := context db B
  let stack := powerSetup db compact :: sc
  let σ : Machine := ⟨withPrime (readyVars db compact 0),xs⟩
  have hm := (h.reads hb.internal).modulus stack (readyVars db compact 0)
  have hw := h.bounds.y.2
  obtain ⟨y,hy,hv⟩ := At.expr (s := σ) (sc := stack) (hb.internal.challenge h.image) (by omega)
  let τ : Machine := ⟨("qo_y",y) :: σ.vars,xs⟩
  have hi := Exec.letVal (Eval.literal (c := c) (sc := stack) (s := τ) 1) "qo_a"
  obtain ⟨ys,x',hh,hr⟩ := powerRun h hb hv compact stack
  have hg := hm.cons ((Exec.letVal hy "qo_y").cons (hi.cons hr.single))
  refine ⟨ys,hh,?_⟩
  cases compact <;> exact hg.scope.mono (by omega)

theorem setupRun (h : Geometry l db B O fs) (hf : Named sc zeroWords) (compact : Bool) :
    ∃ ys, Board db ys db.layout.count (fun _ => 0) ∧
      Exec (context db B) sc ⟨[],[]⟩ (.stmts (setup db compact))
        ⟨readyVars db compact db.layout.count,ys⟩ 33000 := by
  obtain ⟨xs,hb,hr⟩ := zeroRun h hf
  obtain ⟨ys,hh,hp⟩ := powerBlock h hb compact sc
  have hn := h.bounds.powers
  have hz : (zeros db).length = 2 := rfl
  refine ⟨ys,hh,?_⟩
  cases compact with
  | false => exact (hr.append hp.single).mono (by omega)
  | true =>
    have he := Exec.letVal (Eval.literal (c := context db B) (sc := sc)
      (s := ⟨[],xs⟩) (db.layout.power 0)) "qc_base"
    exact (hr.append (he.cons hp.single)).mono (by omega)

#assert_axioms powerBlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms setupRun [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
