import Midfall.Compiler.Coverage.Vm.OptTerm

/-! The complete optimized argument procedure executes the original weighted stores and preserves all selector buckets. -/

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

def weighted (db : Build) (ts : List Vm.Term) :=
  (Callback.weighted db.layout ts).map Write.emit

theorem terms (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (ht : ∀ X ∈ ts, Good B 400 X) (hn : ts.length ≤ db.layout.count)
    (vs : Locals) (sc : Stack) :
    ∃ ys, Board db ys db.layout.count (post A (extra ts)) ∧
      Exec (context db B) sc ⟨vs,xs⟩ (.stmts (weighted db ts)) ⟨vs,ys⟩ (403+ts.length) := by
  induction ts generalizing xs A with
  | nil =>
    rw [extra,List.map_nil,post_nil]
    exact ⟨xs,hb,Exec.nil.mono (by decide)⟩
  | cons X ts ih =>
    rw [List.length_cons] at hn
    obtain ⟨ys,hy,hr⟩ := weightedTerm h hb (ht _ List.mem_cons_self) hn vs sc
    obtain ⟨zs,hz,hq⟩ := ih hy (fun X hx => ht _ (List.mem_cons_of_mem _ hx)) (by omega)
    rw [extra,List.map_cons,post_cons,List.length_map,List.length_cons]
    refine ⟨zs,hz,?_⟩
    rw [weighted,Callback.weighted,List.map_cons]
    exact (hr.cons hq).mono (by omega)

theorem argumentCalc (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (ht : Suitable l B O) (he : fs = weighted db O.terms.toList) (sc : Stack) :
    ∃ ys, Board db ys db.layout.count (post A (extra O.terms.toList)) ∧
      Exec (context db B) sc ⟨[],xs⟩ (.stmt (.block (modulusAt db.layout :: fs)))
        ⟨[],ys⟩ 33200 := by
  let stack := (modulusAt db.layout :: fs) :: sc
  have hn := h.supported.2.1
  have hl := h.bounds.powers
  have hs : O.terms.toList.length = O.terms.size := Array.length_toList
  have hm := (h.reads hb.internal).modulus stack []
  obtain ⟨ys,hy,hr⟩ := terms h hb ht.terms (by omega) (withPrime []) stack
  rw [← he] at hr
  exact ⟨ys,hy,(hm.cons hr).scope.mono (by omega)⟩

theorem argumentCall (h : Geometry l db B O fs) (hb : Board db xs db.layout.count A)
    (ht : Suitable l B O) (he : fs = weighted db O.terms.toList)
    (hf : Named sc (argumentDecl db fs)) (vs : Locals) :
    ∃ ys, Board db ys db.layout.count (post A (extra O.terms.toList)) ∧
      Exec (context db B) sc ⟨vs,xs⟩ (.stmt (.exprStmt (.call "qo_arguments" [])))
        ⟨vs,ys⟩ 33201 := by
  rw [arguments_body h.bounds] at hf
  obtain ⟨inner,hf⟩ := hf
  obtain ⟨ys,hy,hr⟩ := argumentCalc h hb ht he inner
  exact ⟨ys,hy,Exec.call Args.nil
    (Call.of_block (vals := []) (results := []) hf rfl hr rfl)⟩

#assert_axioms terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms argumentCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms argumentCall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
