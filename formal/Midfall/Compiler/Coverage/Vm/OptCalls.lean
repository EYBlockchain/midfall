import Midfall.Compiler.Coverage.Vm.OptCallGate

/-! Every emitted numbered function is called exactly once in native order. Its weight is determined by the number of remaining gates and argument terms. -/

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

open Qvm (nodes weightRows)

def extra (ts : List Vm.Term) : Stream := ts.map (fun x => (none,x))

theorem native_count (B : Bindings) (rows : Direct.Gates) (O : Output) :
    (nativeRows B.input rows O).length = rows.length + O.terms.size := by
  simp [nativeRows]

theorem native_cons :
    nativeRows B.input (r₀ :: rows) O =
      (r₀.1,Vm.Execution.gate B.input r₀.2) :: nativeRows B.input rows O := rfl

theorem callRange_cons (compact : Bool) (j n : Nat) :
    callRange compact j (n+1) = callAt compact j :: callRange compact (j+1) n := by
  rw [callRange,List.range'_succ,List.map_cons]
  rfl

theorem runCalls (h : Geometry l db B O fs)
    (hf : Helpers db compact st [body])
    (ha : Aligned db compact st rows es)
    (hg : Entries db compact [body] j' rows es)
    (hc : ∀ r ∈ rows, r ∈ db.gs)
    (hm : weightRows rows ≤ 32768)
    (hn : j' + rows.length + O.terms.size = db.layout.count)
    (hb : Board db xs db.layout.count A) :
    ∃ ys A', Board db ys db.layout.count A' ∧
      post A' (extra O.terms.toList) = post A (nativeRows B.input rows O) ∧
      Exec (context db B) [body] (ready db compact xs)
        (.stmts (callRange compact j' rows.length)) (ready db compact ys) (66001+rows.length) := by
  induction ha generalizing j' xs A with
  | nil => exact ⟨xs,A,hb,rfl,Exec.nil.mono (by decide)⟩
  | @cons r rs x es hd ha ih =>
    rw [List.length_cons] at hn ⊢
    have hr := hc _ List.mem_cons_self
    have hs : nodes r.2 + weightRows rs ≤ 32768 := hm
    have hi := h.supported.1.2.2.2.2.2.2 _ hr
    have hn' := native_count B rs O
    have hval := native h.supported (z := r.2) (fun _ hl => ⟨r,hr,hl⟩)
    obtain ⟨ys,hy,hu⟩ := callGate h hb hi (k := (nativeRows B.input rs O).length)
      (by omega) (hd.change hval.symm) (by omega) hf hg.head (by omega)
    obtain ⟨zs,A',hz,hp,ht⟩ := ih hg.next
      (fun r hr => hc r (List.mem_cons_of_mem _ hr)) (by omega) (by omega) hy
    refine ⟨zs,A',hz,?_,?_⟩
    · rw [native_cons,post_cons]
      exact hp
    · rw [callRange_cons]
      exact (hu.cons ht).mono (by omega)

theorem runGates (h : Geometry l db B O fs)
    (ha : Aligned db compact st db.gs es) (hb : Board db xs db.layout.count A) :
    ∃ ys A', Board db ys db.layout.count A' ∧
      post A' (extra O.terms.toList) = post A (nativeRows B.input db.gs O) ∧
      Exec (context db B) [Tuned.body db fs compact st es] (ready db compact xs)
        (.stmts (calls db compact)) (ready db compact ys) 99000 := by
  have hn := h.supported.2.1
  have hs := h.bounds.powers
  obtain ⟨ys,A',hy,hp,hr⟩ := runCalls h (helpers_here (fs := fs)) ha entries
    (fun r hr => hr) h.bounds.mass (by omega) hb
  rw [calls,List.range_eq_range']
  exact ⟨ys,A',hy,hp,hr.mono (by omega)⟩

#assert_axioms native_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms callRange_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms runCalls [propext, Classical.choice, Quot.sound] native []
#assert_axioms runGates [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
