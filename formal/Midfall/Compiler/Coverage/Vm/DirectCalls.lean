import Midfall.Compiler.Coverage.Vm.DirectGate

/-! All generated identity calls resolve in order, preserving the caller frame at a budget derived from the native row cap. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul Midfall.Assumptions Midfall.Lowering
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num Tree Write Build Layout)
open Direct.Structured (Bindings Output asTree)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {B : Bindings} {O : Output} {db : Build}
  {i j d p q n m : Nat} {xs ys zs : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {s : S} {e a c : E} {t : Tree} {w : Write} {ws : List Write}
  {x : String} {post : Vars → Heap → Prop} {term : Vm.Term}
open Optimized.Emit (Stats Generated letOne assign plus mul load put add modulusAt eachWord)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List E} {family : Body}
  {decl : Decider.Routine.Template} {fn : String} {ps rs : List String}
  {row : Direct.Identity FrR} {rows : Direct.Gates} {label : Option Nat}
  {a₁ a₂ a₃ a₄ : E} {v₁ v₂ v₃ : Value} {off : Nat}
  {args : List E} {ws' : Values} {t₀ : Nat}
  {r z : Nat}

open Tuned.Script (callRange callRange_cons Entries Helpers)

theorem call_range (hb : Helpers db compact st [whole]) (hg : Placement db)
    (hlen : es.length = rows.length)
    (he : ∀ x ∈ es, Tuned.E db compact st 32768 x)
    (hu : Entries db compact [whole] i rows es)
    (hl : ∀ row ∈ rows, row.1 ∈ db.layout.buckets)
    (hi : i + rows.length ≤ db.layout.count) :
    Runs key boundary (hoist evm whole :: fs) (setupVars db compact xs) h
      (callRange compact i rows.length) (Keep (setupVars db compact xs))
      (263100 + rows.length) := by
  induction rows generalizing es i h with
  | nil => exact (Runs.nil rfl).cost (by simp)
  | cons row rows ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen hi
      rw [List.length_cons,callRange_cons,←Nat.add_assoc]
      apply Exec.thenKeep (ys := setupVars db compact xs)
      · exact (gate_call (Book.here hb) hg (he e List.mem_cons_self)
          (hl row List.mem_cons_self) (by omega) (located hu.head)).cost (by omega)
      intro k
      exact ih hlen (fun x hx => he x (List.mem_cons_of_mem _ hx)) hu.next
        (fun r hr => hl r (List.mem_cons_of_mem _ hr)) (by omega)

theorem gates (hg : Placement db) (ha : Writes.Printed db.layout db.gs)
    (hlen : es.length = db.gs.length)
    (he : ∀ x ∈ es, Tuned.E db compact st 32768 x) :
    Runs key boundary (hoist evm (Tuned.body db family compact st es) :: fs)
      (setupVars db compact xs) h (Tuned.calls db compact)
      (Keep (setupVars db compact xs)) 300000 := by
  rw [Tuned.calls,List.range_eq_range']
  have hn := ha.valid.2.2.2.2.1
  have hc := hg.count
  exact (call_range Tuned.Script.helpers_here hg hlen he Tuned.Script.entries
    ha.valid.2.2.2.2.2.2 (by omega)).cost (by omega)

#assert_axioms call_range [propext, Classical.choice, Quot.sound] native []
#assert_axioms gates [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
