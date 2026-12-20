import Midfall.Compiler.Coverage.Vm.DirectTrees
import Midfall.Compiler.Coverage.Vm.LiteralImage
import Midfall.Compiler.Coverage.Vm.Suitability

/-! Shared strict-floor bounds for Direct writes, weighted coefficients and structured callback families. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul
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

open Vm.Execution (mainSlot)

theorem selector (hi : Writes.Image l B db) (hv : boundary ≤ vkBase l) :
    boundary ≤ db.layout.selector := by
  rw [hi.table]
  have := hi.mem.first
  have := hi.mem.second
  have := hi.mem.result
  omega

theorem state (hi : Writes.Image l B db) (hv : boundary ≤ vkBase l) :
    boundary ≤ db.layout.state := by
  have := selector hi hv
  have := hi.selectors
  omega

theorem internal (hi : Writes.Image l B db) (hv : boundary ≤ vkBase l)
    (hp : db.layout.internal p) : boundary ≤ p := by
  rcases hp with h|h
  · exact (selector hi hv).trans h.1
  · exact (state hi hv).trans h.1

theorem weighted (hi : Writes.Image l B db) (hv : boundary ≤ vkBase l)
    {ts : List Vm.Term} (ht : ∀ t ∈ ts, Writes.Good B 400 t) :
    Raised (Callback.weighted db.layout ts) := by
  induction ts with
  | nil => simp [Raised,Callback.weighted]
  | cons t ts ih =>
    rw [Callback.weighted,Raised,List.forall_mem_cons]
    have hs := state hi hv
    have hp : boundary ≤ db.layout.power ts.length := by
      unfold Layout.power
      omega
    exact ⟨⟨hs,hs,hp,high hi.mem hv (ht t List.mem_cons_self).1⟩,
      ih (fun _ hw => ht _ (List.mem_cons_of_mem _ hw))⟩

theorem families (hi : Writes.Image l B db) (hv : boundary ≤ vkBase l)
    (ht : Writes.Suitable l B O) (hp : Writes.Printed db.layout db.gs)
    (hc : O.terms.size ≤ db.layout.count) :
    Runs key boundary fs xs h
      ((Callback.weighted db.layout O.terms.toList).map Write.emit) (Keep xs)
      (1618 + O.terms.size) := by
  have hm := hp.middle hi.mem.inputs (ts := O.terms.toList)
    (by rw [Array.length_toList]; exact hc) ht.terms
  have ha := writes (key := key) (fs := fs) (xs := xs) (h := h)
    hm (weighted hi hv ht.terms)
  rw [Callback.weighted_length,Array.length_toList] at ha
  exact ha

#assert_axioms selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms state [propext, Classical.choice, Quot.sound] native []
#assert_axioms internal [propext, Classical.choice, Quot.sound] native []
#assert_axioms weighted [propext, Classical.choice, Quot.sound] native []
#assert_axioms families [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
