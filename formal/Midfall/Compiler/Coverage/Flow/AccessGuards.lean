import Midfall.Compiler.Coverage.Vm.DirectTrees
import Midfall.Compiler.Coverage.Vm.Suitability
import Midfall.Compiler.Coverage.SyntaxPureCheck

/-! Every continuing denominator guard preserves the abstract heap and locals exactly. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul
open Source (Body)
open YulSemantics.EVM
open Permissions Syntax.Access
open Direct.Structured (Bindings Output guardBody)
open Vm.Execution (vkBase)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {key : Option (List UInt8)} {fs : Funs} {xs : Vars} {h : Heap}
    {l : Vm.Plan} {B : Bindings} {O : Output} {n : Nat}
    {t : Vm.Term} {ts : List Vm.Term}

theorem guardTest (hs : Writes.Storage l B n) (hv : boundary ≤ vkBase l) (ht : Writes.Good B 321 t) :
    Exec key boundary fs xs h (Direct.Structured.test t) (Exact xs h) 1291 :=
  Exec.rejectPure (Free.one rfl (good hs hv ht) (by decide) (by decide)) (Exec.abort (by decide))

theorem guardList (hs : Writes.Storage l B n) (hv : boundary ≤ vkBase l)
    (ht : ∀ t ∈ ts, Writes.Good B 321 t) :
    Runs key boundary fs xs h (ts.map Direct.Structured.test) (Exact xs h) (1291 + ts.length) := by
  induction ts with
  | nil => exact (Runs.nil ⟨rfl,rfl⟩).cost (by decide)
  | cons t ts ih =>
    rw [List.map_cons,List.length_cons,←Nat.add_assoc]
    exact ((guardTest hs hv (ht t List.mem_cons_self)).cost (Nat.le_add_right _ _)).thenExact
      (ih fun t hm => ht t (List.mem_cons_of_mem _ hm))

theorem guardAccess (hs : Writes.Storage l B n) (hv : boundary ≤ vkBase l)
    (ht : Writes.Suitable l B O) :
    Runs key boundary fs xs h (guardBody O) (Exact xs h) (1293 + O.guards.length) := by
  rw [show 1293 + O.guards.length = 1291 + O.guards.length + 1 + 1 by omega]
  apply Exec.one _ (by omega)
  apply Exec.block (guardList hs hv ht.guards)
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨by simp [restore],rfl⟩

#assert_axioms guardTest [propext, Classical.choice, Quot.sound] native []
#assert_axioms guardList [propext, Classical.choice, Quot.sound] native []
#assert_axioms guardAccess [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
