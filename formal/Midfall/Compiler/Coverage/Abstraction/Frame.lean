import Midfall.Compiler.Coverage.External.Shadow

/-! Relate local environments and the public instruction window in the two symbolic executions. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

namespace Abstraction

open Midfall.Yul Midfall.Assumptions
open YulSemantics (hoist lookupFun selectSwitch)
open YulSemantics.EVM
open Vm.Execution (Code Machine Context Engine Expr Stmt Block Opcode Value Locals Cells)
open Evaluator (Window)
open Permissions (Funs Vars)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {d n k p : Nat} {a : Window} {c : Context} {s t u : Machine}
  {x y z v : Value} {xs ys : Locals} {fs : Funs} {w : U256}
  {e : Expr} {es : List Expr} {vs : List Value} {j : Stmt} {b : Block} {op : Opcode}
  {h : Cells} {floor : Nat}

/-- Retain the public arithmetic used for control flow. A field term
conveys no information about its value on arbitrary evaluator calldata. -/
def erase : Value → Permissions.Value
  | .lit v => .number v
  | _ => .unknown

def locals (xs : Locals) : Vars :=
  xs.map (fun x => (x.1,erase x.2)) ++ Evaluator.Replay.locals

theorem get {name : String} (h : Vm.Execution.get name xs = some v) :
    Permissions.get (locals xs) name = some (erase v) := by
  induction xs with
  | nil =>
    rw [Vm.Execution.get] at h
    split at h
    · subst name; cases h; rfl
    · contradiction
  | cons hd tl ih =>
    obtain ⟨id,x⟩ := hd
    rw [Vm.Execution.get] at h
    change Permissions.get ((id,erase x)::locals tl) name = _
    split at h
    · subst id; cases h; simp [Permissions.get]
    · rename_i hne
      simpa [Permissions.get,hne] using ih h

theorem put {name : String} (h : Vm.Execution.update name v xs = some ys) :
    Permissions.set (locals xs) name (erase v) = locals ys := by
  induction xs generalizing ys with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨id,x⟩ := hd
    rw [Vm.Execution.update] at h
    change Permissions.set ((id,erase x)::locals tl) name (erase v) = _
    rw [Permissions.set]
    split at h
    · subst id; cases h; simp; rfl
    · rename_i hn
      obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ite_eq_right hn,ih hz]
      rfl

theorem restore (xs ys : Locals) :
    Permissions.restore (locals xs) (locals ys) = locals (Vm.Execution.restore xs ys) := by
  simp only [Permissions.restore,locals,Vm.Execution.restore,List.length_append,List.length_map,
    Nat.add_sub_add_right]
  rw [List.drop_append_of_le_length (by rw [List.length_map]; omega),List.map_drop]

def Writes (floor : Nat) (a : Window) (h : Cells) : Prop :=
  ∀ e ∈ h, a.Store floor e.1

structure Inputs (floor : Nat) (a : Window) (c : Context) : Prop where
  fields : ∀ e ∈ c.fields, floor ≤ e.1 ∧ e.1+32 ≤ 2^256 ∧ ¬ a.Inside e.1
  fixed : ∀ e ∈ c.fixed, floor ≤ e.1 ∧ e.1+32 ≤ 2^256 ∧ a.read e.1 = .number e.2

theorem unknown (hp : a.Store floor p) : a.read p = .unknown := by
  unfold Window.Store at hp
  rw [Window.read,ite_eq_right (by unfold Window.Inside; omega)]

end Abstraction


#assert_axioms Abstraction.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.put [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.restore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.unknown [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
