import Midfall.Compiler.VmExecution.Data

/-!
A stack of symbolic Yul bindings with an opaque caller environment. The
numerator may read the caller's modulus, but it must never update a caller
binding. Scope exit drops exactly the number of newly introduced bindings,
retaining assignments to locals of the surrounding block.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

abbrev Locals := List (String × Value)
abbrev Values := List (String × U256)

def bindings (m : Memory) (V : Values) (xs : Locals) : Values :=
  xs.map (fun p => (p.1, p.2.eval m)) ++ V

def get (x : String) : Locals → Option Value
  | [] => if x = "r" then some (.lit modulus) else none
  | (y,v) :: xs => if y = x then some v else get x xs

def update (x : String) (v : Value) : Locals → Option Locals
  | [] => none
  | (y,u) :: xs =>
    if y = x then some ((x,v) :: xs)
    else (update x v xs).map ((y,u) :: ·)

def restore (outer inner : Locals) : Locals :=
  inner.drop (inner.length - outer.length)

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {V : VEnv (Dialect c gas)}
  {x : String} {xs ys : Locals} {v : Value}

theorem get_sound (hr : VEnv.get V "r" = some modulus) (h : get x xs = some v) :
    VEnv.get (D := Dialect c gas) (bindings m V xs) x = some (v.eval m) := by
  induction xs with
  | nil =>
    rw [get] at h
    split at h
    · subst x
      cases h
      exact hr
    · contradiction
  | cons p xs ih =>
    obtain ⟨y,u⟩ := p
    rw [get] at h
    split at h
    · subst y
      cases h
      simp [VEnv.get, bindings]
    · rename_i hne
      simpa [VEnv.get, bindings, hne] using ih h

theorem update_sound (h : update x v xs = some ys) :
    VEnv.setMany (D := Dialect c gas) (bindings m V xs) [x] [v.eval m] = bindings m V ys := by
  change VEnv.set (D := Dialect c gas) (bindings m V xs) x (v.eval m) = _
  induction xs generalizing ys with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨y,u⟩ := p
    rw [update] at h
    change VEnv.set (D := Dialect c gas) ((y,u.eval m) :: bindings m V xs) x (v.eval m) = _
    rw [VEnv.set]
    split at h
    · subst y
      cases h
      rw [ite_eq_left rfl]
      rfl
    · rename_i hne
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ite_eq_right hne, ih hz]
      rfl

theorem restore_sound (xs ys : Locals) :
    YulSemantics.restore (D := Dialect c gas) (bindings m V xs) (bindings m V ys) =
      bindings m V (restore xs ys) := by
  simp only [YulSemantics.restore, bindings, restore, List.length_append,
    List.length_map, Nat.add_sub_add_right, List.map_drop]
  rw [List.drop_append_of_le_length (by rw [List.length_map]; exact Nat.sub_le _ _)]

#assert_axioms get_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms update_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms restore_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
