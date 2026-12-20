import Midfall.Compiler.Coverage.SyntaxSaved
import Midfall.Compiler.VmExecution.Program

/-! Literal control words correspond exactly. The permission checker need not retain symbolic field values. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission

open Midfall Midfall.Yul
open YulSemantics.EVM
open Permissions
open Syntax.Access (Saved Away Finishes Same Runs payload next_done)
open Midfall.CheckedGenerator.Vm

variable {key : Option (List UInt8)} {fs : Funs} {base xs ys : Vars} {h k : Heap}
  {cell : Cell} {ctx : Execution.Context} {σ τ μ : Execution.Machine}
  {vs : Values} {v u : Value} {a b c : Execution.Value} {w : U256}
  {ls ms : Execution.Locals} {x : String} {e : Execution.Expr}
  {n m p fuel : Nat} {body : Execution.Block} {ws : Execution.Cells}
  {op : Execution.Opcode} {as : List Execution.Value} {es : List Execution.Expr}

def Holds : Execution.Value → Value → Prop
  | .lit v, x => x = .number v
  | .field _, _ | .minus _, _ => True

theorem concrete (h : Holds a v) (hw : a.concrete = some w) : v = .number w := by
  cases a <;> simp [Execution.Value.concrete] at hw
  subst w
  exact h

inductive Tracks (base : Vars) : Execution.Locals → Vars → Prop
  | nil : Tracks base [] base
  | cons {x : String} {a : Execution.Value} {v : Value} {ls : Execution.Locals} {xs : Vars}
      (hv : Holds a v) (t : Tracks base ls xs) :
      Tracks base ((x,a)::ls) ((x,v)::xs)

theorem Tracks.get (t : Tracks base ls xs)
    (hr : Permissions.get base "r" = some (.number Execution.modulus))
    (ha : Execution.get x ls = some a) : ∃ v, Permissions.get xs x = some v ∧ Holds a v := by
  induction t with
  | nil =>
    simp only [Execution.get] at ha
    split at ha
    · subst x
      cases ha
      exact ⟨_,hr,rfl⟩
    · contradiction
  | cons hv _ ih =>
    rw [Syntax.Access.get_cons]
    rw [Execution.get] at ha
    split at ha <;> simp only [*]
    · cases ha
      exact ⟨_,rfl,hv⟩
    · exact ih ha

theorem Tracks.set (t : Tracks base ls xs) (hv : Holds a v)
    (hu : Execution.update x a ls = some ms) :
    Tracks base ms (Permissions.set xs x v) := by
  induction t generalizing ms with
  | nil => contradiction
  | cons hw t ih =>
    rw [Permissions.set]
    rw [Execution.update] at hu
    split
    · rename_i he
      simp only [he,ite_true] at hu
      cases hu
      exact .cons hv t
    · rename_i hn
      simp only [ite_eq_right hn] at hu
      obtain ⟨ms,hm,rfl⟩ := Option.map_eq_some_iff.mp hu
      exact .cons hw (ih hm)

theorem Tracks.length (t : Tracks base ls xs) :
    xs.length = ls.length + base.length := by
  induction t with
  | nil => simp
  | cons _ _ ih => simp only [List.length_cons,ih]; omega

theorem Tracks.drop (t : Tracks base ls xs) (hn : n ≤ ls.length) :
    Tracks base (ls.drop n) (xs.drop n) := by
  induction t generalizing n with
  | nil => simp at hn; subst n; exact .nil
  | cons hv t ih =>
    cases n with
    | zero => exact .cons hv t
    | succ n => exact ih (Nat.le_of_succ_le_succ hn)

theorem Tracks.restore (t : Tracks base ls xs) (s : Tracks base ms ys) :
    Tracks base (Execution.restore ls ms) (Permissions.restore xs ys) := by
  rw [Permissions.restore,Execution.restore,s.length,t.length,Nat.add_sub_add_right]
  exact s.drop (Nat.sub_le _ _)

#assert_axioms concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.drop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.restore [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
