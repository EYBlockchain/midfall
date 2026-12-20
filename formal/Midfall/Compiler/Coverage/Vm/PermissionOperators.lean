import Midfall.Compiler.Coverage.Vm.PermissionLocals

/-! Simulate the concrete control algebra exactly, and abstract field-only arithmetic. -/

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

theorem binaryWords {y : U256} (hb : Execution.binaryWords op w y = some c) :
    ∃ z, operate key boundary h op [.number w,.number y] = done [z] h ∧ Holds c z := by
  obtain ⟨a, _, rest⟩ := Option.bind_eq_some_iff.mp hb
  split at rest
  · subst op
    cases rest
    refine ⟨.number (a.word w y),?_,rfl⟩
    cases a <;> rfl
  · contradiction

theorem binary (ha : Holds a v) (hb : Holds b u)
    (hc : Execution.binary op a b = some c) :
    ∃ z, operate key boundary h op [v,u] = done [z] h ∧ Holds c z := by
  obtain ⟨w, hw, rest⟩ := Option.bind_eq_some_iff.mp hc
  obtain rfl := concrete ha hw
  cases b with
  | lit y =>
    change u = .number y at hb
    subst u
    exact binaryWords rest
  | field t | minus t =>
    simp only at rest
    split at rest
    · rename_i hsub
      rw [hsub.1]
      cases rest
      cases u <;> exact ⟨_,rfl,trivial⟩
    · contradiction

theorem ternary {z : Value} {d : Execution.Value} (hd : Execution.ternary op a b c = some d) :
    ∃ x, operate key boundary h op [v,u,z] = done [x] h ∧ Holds d x := by
  unfold Execution.ternary at hd
  split at hd
  · split at hd
    · subst op; cases hd; exact ⟨_,rfl,trivial⟩
    · split at hd
      · subst op; cases hd; exact ⟨_,rfl,trivial⟩
      · contradiction
  · contradiction

inductive Match : List Execution.Value → Values → Prop
  | nil : Match [] []
  | cons {a : Execution.Value} {v : Value} {as : List Execution.Value} {vs : Values}
      (hv : Holds a v) (ha : Match as vs) : Match (a::as) (v::vs)

#assert_axioms binaryWords [propext, Classical.choice, Quot.sound] native []
#assert_axioms binary [propext, Classical.choice, Quot.sound] native []
#assert_axioms ternary [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
