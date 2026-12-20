import Midfall.Compiler.Coverage.Vm.PermissionLocals

/-! Checked symbolic reads and stores preserve the copied verifier key and respect the permission boundary. -/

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

structure Ready (key : Option (List UInt8)) (cell : Cell) (ctx : Execution.Context) : Prop where
  fields : ∀ p u, (p,u) ∈ ctx.fields → Load boundary p
  fixed : ∀ p w, (p,w) ∈ ctx.fixed →
    Load boundary p ∧ cell.Covers p ∧ cell.value key p = w

def Guard (cell : Cell) (ws : Execution.Cells) : Prop :=
  ∀ s ∈ ws, Range boundary s.1 32 ∧ Away cell s.1 32

theorem read (r : Ready key cell ctx) (hs : Saved cell h) (g : Guard cell ws)
    (hu : Execution.read ctx.fields ctx.fixed ws p = some a) :
    Load boundary p ∧ Holds a (Permissions.read key h p) := by
  unfold Execution.read at hu
  split at hu
  · rename_i u hwu
    cases hu
    exact ⟨.inr (g _ (Execution.lookup_mem hwu)).1,trivial⟩
  · split at hu
    · split at hu
      · rename_i w hw
        cases hu
        obtain ⟨hl, hc, he⟩ := r.fixed p w (Execution.lookup_mem hw)
        exact ⟨hl,(hs.read hc).trans (congrArg Value.number he)⟩
      · obtain ⟨u, hf, rfl⟩ := Option.map_eq_some_iff.mp hu
        exact ⟨r.fields p u (Execution.lookup_mem hf),trivial⟩
    · contradiction

theorem unary (r : Ready key cell ctx) (hs : Saved cell h) (g : Guard cell ws)
    (ha : Holds a v) (hr : Execution.unary ctx.fields ctx.fixed ws op a = some b) :
    ∃ z, operate key boundary h op [v] = done [z] h ∧ Holds b z := by
  obtain ⟨w, hw, hu⟩ := Option.bind_eq_some_iff.mp hr
  obtain rfl := concrete ha hw
  split at hu
  · subst op
    obtain ⟨hl, he⟩ := read r hs g hu
    refine ⟨_,?_,he⟩
    simp only [operate,opLoad,ite_eq_left hl]
  · split at hu
    · subst op
      cases hu
      exact ⟨.number _,rfl,rfl⟩
    · contradiction

#assert_axioms read [propext, Classical.choice, Quot.sound] native []
#assert_axioms unary [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
