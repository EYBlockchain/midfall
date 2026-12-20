import Midfall.Compiler.Coverage.Vm.PermissionLocals
import Midfall.Compiler.Decider.RoutinesLookup

/-! Check the lexical fifth-power binding all the way through the permission interpreter. -/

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

open YulSemantics (lookupFun hoist)
open Execution.Pow (decl present nonshadow)

def Available (enabled : Bool) (fs : Funs) : Prop :=
  enabled = true → ∃ inner, lookupFun fs "q_pow5" = some (decl evm rfl, inner)

theorem hoist_miss (h : nonshadow body = true) :
    (hoist evm body).find? (fun p => p.1 = "q_pow5") = none := by
  induction body with
  | nil => rfl
  | cons s rest ih =>
    simp only [nonshadow, List.all_cons, Bool.and_eq_true] at h
    have tail := ih h.2
    unfold hoist at *
    cases s <;> try exact tail
    simpa [List.find?_cons, show _ ≠ "q_pow5" from by simpa using h.1] using tail

theorem hoist_hit (h : present body = true) :
    (hoist evm body).find? (fun p => p.1 = "q_pow5") =
      some ("q_pow5", decl evm rfl) := by
  induction body with
  | nil => contradiction
  | cons s rest ih =>
    cases s <;> try exact ih h
    rename_i f ps rs code
    rw [present] at h
    split at h
    · subst f
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩,hb⟩ := h
      have eq := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hb
      subst code
      rfl
    · rename_i ne
      unfold hoist at *
      simpa [List.find?_cons, ne] using ih h

theorem Available.extend {enabled : Bool} (ha : Available enabled fs)
    (hn : nonshadow body = true) : Available enabled (hoist evm body :: fs) := by
  intro hp
  obtain ⟨inner, hinner⟩ := ha hp
  refine ⟨inner, ?_⟩
  rw [lookupFun, hoist_miss hn]
  exact hinner

theorem Available.top {o : Generator.Certified.CertOut}
    (hc : Decider.powerCheck (.qvm o) body = true) :
    Available (Execution.usePow o) [hoist evm body] := by
  intro hp
  simp only [Decider.powerCheck,hp,Bool.not_true,Bool.false_or] at hc
  refine ⟨[hoist evm body],?_⟩
  rw [lookupFun,hoist_hit hc]

theorem Available.apply (ha : Available true fs) (hn : 16 ≤ n) :
    applyFun (engine key boundary n) fs "q_pow5" [v] h = done [.unknown] h := by
  obtain ⟨inner,hf⟩ := ha rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [applyFun,hf]
  rfl

#assert_axioms hoist_miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms hoist_hit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Available.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Available.top [propext, Classical.choice, Quot.sound] native []
#assert_axioms Available.apply [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
