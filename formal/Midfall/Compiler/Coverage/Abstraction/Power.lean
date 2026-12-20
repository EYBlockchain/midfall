import Midfall.Compiler.Coverage.Abstraction.Frame

/-! Public replay of the concrete fifth-power helper and its hoisted lexical binding. -/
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

open Vm.Execution (helper)
open Evaluator.Replay (execute invoke)
open Vm.Execution.Pow (decl body present nonshadow)

def Ready (c : Context) (fs : Funs) : Prop :=
  c.usePow = true → ∃ inner, lookupFun fs "q_pow5" = some (decl evm rfl,inner)

theorem miss (h : nonshadow b = true) :
    (hoist evm b).find? (fun p => p.1 = "q_pow5") = none := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    simp only [nonshadow,List.all_cons,Bool.and_eq_true] at h
    have rest := ih h.2
    unfold hoist at *
    cases j <;> try exact rest
    simpa [List.find?_cons,show _ ≠ "q_pow5" from by simpa using h.1] using rest

theorem hit (h : present b = true) :
    (hoist evm b).find? (fun p => p.1 = "q_pow5") = some ("q_pow5",decl evm rfl) := by
  induction b with
  | nil => contradiction
  | cons j b ih =>
    cases j <;> try exact ih h
    rename_i n ps rs code
    rw [present] at h
    split at h
    · subst n
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩,hb⟩ := h
      cases YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hb
      rfl
    · rename_i ne
      unfold hoist at *
      simpa [List.find?_cons,ne] using ih h

theorem Ready.extend (hf : Ready c fs) (hn : nonshadow b = true) :
    Ready c (hoist evm b :: fs) := by
  intro hu
  obtain ⟨inner,h⟩ := hf hu
  exact ⟨inner,by rw [lookupFun,miss hn]; exact h⟩

theorem Ready.full {d : Evaluator.Ports} (h : c.usePow = present b) :
    Ready c [hoist evm (Evaluator.fallback d a b)] := by
  intro hc
  have hp : present (Evaluator.fallback d a b) = true := by
    rw [h] at hc
    unfold Evaluator.fallback Evaluator.entry
    simp only [List.append_assoc]
    have hr (ss : Block) (hs : present ss = true) (tail : Block) :
        present (ss ++ tail) = true := by
      induction ss with
      | nil => contradiction
      | cons j ss ih =>
        rw [List.cons_append]
        cases j <;> try exact ih hs
        rw [present] at hs ⊢
        split at hs <;> simp_all
    have he := hr b hc (Evaluator.finish d)
    change present (Evaluator.guards a ++ _ ) = true
    unfold Evaluator.guards
    induction List.range a.count with
    | nil => exact he
    | cons i is ih => exact ih
  refine ⟨[hoist evm (Evaluator.fallback d a b)],?_⟩
  rw [lookupFun,hit hp]

theorem call (a : Window) (floor : Nat) (hf : Ready c fs) {fn : String}
    (hh : helper c.usePow fn vs = some v) (hn : 24 ≤ n) :
    vs.length = 1 ∧ invoke (execute floor a n) fs fn (vs.map erase) = some (erase v) := by
  unfold helper at hh
  split at hh
  · rename_i x
    split at hh
    · rename_i he
      obtain ⟨he,rfl⟩ := he
      obtain ⟨inner,hl⟩ := hf he
      cases hh
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm 24,invoke,hl]
      refine ⟨rfl,?_⟩
      cases x <;> kernel_rfl
    · contradiction
  · contradiction

end Abstraction


#assert_axioms Abstraction.miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.hit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.Ready.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.Ready.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.call [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
