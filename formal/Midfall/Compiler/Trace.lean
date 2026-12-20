import Midfall.Compiler.Step

/-!
Validation of complete identity segments, from empty stack and offset 0
through exactly the last byte. No assumption about fuel or VM success.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

abbrev Keys := List (Nat × Nat)

def walk (bs : List Nat) (cs : List Word256) (keys : Keys) :
    List Op → Nat → List Term → Option (List Term)
  | [], pc, xs => if pc = bs.length then some xs else none
  | o :: ops, pc, xs =>
    if pc + o.width ≤ bs.length ∧ bs.getD pc 0 = o.code ∧ o.operands bs cs pc keys then
      (o.run xs).bind (walk bs cs keys ops (pc + o.width))
    else none

theorem walk_correct {bs : List Nat} {cs : List Word256} {keys : Keys}
    {ops : List Op} {pc fuel : Nat} {xs ys : List Term}
    (ok : walk bs cs keys ops pc xs = some ys)
    (bound : bs.length ≤ pc + fuel) (m : Memory) :
    evalQuotientIdentityLoop.go bs cs fuel pc (stackWords m xs) (memOfρ (raw m) keys) =
      .ok (stackWords m ys, memOfρ (raw m) keys) := by
  induction ops generalizing pc xs fuel with
  | nil =>
    rw [walk] at ok
    split at ok
    · rename_i h
      cases ok
      cases fuel <;> simp [evalQuotientIdentityLoop.go, h]
    · contradiction
  | cons op ops ih =>
    rw [walk] at ok
    split at ok
    · rename_i h
      obtain ⟨space, same, reads⟩ := h
      have pos := op.width_pos
      have live : pc < bs.length := by omega
      obtain ⟨zs, hz, next⟩ := Option.bind_eq_some_iff.mp ok
      cases fuel with
      | zero => omega
      | succ n =>
        rw [evalQuotientIdentityLoop.go, ite_eq_left live, same, run_step reads hz m]
        exact ih (pc := pc + op.width) next (fuel := n) (by omega)
    · contradiction

def result (bs : List Nat) (cs : List Word256) (keys : Keys) (ops : List Op) : Option Term :=
  match walk bs cs keys ops 0 [] with
  | some [v] => some v
  | _ => none

theorem result_correct {bs : List Nat} {cs : List Word256} {keys : Keys}
    {ops : List Op} {v : Term} (ok : result bs cs keys ops = some v) (m : Memory) :
    evalQuotientIdentity bs cs (memOfρ (raw m) keys) =
      .ok (v.word m, memOfρ (raw m) keys) := by
  unfold result at ok
  split at ok
  · rename_i v' h
    cases ok
    unfold evalQuotientIdentity evalQuotientIdentityLoop
    have loop := walk_correct h (fuel := bs.length) (by omega) m
    change evalQuotientIdentityLoop.go bs cs bs.length 0 [] _ = _ at loop
    rw [loop]
    rfl
  · contradiction

#assert_axioms walk_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms result_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
