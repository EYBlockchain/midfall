import Midfall.Compiler.Decode
import Midfall.Compiler.Polynomial

/-! Translation validation of actual compacted QVM identity segments. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

/-- Compute the check on the final bytes, after all instruction selection,
    allocation and constant remapping. The frame is supplied independently. -/
def check (alloc : Slots) (keys : Keys) (e : Expr FrR)
    (bs : List Nat) (cs : List Word256) : Bool :=
  match execute bs cs keys with
  | some t => equivalent t (symbolic alloc e)
  | none => false

theorem check_sound {alloc : Slots} {keys : Keys} {e : Expr FrR}
    {bs : List Nat} {cs : List Word256}
    (ok : check alloc keys e bs cs = true) (m : Memory) :
    (∀ b ∈ bs, b < 256) ∧
    evalQuotientIdentity bs cs (memOfρ (raw m) keys) =
      .ok ((e.eval (readSlot alloc m)).val, memOfρ (raw m) keys) := by
  unfold check at ok
  split at ok
  · rename_i t h
    obtain ⟨width, hv⟩ := execute_correct h m
    rw [Term.word, equivalent_sound ok, symbolic_correct] at hv
    exact ⟨width, hv⟩
  · contradiction

/-- Cross-language identity statement. The exact source and the exact final
    program are parameters. All evaluation results are conclusions. -/
theorem segment_correct (circuit : ConstraintSystem FrR)
    {alloc : Slots} {keys : Keys} {src : Expression FrR} {e : Expr FrR}
    {bs : List Nat} {cs : List Word256}
    (compiled : lower circuit src = some e) (ok : check alloc keys e bs cs = true)
    (m : Memory) :
    let v := e.eval (readSlot alloc m)
    Expression.evaluate (callbacks circuit (readSlot alloc m)) src = .ok v ∧
    evalQuotientIdentity bs cs (memOfρ (raw m) keys) =
      .ok (v.val, memOfρ (raw m) keys) :=
  ⟨lower_correct circuit _ compiled, (check_sound ok m).2⟩

#assert_axioms check_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms segment_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
