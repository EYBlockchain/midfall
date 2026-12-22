import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Algebra.Stages.Refine

/-!
# Midfall.Proofs.Algebra.Stages.Scope: a stage computed inside a pair of braces

## Purpose
`Refines` (Refine.lean) says nothing about the variables after a piece of code except the flags.
That is not enough to put pieces in a row **inside a block**: the block drops the variables that
its body declared, so one must know that the body declared them in front of the old ones. The
opening section is one block with a list of blocks in it (`Pcs.yul`). On the good path each of them
leaves the variables exactly as they were: its own variables end with it, and it sets `success` to
the value 1 that it has. `RefinesIn` is `Refines` with that. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `RefinesIn W Sin Sout f m`: **the code `m` computes the stage `f` and leaves the variables
  unchanged**.

## Main statements
* `RefinesIn.refines`: it gives `Refines`.
* `RefinesIn.block`: a pair of braces around the code changes nothing.

## Proof strategy
Case analysis on the stage's result, as in Refine.lean. For `block`: leaving a scope that has the
variables of its entry changes nothing (`restoreV_same`).

## Assumptions
None.

## Not covered
Code that leaves another value in `success` or declares variables for later sections.

## References
`Midfall/Ir/Sem.lean` (`ACode.sem`, the case `block`); docs/STAGES.md §2.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall.Ir

/-- **The code with meaning `m` computes the stage `f` and leaves the variables unchanged.**

    In words: from variables with the flags and a store that represents the input `a` (`Sin a`), if
    `f a = some b` the code ends normally with the same variables and a store that represents `b`
    (`Sout b`), and it changes only slots in `W`; if `f a = none` it rejects.

    Used by the sub-blocks of the opening section (`Stages/Opening/`). -/
def RefinesIn {α β : Type} (W : Slot → Prop) (Sin : α → Store → Prop) (Sout : β → Store → Prop)
    (f : α → Option β) (m : Meaning) : Prop :=
  ∀ a V σ, Flags V → Sin a σ →
    match f a with
    | some b => ∃ σ', m V σ = .next V σ' ∧ Sout b σ' ∧ ∀ k, ¬ W k → σ' k = σ k
    | none => m V σ = .reject

section Rules
variable {α β γ : Type} {W : Slot → Prop} {Sin : α → Store → Prop} {Sout : β → Store → Prop}
  {f : α → Option β} {m : Meaning}

/-- The same variables have the flags. -/
theorem RefinesIn.refines (h : RefinesIn W Sin Sout f m) : Refines W Sin Sout f m := by
  intro a V σ hV ha
  have h' := h a V σ hV ha
  cases hf : f a with
  | none => rw [hf] at h'; exact h'
  | some b =>
      rw [hf] at h'
      obtain ⟨σ', hm, hb, hfr⟩ := h'
      exact ⟨V, σ', hm, hV, hb, hfr⟩

/-- **A pair of braces around the code** changes nothing. -/
theorem RefinesIn.block {C : Ctx} {env : YulSemantics.EVM.ExecEnv} {ω : Oracle} {cs : List ACode}
    (h : RefinesIn W Sin Sout f (semL C env ω cs)) :
    RefinesIn W Sin Sout f (semL C env ω [.block cs]) := by
  intro a V σ hV ha
  have h' := h a V σ hV ha
  rw [semL_single, ACode.sem]
  cases hf : f a with
  | none =>
      rw [hf] at h'
      have hm : semL C env ω cs V σ = .reject := h'
      simp [hm, blockRes]
  | some b =>
      rw [hf] at h'
      obtain ⟨σ', hm, hb, hfr⟩ := h'
      exact ⟨σ', by rw [hm, blockRes_next, restoreV_same V V rfl], hb, hfr⟩

end Rules

end Midfall.Proofs.Algebra.Stages
