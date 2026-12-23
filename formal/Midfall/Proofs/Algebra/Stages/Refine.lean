import Midfall.Proofs.Algebra.Field.Word
import Midfall.Proofs.Algebra.Stages.Runs

/-!
# Midfall.Proofs.Algebra.Stages.Refine: a section of the code computes a typed stage

## Purpose
The algebra proof (SPEC §10, docs/STAGES.md) reads the main block as a chain of *stages*: total
functions over field and group values, one per section of the code. This file fixes, once, what it
means for a section to compute a stage, and proves that such statements compose. The theorem of each
of the seven sections (groups W1 to W7 of docs/STAGES.md) has this form, and their composition
(`Stages/Chain.lean`) uses only the lemmas here.
Layer: algebra, between the meaning (`Midfall.Ir.semL`) and the typed program.

## Main definitions
* `Flags`: the two variables every section relies on: `success = 1` and `r` is the modulus.
* `Refines W Sin Sout f m`: **the piece of code with meaning `m` computes the stage `f`**. From
  variables with the flags and a store that represents the input `a`: if `f a = some b` the code
  ends normally, with the flags, in a store that represents `b` and differs from the first one
  only on the slots `W` (`RunsTo`, `Runs.lean`); if `f a = none` the code rejects.
* `RefinesVerdict Sin v m`: the last piece returns the word 1 when the verdict `v` holds and
  rejects otherwise.

The meaning of code (`Meaning`), the sequence of two pieces (`seqM`) and the relations that do not
look at some slots (`Stable`) are in `Runs.lean`.

## Main statements
* `Refines.comp`: two stages in sequence.
* `Refines.mono`: change of the relations.
* `Refines.verdict`: a chain that ends with the verdict piece returns 1 exactly when the typed
  program says so, and never returns another word.

## Proof strategy
Split on the stage's result; on a result, the rules of `RunsTo` (`RunsTo.seq`, `RunsTo.mono`).

## Assumptions
None.

## Not covered
A section that can end with `success = 0`: it has no statement of this form. This happens only on
calldata that is not an encoding (the multi-open defers its failures to the final pairing's
check); that half of the proof is `garbage` (`Stages/Garbage/Accepted.lean`, docs/STAGES.md §3).

## References
docs/SKELETON.md §3.3; docs/STAGES.md §2.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256)
open Midfall.Ir

/-- **The flags**: `success` is 1 and `r` is the modulus of the scalar field. True at every cut
    between two sections on calldata that is an encoding. -/
def Flags (V : Vars) : Prop := look V "success" = some 1 ∧ look V "r" = some rW

/-- **The code with meaning `m` computes the stage `f`.**

    `Sin a σ`: the store `σ` represents the stage's input `a`. `Sout b σ`: it represents the
    output `b`. `W`: the slots the code may change. -/
def Refines {α β : Type} (W : Slot → Prop) (Sin : α → Store → Prop) (Sout : β → Store → Prop)
    (f : α → Option β) (m : Meaning) : Prop :=
  ∀ a V σ, Flags V → Sin a σ →
    match f a with
    | some b => RunsTo m W (fun V' σ' => Flags V' ∧ Sout b σ') V σ
    | none => m V σ = .reject

/-- **The last piece computes the verdict**: it returns the word 1 when `v a` holds and rejects
    otherwise. -/
def RefinesVerdict {α : Type} (Sin : α → Store → Prop) (v : α → Prop) (m : Meaning) : Prop :=
  ∀ a V σ, Flags V → Sin a σ →
    (v a → ∃ σ', m V σ = .returned 1 σ') ∧ (¬ v a → m V σ = .reject)

/-- **Stages compose.** The sequence of two pieces computes the composition of their stages and
    changes at most what either changes. -/
theorem Refines.comp {α β γ : Type} {W₁ W₂ : Slot → Prop} {S₁ : α → Store → Prop}
    {S₂ : β → Store → Prop} {S₃ : γ → Store → Prop} {f : α → Option β} {g : β → Option γ}
    {m₁ m₂ : Meaning} (h₁ : Refines W₁ S₁ S₂ f m₁) (h₂ : Refines W₂ S₂ S₃ g m₂) :
    Refines (fun k => W₁ k ∨ W₂ k) S₁ S₃ (fun a => (f a).bind g) (seqM m₁ m₂) := by
  -- Strategy: split on the first stage's result, then on the second's. A rejection of either piece
  -- is the sequence's; two results compose by `RunsTo.seq`.
  intro a V σ hV ha
  have h := h₁ a V σ hV ha
  beta_reduce
  cases hf : f a with
  | none =>
      rw [hf] at h
      have hm : m₁ V σ = .reject := h
      simp [seqM, hm]
  | some b =>
      rw [hf] at h
      rw [Option.bind_some]
      cases hg : g b with
      | none =>
          obtain ⟨V', σ', hm, ⟨hV', hb⟩, -⟩ := h
          have h' := h₂ b V' σ' hV' hb
          rw [hg] at h'
          show seqM m₁ m₂ V σ = .reject
          simp [seqM, hm, h']
      | some c =>
          exact RunsTo.seq h fun V' σ' _ ⟨hV', hb⟩ => by
            have h' := h₂ b V' σ' hV' hb
            rwa [hg] at h'

/-- Weaker output relation, larger set of changed slots. -/
theorem Refines.mono {α β : Type} {W W' : Slot → Prop} {Sin : α → Store → Prop}
    {Sout Sout' : β → Store → Prop} {f : α → Option β} {m : Meaning}
    (h : Refines W Sin Sout f m) (hW : ∀ k, W k → W' k) (hS : ∀ b σ, Sout b σ → Sout' b σ) :
    Refines W' Sin Sout' f m := by
  intro a V σ hV ha
  have h' := h a V σ hV ha
  cases hf : f a with
  | none => rw [hf] at h'; exact h'
  | some b =>
      rw [hf] at h'
      exact RunsTo.mono h' hW fun _ σ' ⟨hV', hb⟩ => ⟨hV', hS b σ' hb⟩

/-- **A chain that ends with the verdict.** It returns the word 1 exactly when the stages give a
    state that the verdict accepts, and it never returns another word. -/
theorem Refines.verdict {α β : Type} {W : Slot → Prop} {S₁ : α → Store → Prop}
    {S₂ : β → Store → Prop} {f : α → Option β} {v : β → Prop} {m₁ m₂ : Meaning}
    (h₁ : Refines W S₁ S₂ f m₁) (h₂ : RefinesVerdict S₂ v m₂) (a : α) (V : Vars) (σ : Store)
    (hV : Flags V) (ha : S₁ a σ) :
    ((∃ w σ', seqM m₁ m₂ V σ = .returned w σ') ↔ ∃ b, f a = some b ∧ v b) ∧
      ∀ w σ', seqM m₁ m₂ V σ = .returned w σ' → w = 1 := by
  have h := h₁ a V σ hV ha
  cases hf : f a with
  | none =>
      rw [hf] at h
      have hm : m₁ V σ = .reject := h
      simp [seqM, hm]
  | some b =>
      rw [hf] at h
      obtain ⟨V', σ', hm, ⟨hV', hb⟩, -⟩ := h
      obtain ⟨hy, hn⟩ := h₂ b V' σ' hV' hb
      have hs : seqM m₁ m₂ V σ = m₂ V' σ' := by simp [seqM, hm]
      rw [hs]
      by_cases hv : v b
      · obtain ⟨σ'', hr⟩ := hy hv
        rw [hr]
        exact ⟨⟨fun _ => ⟨b, rfl, hv⟩, fun _ => ⟨1, σ'', rfl⟩⟩,
          fun w τ hw => by cases hw; rfl⟩
      · rw [hn hv]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rintro ⟨w, τ, hw⟩; cases hw
        · rintro ⟨c, hc, hvc⟩; cases hc; exact absurd hvc hv
        · intro w τ hw; cases hw

end Midfall.Proofs.Algebra.Stages
