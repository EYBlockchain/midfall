import Midfall.Proofs.Algebra.Field.Word
import Midfall.Proofs.Algebra.Rules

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
* `seqM`: the meaning of two pieces of code one after the other (what `semL_append` computes).
* `Flags`: the two variables every section relies on: `success = 1` and `r` is the modulus.
* `Refines W Sin Sout f m`: **the piece of code with meaning `m` computes the stage `f`**. From
  variables with the flags and a store that represents the input `a`: if `f a = some b` the code
  ends normally, with the flags, in a store that represents `b` and differs from the first one
  only on the slots `W`; if `f a = none` the code rejects.
* `RefinesVerdict Sin v m`: the last piece returns the word 1 when the verdict `v` holds and
  rejects otherwise.
* `Stable W R`: the store relation `R` does not look at the slots `W`.

## Main statements
* `Refines.comp`: two stages in sequence.
* `Refines.mono`: change of the relations.
* `Refines.verdict`: a chain that ends with the verdict piece returns 1 exactly when the typed
  program says so, and never returns another word.

## Proof strategy
Unfold and split on the stage's result.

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

/-- The meaning of a piece of code: from variables and a store to a result. -/
abbrev Meaning : Type := Vars → Store → Res

/-- **Two pieces in sequence**: the second runs after a normal end of the first; any other result
    of the first is the result. -/
def seqM (m₁ m₂ : Meaning) : Meaning := fun V σ =>
  match m₁ V σ with
  | .next V' σ' => m₂ V' σ'
  | r => r

/-- `semL` of an append is the sequence of the two meanings. -/
theorem semL_seqM (C : Ctx) (env : YulSemantics.EVM.ExecEnv) (ω : Oracle) (cs ds : List ACode) :
    semL C env ω (cs ++ ds) = seqM (semL C env ω cs) (semL C env ω ds) := by
  funext V σ
  rw [semL_append, seqM]
  cases semL C env ω cs V σ <;> rfl

/-- **The flags**: `success` is 1 and `r` is the modulus of the scalar field. True at every cut
    between two sections on calldata that is an encoding. -/
def Flags (V : Vars) : Prop := look V "success" = some 1 ∧ look V "r" = some rW

/-- **The store relation `R` does not look at the slots `W`**: it survives every change of the
    store inside `W`. -/
def Stable (W : Slot → Prop) (R : Store → Prop) : Prop :=
  ∀ σ σ' : Store, (∀ k, ¬ W k → σ' k = σ k) → R σ → R σ'

/-- **The code with meaning `m` computes the stage `f`.**

    `Sin a σ`: the store `σ` represents the stage's input `a`. `Sout b σ`: it represents the
    output `b`. `W`: the slots the code may change. -/
def Refines {α β : Type} (W : Slot → Prop) (Sin : α → Store → Prop) (Sout : β → Store → Prop)
    (f : α → Option β) (m : Meaning) : Prop :=
  ∀ a V σ, Flags V → Sin a σ →
    match f a with
    | some b => ∃ V' σ', m V σ = .next V' σ' ∧ Flags V' ∧ Sout b σ' ∧
        ∀ k, ¬ W k → σ' k = σ k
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
      obtain ⟨V', σ', hm, hV', hb, hfr⟩ := h
      have h' := h₂ b V' σ' hV' hb
      have hs : seqM m₁ m₂ V σ = m₂ V' σ' := by simp [seqM, hm]
      rw [Option.bind_some, hs]
      cases hg : g b with
      | none => rw [hg] at h'; exact h'
      | some c =>
          rw [hg] at h'
          obtain ⟨V'', σ'', hm', hV'', hc, hfr'⟩ := h'
          exact ⟨V'', σ'', hm', hV'', hc, fun k hk =>
            (hfr' k fun h => hk (.inr h)).trans (hfr k fun h => hk (.inl h))⟩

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
      obtain ⟨V', σ', hm, hV', hb, hfr⟩ := h'
      exact ⟨V', σ', hm, hV', hS b σ' hb, fun k hk => hfr k fun h => hk (hW k h)⟩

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
      obtain ⟨V', σ', hm, hV', hb, -⟩ := h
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
