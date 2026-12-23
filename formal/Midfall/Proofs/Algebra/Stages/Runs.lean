import Midfall.Proofs.Algebra.Rules

/-!
# Midfall.Proofs.Algebra.Stages.Runs: code that ends normally and changes only some slots

## Purpose
Most statements of the algebra proof (SPEC §10) about a piece of code say the same three things:
from some variables and some store, the code **ends normally**, **in a state with a property `Q`**,
and **changes only the slots of a set `W`**. This file gives that sentence one name, `RunsTo`, and
the rules to put such statements in a row, to weaken them and to carry a fact about the store over
the code. The forms of the stages (`Refines`, `RefinesIn`), of the quotient's pieces (`Adds`,
`AddsPiece`, `AddsTerms`, `AddsBetween`), of the transcript's steps (`WalkStep`) and of the direct
quotient's lines (`Makes`) are all "from a state with some property, `RunsTo`". Their rules are
proved with the rules here. Layer: algebra, between the meaning (`Midfall.Ir.semL`) and the typed
program.

## Main definitions
* `Meaning`: the meaning of a piece of code, from variables and a store to a result.
* `seqM`: the meaning of two pieces of code one after the other (what `semL_append` computes).
* `SameOut W σ σ'`: **the store `σ'` differs from `σ` only on the slots `W`.**
* `RunsTo m W Q V σ`: **from the variables `V` and the store `σ`, the code with meaning `m` ends
  normally, in variables and a store with `Q`, and changes only slots of `W`.**
* `Stable W R`: the store relation `R` does not look at the slots `W`.

## Main statements
* `RunsTo.seq`: **two pieces in a row**; the second may use that the first changed only `W₁`.
* `RunsTo.mono`: a weaker property, more slots.
* `RunsTo.frame`: **the frame rule**: a fact about the store that does not look at `W` holds after.
* `RunsTo.nil`, `RunsTo.block`: no code; a pair of braces around code that declares variables.
* `RunsTo.same`: a run that keeps the variables, from its three facts.

## Proof strategy
Unfold `seqM` at the normal end of the first piece; the frames compose by transitivity.

## Assumptions
None.

## Not covered
Code that ends otherwise (rejects, returns, leaves): the statements that need it say so themselves
(`Refines`, `RefinesVerdict` in `Refine.lean`).

## References
docs/STAGES.md §2; `Midfall/Ir/Sem.lean` (`semL`, `blockRes`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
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

/-- **The store `σ'` differs from `σ` only on the slots `W`**: every slot outside `W` has its old
    value. -/
def SameOut (W : Slot → Prop) (σ σ' : Store) : Prop := ∀ k, ¬ W k → σ' k = σ k

/-- Nothing changed. -/
theorem SameOut.rfl {W : Slot → Prop} {σ : Store} : SameOut W σ σ := fun _ _ => Eq.refl _

/-- More slots may have changed. -/
theorem SameOut.mono {W W' : Slot → Prop} {σ σ' : Store} (h : SameOut W σ σ')
    (hW : ∀ k, W k → W' k) : SameOut W' σ σ' :=
  fun k hk => h k fun h => hk (hW k h)

/-- **Two changes in a row**: if each changes only `W`, so do both. -/
theorem SameOut.trans {W : Slot → Prop} {σ₁ σ₂ σ₃ : Store} (h₁ : SameOut W σ₁ σ₂)
    (h₂ : SameOut W σ₂ σ₃) : SameOut W σ₁ σ₃ :=
  fun k hk => (h₂ k hk).trans (h₁ k hk)

/-- **The store relation `R` does not look at the slots `W`**: it survives every change of the
    store inside `W`. -/
def Stable (W : Slot → Prop) (R : Store → Prop) : Prop :=
  ∀ σ σ' : Store, SameOut W σ σ' → R σ → R σ'

/-- **From `V` and `σ`, the code with meaning `m` ends normally, in a state with `Q`, and changes
    only slots of `W`.**

    `Q V' σ'` is about the variables `V'` and the store `σ'` at the end; it may name `V` and `σ`.
    "Ends with the same variables" is the case `Q V' σ' = (V' = V ∧ …)`. -/
def RunsTo (m : Meaning) (W : Slot → Prop) (Q : Vars → Store → Prop) (V : Vars) (σ : Store) :
    Prop :=
  ∃ V' σ', m V σ = .next V' σ' ∧ Q V' σ' ∧ SameOut W σ σ'

section Rules
variable {m m₁ m₂ : Meaning} {W W₁ W₂ W' : Slot → Prop} {Q Q₁ Q₂ Q' : Vars → Store → Prop}
  {V : Vars} {σ : Store}

/-- **A weaker property at the end, more slots changed.** -/
theorem RunsTo.mono (h : RunsTo m W Q V σ) (hW : ∀ k, W k → W' k)
    (hQ : ∀ V' σ', Q V' σ' → Q' V' σ') : RunsTo m W' Q' V σ := by
  obtain ⟨V', σ', e, hq, hf⟩ := h
  exact ⟨V', σ', e, hQ V' σ' hq, hf.mono hW⟩

/-- **Two pieces in a row.** The first ends in a state with `Q₁`; from every such state that differs
    from `σ` only on `W₁`, the second ends in a state with `Q₂`. Then the two end in a state with
    `Q₂`, and change only slots of `W₁` or of `W₂`. -/
theorem RunsTo.seq (h₁ : RunsTo m₁ W₁ Q₁ V σ)
    (h₂ : ∀ V' σ', SameOut W₁ σ σ' → Q₁ V' σ' → RunsTo m₂ W₂ Q₂ V' σ') :
    RunsTo (seqM m₁ m₂) (fun k => W₁ k ∨ W₂ k) Q₂ V σ := by
  obtain ⟨V₁, σ₁, e₁, q₁, f₁⟩ := h₁
  obtain ⟨V₂, σ₂, e₂, q₂, f₂⟩ := h₂ V₁ σ₁ f₁ q₁
  exact ⟨V₂, σ₂, by simp only [seqM, e₁, e₂], q₂,
    (f₁.mono fun _ => .inl).trans (f₂.mono fun _ => .inr)⟩

/-- **The frame rule**: a fact `R` about the store that does not look at the slots `W` still holds
    at the end. -/
theorem RunsTo.frame {R : Store → Prop} (h : RunsTo m W Q V σ) (hs : Stable W R) (hr : R σ) :
    RunsTo m W (fun V' σ' => Q V' σ' ∧ R σ') V σ := by
  obtain ⟨V', σ', e, hq, hf⟩ := h
  exact ⟨V', σ', e, ⟨hq, hs σ σ' hf hr⟩, hf⟩

/-- **A run that keeps the variables**: from a store where `R` holds and the slots off `W` are
    the old ones, with the variables `V` unchanged. -/
theorem RunsTo.same {R : Store → Prop}
    (h : ∃ σ', m V σ = .next V σ' ∧ R σ' ∧ SameOut W σ σ') :
    RunsTo m W (fun V' σ' => V' = V ∧ R σ') V σ :=
  let ⟨σ', e, hr, hf⟩ := h
  ⟨V, σ', e, ⟨rfl, hr⟩, hf⟩

/-- **No code** ends at once, in the state it starts from. -/
theorem RunsTo.nil (C : Ctx) (env : YulSemantics.EVM.ExecEnv) (ω : Oracle) (h : Q V σ) :
    RunsTo (semL C env ω []) W Q V σ :=
  ⟨V, σ, by simp [semL], h, .rfl⟩

/-- **A pair of braces around code that declares variables.** If the body ends with new variables
    in front of the old ones, the block ends with the old ones: it forgets what its body
    declared. -/
theorem RunsTo.block {C : Ctx} {env : YulSemantics.EVM.ExecEnv} {ω : Oracle} {cs : List ACode}
    {R : Store → Prop}
    (h : RunsTo (semL C env ω cs) W (fun V' σ' => (∃ A, V' = A ++ V) ∧ R σ') V σ) :
    RunsTo (semL C env ω [.block cs]) W (fun V' σ' => V' = V ∧ R σ') V σ := by
  obtain ⟨V', σ', e, ⟨⟨A, rfl⟩, hr⟩, hf⟩ := h
  refine ⟨V, σ', ?_, ⟨rfl, hr⟩, hf⟩
  rw [semL_single, ACode.sem, e, blockRes_next]
  simp [restoreV]

end Rules

end Midfall.Proofs.Algebra.Stages
