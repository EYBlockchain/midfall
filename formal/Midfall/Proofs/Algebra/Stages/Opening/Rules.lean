import Midfall.Ir.Blocks.Transcript.Segment
import Midfall.Proofs.Algebra.Local
import Midfall.Proofs.Algebra.Stages.Scope
import Midfall.Proofs.Code
import Midfall.Proofs.Lists

/-!
# Midfall.Proofs.Algebra.Stages.Opening.Rules: lists, and rules for blocks of stores

## Purpose
What the sub-blocks of the opening section need besides the rules of `Local.lean`: those rules are
about blocks that change variables only, and these blocks write. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `getD_lt`, `zipIdx_map_range`, `zipIdx_drop_one`: lists with positions.
* `semL_up`: **an unrolled block, by an invariant** on the variables and the store.
* `refinesIn_own`: **a block that declares its own variables**: how every sub-block here meets
  `RefinesIn`.
* `stores_sem`: **a run of stores** to words in a row.

## Proof strategy
Induction on the number of groups or of stores.

## Assumptions
None.

## Not covered
Loops: `forIter_inv` is used as it is.

## References
`Midfall/Proofs/Algebra/Local.lean`, `Midfall/Proofs/Algebra/Stages/Scope.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall.Ir

/-- A default is not used inside the list. -/
theorem getD_lt {α : Type} (l : List α) (d : α) {k : ℕ} (h : k < l.length) : l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A list with its positions, as a list over the positions. -/
theorem zipIdx_map_range {α β : Type} (f : α × ℕ → β) (d : α) (l : List α) :
    l.zipIdx.map f = (List.range l.length).map fun k => f (l.getD k d, k) := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  have hk : k < l.length := by simpa using h₁
  simp [List.getElem?_eq_getElem hk]

/-- A list with its positions, without its first element. -/
theorem zipIdx_drop_one {α : Type} (d : α) (l : List α) :
    l.zipIdx.drop 1 = (List.range (l.length - 1)).map fun k => (l.getD (k + 1) d, k + 1) := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  have hk : k + 1 < l.length := by simp at h₁; omega
  simp [List.getElem?_eq_getElem hk, Nat.add_comm 1 k]

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- **An unrolled block, by an invariant** on the variables and the store: if group `k < m` takes a
    state with `I k` to one with `I (k + 1)`, the `m` groups take `I 0` to `I m`. -/
theorem semL_up (g : ℕ → List ACode) (I : ℕ → Vars → Store → Prop) : ∀ m : ℕ,
    (∀ k < m, ∀ V σ, I k V σ →
      ∃ V' σ', semL C env ω (g k) V σ = .next V' σ' ∧ I (k + 1) V' σ') →
    ∀ V σ, I 0 V σ →
      ∃ V' σ', semL C env ω ((List.range m).flatMap g) V σ = .next V' σ' ∧ I m V' σ'
  | 0, _, V, σ, h => ⟨V, σ, rfl, h⟩
  | m + 1, hs, V, σ, h => by
      obtain ⟨V₁, σ₁, h₁, i₁⟩ := semL_up g I m (fun k hk => hs k (by omega)) V σ h
      obtain ⟨V₂, σ₂, h₂, i₂⟩ := hs m (by omega) V₁ σ₁ i₁
      refine ⟨V₂, σ₂, ?_, i₂⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, semL_append_next _ h₁, h₂]

/-- **A block that declares its own variables and never rejects**: it is enough that its statements
    end with their variables in front of the outer ones. -/
theorem refinesIn_own {α β : Type} {W : Slot → Prop} {Sin : α → Store → Prop}
    {Sout : β → Store → Prop} {f : α → β} {cs : List ACode}
    (h : ∀ a V σ, Flags V → Sin a σ → ∃ A σ', semL C env ω cs V σ = .next (A ++ V) σ' ∧
      Sout (f a) σ' ∧ ∀ k, ¬ W k → σ' k = σ k) :
    RefinesIn W Sin Sout (fun a => some (f a)) (semL C env ω [.block cs]) := by
  intro a V σ hV ha
  obtain ⟨A, σ', h₁, h₂, h₃⟩ := h a V σ hV ha
  refine ⟨σ', ?_, h₂, h₃⟩
  rw [semL_single, ACode.sem, h₁, blockRes_next, restoreV_own _ _ _ rfl]

/-- **A run of stores**: word `b + k` of the region `reg` gets the value `a k` of the expression
    `e k`, for `k < n`, when no value depends on the store. Nothing else changes. -/
theorem stores_sem (reg : RegionName) (b n : ℕ) (e : ℕ → PExpr) (a : ℕ → U256) (V : Vars)
    (st : ℕ → PCode) (hst : ∀ k, ∃ A, (st k).toACode = .store A reg (b + k) (e k).toAExpr)
    (he : ∀ k < n, ∀ τ : Store, (e k).toAExpr.eval env V τ = a k) (σ : Store) :
    ∃ τ, semL C env ω (toACodeL ((List.range n).map st)) V σ = .next V τ ∧
      (∀ k < n, τ (.mem reg (b + k)) = a k) ∧
      ∀ j, (∀ k < n, j ≠ .mem reg (b + k)) → τ j = σ j := by
  induction n with
  | zero => exact ⟨σ, rfl, fun k hk => absurd hk (by omega), fun _ _ => rfl⟩
  | succ n ih =>
      obtain ⟨τ, h₁, h₂, h₃⟩ := ih fun k hk => he k (by omega)
      obtain ⟨A, hA⟩ := hst n
      refine ⟨τ.set (.mem reg (b + n)) (a n), ?_, fun k hk => ?_, fun j hj => ?_⟩
      · rw [List.range_succ, List.map_append, toACodeL_append, semL_append_next _ h₁]
        simp only [List.map_cons, List.map_nil, toACodeL, hA, semL, ACode.sem,
          he n (Nat.lt_succ_self n) τ]
      · by_cases hkn : k = n
        · subst hkn; simp [Store.set]
        · simp only [Store.set, Slot.mem.injEq, true_and, Nat.add_left_cancel_iff, hkn, ite_false]
          exact h₂ k (by omega)
      · have h := hj n (Nat.lt_succ_self n)
        simp only [Store.set, h, ite_false]
        exact h₃ j fun k hk => hj k (by omega)

end

end Midfall.Proofs.Algebra.Stages
