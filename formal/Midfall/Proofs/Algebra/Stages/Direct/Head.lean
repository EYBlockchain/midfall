import Midfall.Gen.Plan.Direct.Section
import Midfall.Proofs.Algebra.Stages.Direct.Sums
import Midfall.Proofs.Algebra.Stages.Quotient.Prologue

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Head: the lines around the identities

## Purpose
Before the identities the section sets all sums to 0 and makes the table of the powers of `y`; after
them it stores minus the main sum. This file proves what these lines do. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `zero_sem`: **all sums are 0**, so they are the sums after no identity.
* `powTable_sem`: **the table has `y^k` for all `k < m`.**
* `result_sem`: **the result is minus the main sum.**

## Proof strategy
Two loops, each with the invariant "the first `k` words are written" (`forN_keep`, `forN_rule`). The
power of `y` in the second loop is a variable from outside the loop.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`zeroPC`, `powersPC`, `resultPC`); PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Assumptions (r)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient (batched)

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r} {y : Scal}

/-- **All sums are set to 0**: then they are the sums after no identity. No other slot changes. -/
theorem zero_sem (V : Vars) (σ : Store) :
    ∃ σ', (zeroPC D).toACode.sem C env ω V σ = .next V σ' ∧ Sums D y [] σ' ∧
      ∀ s, (∀ t, s ≠ accSlot t) → σ' s = σ s := by
  -- Strategy: without a bucket one store. Otherwise the loop: `n` iterations for the buckets, the
  -- last one for the main sum.
  have h0 : ∀ t : Target, wd (batched y t [] * y ^ (D.P.m - ([] : List (Target × Scal)).length)) =
      0 := fun t => by simp [batched, wd]
  by_cases hn : D.P.cols.length = 0
  · refine ⟨σ.set (.mem "numer" 0) 0, ?_, fun t ht => ?_, fun s hs => ?_⟩
    · simp [zeroPC, hn, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval]
    · rw [h0]
      cases t with
      | main => simp [accSlot, Store.set]
      | sel s => exact absurd (ht s rfl) (by omega)
    · have := hs .main
      simp only [accSlot] at this
      simp [Store.set, this]
  · let slot (i : Nat) : Slot := .mem (if i < D.P.cols.length then "sel" else "numer")
      (if i < D.P.cols.length then i else 0)
    have hslot : ∀ i, ∃ t, slot i = accSlot t := fun i => by
      by_cases hi : i < D.P.cols.length
      · exact ⟨.sel i, by simp [slot, hi, accSlot]⟩
      · exact ⟨.main, by simp [slot, hi, accSlot]⟩
    obtain ⟨σ', e, h1, h2⟩ : ∃ σ', (zeroPC D).toACode.sem C env ω V σ = .next V σ' ∧
        (∀ i < D.P.cols.length + 1, σ' (slot i) = 0) ∧
        ∀ s, (∀ t, s ≠ accSlot t) → σ' s = σ s := by
      simp only [zeroPC, hn, ite_false, PCode.toACode, wordLoop]
      refine forN_keep (fun j V' σ' => (∃ w, V' = ("q_o", w) :: V) ∧
          (∀ i < j, σ' (slot i) = 0) ∧ ∀ s, (∀ t, s ≠ accSlot t) → σ' s = σ s)
        (by simp only [toACodeL, PCode.toACode, semL, ACode.sem]; rfl)
        ⟨⟨_, rfl⟩, by simp, fun _ _ => rfl⟩
        (fun j _ V' σ' ⟨⟨w, hV⟩, h1, h2⟩ => ?_)
        fun W τ ⟨⟨w, hW⟩, h⟩ => ⟨by simp [hW, restoreV], h⟩
      subst hV
      refine ⟨("q_o", Op2.add.eval w 32) :: V, σ'.set (slot j) 0, ?_, ⟨_, rfl⟩,
        fun i hi => ?_, fun s hs => ?_⟩
      · simp [iterStep, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval,
          look_cons, vset, restoreV, slot]
      · by_cases h : slot i = slot j
        · simp [Store.set, h]
        · simp only [Store.set, h, ite_false]
          exact h1 i (by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
                         · exact h'
                         · exact absurd rfl h)
      · obtain ⟨t, ht⟩ := hslot j
        simp only [Store.set, ht, hs t, ite_false]
        exact h2 s hs
    refine ⟨σ', e, fun t ht => ?_, h2⟩
    rw [h0]
    cases t with
    | main => simpa [slot, accSlot] using h1 D.P.cols.length (by omega)
    | sel s =>
        have hs := ht s rfl
        simpa [slot, accSlot, hs] using h1 s (by omega)

/-- **The table of the powers of `y`**: word `k` is `y^k` for all `k < m`. Nothing else changes. -/
theorem powTable_sem {V : Vars} (hr : look V "q_r" = some rW) (hy : look V "y" = some (wd y))
    (σ : Store) :
    ∃ σ', (powersPC D).toACode.sem C env ω V σ = .next V σ' ∧
      (∀ k < D.P.m, σ' (.mem "spow" k) = wd (y ^ k)) ∧
      ∀ s, (∀ i, s ≠ .mem "spow" i) → σ' s = σ s := by
  -- Strategy: the invariant: the variable is the next power, and the first `j` words are written.
  simp only [powersPC, PCode.toACode, toACodeL]
  refine block_rule ?_
  rw [semL_cons_next _ (V' := ("q_y_pow", wd (y ^ 0)) :: V) (σ' := σ)
    (by rw [pow_zero, wd_one]; rfl), semL_single]
  refine forN_rule (fun j V' σ' =>
      (∃ w, V' = ("q_p", w) :: ("q_y_pow", wd (y ^ j)) :: V) ∧
      (∀ i < j, σ' (.mem "spow" i) = wd (y ^ i)) ∧
      ∀ s, (∀ i, s ≠ .mem "spow" i) → σ' s = σ s)
    (by simp only [semL, ACode.sem]; rfl) ⟨⟨_, rfl⟩, by simp, fun _ _ => rfl⟩
    (fun j _ V' σ' ⟨⟨w, hV⟩, h1, h2⟩ => ?_)
    fun W τ ⟨⟨w, hW⟩, h1, h2⟩ => ⟨⟨[("q_y_pow", _)], by simp [hW, restoreV]; rfl⟩, h1, h2⟩
  subst hV
  refine ⟨("q_p", Op2.add.eval w 32) :: ("q_y_pow", wd (y ^ (j + 1))) :: V,
    σ'.set (.mem "spow" j) (wd (y ^ j)), ?_, ⟨_, rfl⟩, fun i hi => ?_, fun k hk => ?_⟩
  · simp [iterStep, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset, restoreV, hr,
      hy, wd_mul, ← pow_succ]
  · by_cases h : i = j
    · simp [Store.set, h]
    · simpa [Store.set, h] using h1 i (by omega)
  · simpa [Store.set, hk j] using h2 k hk

/-- **The result is minus the main sum.** -/
theorem result_sem {V : Vars} (hr : look V "q_r" = some rW) {σ : Store} {a : Scal}
    (ha : σ (.mem "numer" 0) = wd a) :
    (resultPC D).toACode.sem C env ω V σ = .next V
      (σ.set (.mem "data" (dataIx D.A.dataBase D.A.quotEval)) (wd (-a))) := by
  have h1 : Op3.eval .addmod 0 (Op2.eval .sub rW (wd a)) rW = wd (-a) := by
    have := (loose_wd 0).add (loose_wd a).neg
    rwa [zero_add, show wd 0 = 0 by simp [wd]] at this
  simp only [resultPC, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, hr, ha,
    Option.getD_some]
  rw [← h1]; rfl

end

end Midfall.Proofs.Algebra.Stages.Direct
