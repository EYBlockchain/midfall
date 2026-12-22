import Midfall.Proofs.Algebra.Stages.QuotientPlan

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Finish: the last lines of the quotient block

## Purpose
After the last identity the quotient block multiplies each bucket by the power of `y` that it still
misses, and stores minus the main accumulator at `QUOTIENT_EVAL_MPTR`, the value that the linearized
commitment must open to. This file proves it. Layer: algebra (SPEC §10).

## Main definitions
* `tailLines`: the tails that have a line, each with its bucket.

## Main statements
* `tails_sem`: the buckets times their last powers.
* `finish_sem`: **the last lines of the block.**

## Proof strategy
`tails_sem` is an induction on the list of tails, for any number of the first bucket: a tail that is
0 has no line and leaves its bucket, which is the bucket times `y^0`; the others are one block each.
The stored value is `wd_sub` for `0 - a`.

## Assumptions
None.

## Not covered
That the results are the batched sums of the identities: `program_closed`
(`Midfall/Proofs/Quotient/Program.lean`).

## References
`Midfall/Ir/Blocks/Quotient/Tail.lean` (`qTailsPC`, `qExpectedPC`),
`Midfall/Gen/Plan/Quotient/Parts.lean` (`partsOf`); template `QuotientNumeratorBlock.yul:1207-1228`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-- **The tails that have a line**: those that are not 0, each with the number of its bucket; the
    first bucket has the number `k`. The planner's list (`partsOf`) is this one for `k = 0`. -/
def tailLines (ts : List ℕ) (k : ℕ) : List SelTail :=
  (ts.zipIdx k).filterMap fun t => if t.1 = 0 then none else some ⟨t.2, t.1⟩

section Tails
variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- **The buckets' last powers.**

    In words: let the buckets from number `k` on, one for each tail of `ts`, hold the values `b`,
    and let `y^t` be in the table for every tail `t` that is not 0. Then the lines multiply each of
    these buckets by `y` to its tail, and change nothing else. -/
theorem tails_sem (cfg : QCfg) (len : ℕ) {V : Vars} (hr : look V "r" = some rW) (y : Fr r)
    (b : ℕ → Fr r) : ∀ (ts : List ℕ) (k : ℕ) (σ : Store),
      (∀ s, k ≤ s → s < k + ts.length → σ (.mem "sel" s) = wd (b s)) →
      (∀ t ∈ ts, t = 0 ∨ σ (.mem "spow" t) = wd (y ^ t)) →
      ∃ σ', semL C env ω (toACodeL (qTailsPC cfg len (tailLines ts k))) V σ = .next V σ' ∧
        (∀ s, k ≤ s → s < k + ts.length →
          σ' (.mem "sel" s) = wd (b s * y ^ ts.getD (s - k) 0)) ∧
        ∀ i, (∀ s, k ≤ s → s < k + ts.length → i ≠ .mem "sel" s) → σ' i = σ i := by
  intro ts
  induction ts with
  | nil =>
    intro k σ _ _
    exact ⟨σ, rfl, fun s h1 h2 => absurd h2 (by simpa using h1), fun _ _ => rfl⟩
  | cons t ts ih =>
    intro k σ hb hp
    simp only [List.length_cons] at hb ⊢
    obtain ⟨p1, p2⟩ := List.forall_mem_cons.1 hp
    -- the line of the first bucket, if there is one
    obtain ⟨σ₁, e₁, b₁, f₁⟩ : ∃ σ₁,
        semL C env ω (toACodeL (qTailsPC cfg len (tailLines (t :: ts) k))) V σ =
          semL C env ω (toACodeL (qTailsPC cfg len (tailLines ts (k + 1)))) V σ₁ ∧
        σ₁ (.mem "sel" k) = wd (b k * y ^ t) ∧ ∀ i, i ≠ .mem "sel" k → σ₁ i = σ i := by
      have h1 := hb k le_rfl (by omega)
      by_cases h0 : t = 0
      · refine ⟨σ, by simp [tailLines, h0], by simp [h0, h1], fun _ _ => rfl⟩
      · have h2 := p1.resolve_left h0
        refine ⟨σ.set (.mem "sel" k) (wd (b k * y ^ t)), ?_, by simp [Store.set],
          fun i hi => by simp [Store.set, hi]⟩
        have e : tailLines (t :: ts) k = ⟨k, t⟩ :: tailLines ts (k + 1) := by
          simp [tailLines, h0]
        have h3 : (ACode.block (toACodeL [.letE "q_sel_ptr" (padd (selPE cfg len) (ph (32 * k))),
            .store (pv "q_sel_ptr") "sel" k (pmulmod (.load (pv "q_sel_ptr") "sel" k)
              (.load (padd (ph (cfg.spowAddr len)) (ph (32 * t))) "spow" t) (pv "r"))])).sem
            C env ω V σ = .next V (σ.set (.mem "sel" k) (wd (b k * y ^ t))) := by
          simp [toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval, look_cons,
            hr, h1, h2, wd_mul, restoreV]
        rw [e, qTailsPC, List.map_cons, toACodeL, PCode.toACode, semL_cons_next _ h3]
        rfl
    obtain ⟨σ', e₂, b₂, f₂⟩ := ih (k + 1) σ₁
      (fun s h1 h2 => (f₁ _ (by simp; omega)).trans (hb s (by omega) (by omega)))
      fun t ht => (p2 t ht).imp id fun h => (f₁ _ (by simp)).trans h
    refine ⟨σ', e₁.trans e₂, fun s h1 h2 => ?_, fun i hi => ?_⟩
    · by_cases h : s = k
      · subst h
        rw [f₂ _ fun s' h1 _ => by simp; omega, b₁]; simp
      · rw [b₂ s (by omega) (by omega), show s - k = s - (k + 1) + 1 by omega, List.getD_cons_succ]
    · rw [f₂ i fun s h1 h2 => hi s (by omega) (by omega), f₁ i (hi k le_rfl (by omega))]

end Tails

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G}

/-- **The last lines of the block.**

    In words: start where the trash arguments end, with the accumulators `a` in memory. The lines
    multiply each bucket by `y` to its tail, and store minus the main accumulator at
    `QUOTIENT_EVAL_MPTR`. They change the buckets and that word only. The variables from outside the
    block are unchanged, below those that the block has declared (`∃ A, V' = A ++ V0`).

    For the main accumulator 0 the stored word is 0, not `r`: the subtraction is reduced.

    Used by the theorem on the quotient block, `quotient_sem`. -/
theorem finish_sem (S : QSetting C p vk Q D) {V0 V : Vars}
    (hV : Inner V0 (wd rd.y) V) {a : Accs r} {σ : Store} (ha : AccRep Q.cfg rd.y a σ) :
    ∃ V' σ', semL C env ω (toACodeL (qFinishPC Q.cfg (qLen Q) Q.parts.tails Q.parts.quotEval)) V σ =
        .next V' σ' ∧ (∃ A, V' = A ++ V0) ∧
      σ' (.mem "data" (slotIx p .quotientEval)) = wd (-a.main) ∧
      (∀ s < Q.cfg.nsel,
        σ' (.mem "sel" s) = wd (a.bucket s * rd.y ^ D.program.tails.getD s 0)) ∧
      ∀ k, ¬ quotW p k → σ' k = σ k := by
  obtain ⟨⟨A, rfl⟩, hr, hy⟩ := hV
  have F := quotFacts S.toQPlanned
  have ht : Q.parts.tails = tailLines D.program.tails 0 := by rw [S.parts.parts]; rfl
  have hq : dataIx (Q.cfg.dataAddr (qLen Q)) Q.parts.quotEval = slotIx p .quotientEval := by
    rw [F.base, S.parts.parts]; rfl
  -- without a bucket there is no tail
  have hc : toACodeL (qFinishPC Q.cfg (qLen Q) Q.parts.tails Q.parts.quotEval) =
      toACodeL (qTailsPC Q.cfg (qLen Q) (tailLines D.program.tails 0)) ++
        toACodeL (qExpectedPC Q.cfg (qLen Q) Q.parts.quotEval) := by
    rw [qFinishPC, ht]
    split
    · next h0 =>
      rw [List.length_eq_zero_iff.1 (F.tails.trans h0)]; rfl
    · rw [toACodeL_prePC, toACodeL_append]
  obtain ⟨σ₁, e₁, b₁, f₁⟩ := tails_sem (C := C) (env := env) (ω := ω) Q.cfg (qLen Q) hr rd.y
    a.bucket D.program.tails 0 σ (fun s _ h => ha.bucket s (by rw [← F.tails]; omega))
    fun t ht => by
      rcases Nat.eq_zero_or_pos t with h | h
      · exact .inl h
      · exact .inr (ha.pow t h ((F.tailPow t ht).resolve_left (by omega)))
  have hm : σ₁ (.mem "numer" 0) = wd a.main := (f₁ _ (by simp)).trans ha.main
  have h0 : (0 : U256) = wd 0 := zero_w r_frMod
  have hn : Op3.addmod.eval 0 (Op2.sub.eval rW (wd a.main)) rW = wd (-a.main) := by
    rw [h0, wd_sub, zero_sub]
  refine ⟨("linearization_expected_eval", wd (-a.main)) :: (A ++ V0),
    σ₁.set (.mem "data" (slotIx p .quotientEval)) (wd (-a.main)), ?_, ⟨_ :: A, rfl⟩,
    by simp [Store.set], fun s hs => ?_, fun k hk => ?_⟩
  · rw [hc, semL_append_next _ e₁]
    simp only [qExpectedPC, toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval, hq,
      hr, hm, Option.getD_some, look_cons, ite_true, ← hn]
    rfl
  · have := b₁ s (Nat.zero_le _) (by rw [F.tails]; omega)
    simpa [Store.set] using this
  · have h1 : k ≠ .mem "data" (slotIx p .quotientEval) := fun h => hk (.inr (.inr h))
    have h2 : ∀ s, k ≠ .mem "sel" s := fun s h => hk (.inl (.inl ⟨s, .inr (.inl h)⟩))
    rw [← f₁ k fun s _ _ => h2 s]; simp [Store.set, h1]

end

end Midfall.Proofs.Algebra.Stages
