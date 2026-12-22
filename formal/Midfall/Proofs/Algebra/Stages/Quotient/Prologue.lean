import Midfall.Proofs.Algebra.Stages.QuotientPlan
import Midfall.Proofs.Algebra.Stages.Linearization

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Prologue: the first lines of the quotient block

## Purpose
Before the first gate the quotient block prepares its memory: the main accumulator and the buckets
are set to 0, and a table gets the powers of the challenge `y`. This file proves it.
Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `forN_rule`, `forN_keep`: **a counted loop, by an invariant.** `block_rule`: a block in braces.
* `buckets_sem`: the loop that sets the buckets to 0. `powers_sem`: the table of the powers.
* `prologue_sem`: **the prologue.**

## Proof strategy
The meaning of a counted loop runs its annotated number of iterations, so an invariant over the
iterations is enough (`forIter_inv`): before iteration `j` the first `j` buckets are 0; before the
iteration for the power `j + 1` the variable holds `y^j` and the powers `1 … j` are in the table.
The loop's counter has some value; no statement needs it.

## Assumptions
None.

## Not covered
The comparisons that end the loops. The meaning runs the annotated number of iterations; that the
printed condition ends the loop after this number is a check of the code (`loopChk`,
`Midfall/Ir/Check.lean`), and `Midfall/Proofs/Lowering/Loop.lean` uses it. The registers of the
interpreter: `loop_adds`.

## References
`Midfall/Ir/Blocks/Quotient/Prologue.lean` (`qBucketsPC`, `qPowersPC`), `Block.lean` (`qRegsPC`);
template `QuotientNumeratorBlock.yul:80-137`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Loops
variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- **A counted loop, by an invariant.**

    In words: let the first lines `init` of the loop end normally with `I 0`, let every iteration
    `j < n` (the body, then the step) take a state with `I j` to a state with `I (j + 1)`, and let
    `P` follow from `I n` once the loop's own variables are dropped. Then the loop ends normally
    with `P`. `I` and `P` may speak of the variables and of the store.

    Used where a loop changes variables from outside, as the running power of `y`. -/
theorem forN_rule {n : ℕ} {init : List ACode} {c : AExpr} {post body : ℕ → List ACode}
    {V Vi : Vars} {σ σi : Store} {P : Vars → Store → Prop} (I : ℕ → Vars → Store → Prop)
    (hi : semL C env ω init V σ = .next Vi σi) (h0 : I 0 Vi σi)
    (hs : ∀ j < n, ∀ W τ, I j W τ → ∃ W' τ',
      iterStep (fun i W τ => blockRes W (semL C env ω (body i) W τ))
        (fun i W τ => blockRes W (semL C env ω (post i) W τ)) j W τ = .next W' τ' ∧ I (j + 1) W' τ')
    (he : ∀ W τ, I n W τ → P (restoreV V W) τ) :
    ∃ V' σ', (ACode.forN n init c post body).sem C env ω V σ = .next V' σ' ∧ P V' σ' := by
  obtain ⟨V', σ', e, h⟩ := forIter_inv _ I n 0 (fun j _ hj => hs j (by omega)) Vi σi h0
  rw [Nat.zero_add] at h
  exact ⟨_, σ', by rw [ACode.sem, hi]; dsimp only; rw [e, blockRes_next], he _ _ h⟩

/-- **A counted loop that keeps the variables**: `forN_rule` when, after the last iteration, the
    variables from outside have their old values. -/
theorem forN_keep {n : ℕ} {init : List ACode} {c : AExpr} {post body : ℕ → List ACode}
    {V Vi : Vars} {σ σi : Store} {P : Store → Prop} (I : ℕ → Vars → Store → Prop)
    (hi : semL C env ω init V σ = .next Vi σi) (h0 : I 0 Vi σi)
    (hs : ∀ j < n, ∀ W τ, I j W τ → ∃ W' τ',
      iterStep (fun i W τ => blockRes W (semL C env ω (body i) W τ))
        (fun i W τ => blockRes W (semL C env ω (post i) W τ)) j W τ = .next W' τ' ∧ I (j + 1) W' τ')
    (he : ∀ W τ, I n W τ → restoreV V W = V ∧ P τ) :
    ∃ σ', (ACode.forN n init c post body).sem C env ω V σ = .next V σ' ∧ P σ' := by
  obtain ⟨_, σ', e, rfl, h⟩ := forN_rule (c := c) (P := fun V' τ => V = V' ∧ P τ) I hi h0 hs
    fun W τ h => ⟨(he W τ h).1.symm, (he W τ h).2⟩
  exact ⟨σ', e, h⟩

/-- **A block that ends with new variables in front of the old ones** keeps the old ones. -/
theorem block_rule {cs : List ACode} {V : Vars} {σ : Store} {P : Store → Prop}
    (h : ∃ V' σ', semL C env ω cs V σ = .next V' σ' ∧ (∃ A, V' = A ++ V) ∧ P σ') :
    ∃ σ', (ACode.block cs).sem C env ω V σ = .next V σ' ∧ P σ' := by
  obtain ⟨V', σ', e, ⟨A, rfl⟩, h⟩ := h
  exact ⟨σ', by rw [ACode.sem, e, blockRes_next]; simp [restoreV], h⟩

/-- **The buckets are set to 0**, and nothing else changes. Without a bucket there is no line. -/
theorem buckets_sem (cfg : QCfg) (len : ℕ) (V : Vars) (σ : Store) :
    ∃ σ', semL C env ω (toACodeL (qBucketsPC cfg len)) V σ = .next V σ' ∧
      (∀ s < cfg.nsel, σ' (.mem "sel" s) = 0) ∧ ∀ k, (∀ i, k ≠ .mem "sel" i) → σ' k = σ k := by
  by_cases h0 : cfg.nsel = 0
  · exact ⟨σ, by simp [qBucketsPC, h0, toACodeL, semL], fun s hs => by omega, fun _ _ => rfl⟩
  simp only [qBucketsPC, h0, ite_false, toACodeL, PCode.toACode, semL_single]
  refine forN_keep
    (fun j V' σ' => (∃ w, V' = ("q_sel_zero_off", w) :: V) ∧ (∀ s < j, σ' (.mem "sel" s) = 0) ∧
      ∀ k, (∀ i, k ≠ .mem "sel" i) → σ' k = σ k)
    (by simp only [semL, ACode.sem]; rfl) ⟨⟨_, rfl⟩, by simp, fun _ _ => rfl⟩
    (fun j _ V' σ' ⟨⟨w, hV⟩, h1, h2⟩ => ?_) fun W τ ⟨⟨w, hW⟩, h⟩ => ⟨by simp [hW, restoreV], h⟩
  subst hV
  refine ⟨("q_sel_zero_off", Op2.add.eval w 32) :: V, σ'.set (.mem "sel" j) 0, ?_, ⟨_, rfl⟩,
    fun s hs => ?_, fun k hk => ?_⟩
  · simp [iterStep, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset, restoreV]
  · by_cases h : s = j
    · simp [Store.set, h]
    · simpa [Store.set, h] using h1 s (by omega)
  · simpa [Store.set, hk j] using h2 k hk

/-- **The table of the powers of `y`.**

    In words: the lines store `y^i` in word `i` of the table for `1 ≤ i < npow`, and change nothing
    else; the variables are the same after them. Without a bucket, or with at most one power, there
    is no line, and then no such `i` (`h0`: without a bucket the table is empty, `QuotFacts.nopow`).
    -/
theorem powers_sem (cfg : QCfg) (len : ℕ) {V : Vars} (y : Fr r) (hr : look V "r" = some rW)
    (hy : look V "y" = some (wd y)) (h0 : cfg.nsel = 0 → cfg.npow = 0) (σ : Store) :
    ∃ σ', semL C env ω (toACodeL (qPowersPC cfg len)) V σ = .next V σ' ∧
      (∀ i, 1 ≤ i → i < cfg.npow → σ' (.mem "spow" i) = wd (y ^ i)) ∧
      ∀ k, (∀ i, k ≠ .mem "spow" i) → σ' k = σ k := by
  by_cases hc : cfg.nsel = 0 ∨ cfg.npow ≤ 1
  · exact ⟨σ, by simp only [qPowersPC, hc, ite_true, toACodeL, semL],
      fun i h1 h2 => by rcases hc with hc | hc <;> [have := h0 hc; skip] <;> omega,
      fun _ _ => rfl⟩
  simp only [qPowersPC, hc, ite_false, toACodeL, PCode.toACode, semL_single]
  refine block_rule ?_
  rw [semL_cons_next _ (V' := ("q_y_power", wd (y ^ 0)) :: V) (σ' := σ)
    (by rw [pow_zero, wd_one]; rfl), semL_single]
  refine forN_rule (fun j V' σ' =>
      (∃ w, V' = ("q_y_power_i", w) :: ("q_y_power", wd (y ^ j)) :: V) ∧
      (∀ i, 1 ≤ i → i ≤ j → σ' (.mem "spow" i) = wd (y ^ i)) ∧
      ∀ k, (∀ i, k ≠ .mem "spow" i) → σ' k = σ k)
    (by simp only [semL, ACode.sem]; rfl) ⟨⟨_, rfl⟩, fun i hi hi' => by omega, fun _ _ => rfl⟩
    (fun j _ V' σ' ⟨⟨w, hV⟩, h1, h2⟩ => ?_)
    fun W τ ⟨⟨w, hW⟩, h1, h2⟩ => ⟨⟨[("q_y_power", _)], by simp [hW, restoreV]; rfl⟩,
      fun i hi hi' => h1 i hi (by omega), h2⟩
  subst hV
  refine ⟨("q_y_power_i", Op2.add.eval w 1) :: ("q_y_power", wd (y ^ (j + 1))) :: V,
    σ'.set (.mem "spow" (j + 1)) (wd (y ^ (j + 1))), ?_, ⟨_, rfl⟩, fun i hi hi' => ?_,
    fun k hk => ?_⟩
  · simp [iterStep, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset, restoreV, hr,
      hy, wd_mul, ← pow_succ]
  · by_cases h : i = j + 1
    · simp [Store.set, h]
    · simpa [Store.set, h] using h1 i hi (by omega)
  · simpa [Store.set, hk (j + 1)] using h2 k hk

end Loops

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- **The prologue sets the accumulators to 0 and makes the table of powers.**

    In words: from variables in which `r` is the modulus and a store with the block's inputs, the
    lines before the inline gates end normally. They have declared `y` and the two addresses
    (`regVars`); the main accumulator and every bucket are 0, and the powers `y^i` for
    `1 ≤ i < npow` are in the table (`AccRep` for `Accs.zero`); no other slot has changed.

    It holds for every `y`, also for `y = 0`. Used by the theorem on the quotient block,
    `quotient_sem`. -/
theorem prologue_sem (S : QSetting C p vk Q D) {V0 : Vars}
    (hr : look V0 "r" = some rW) {σ : Store} (h : QuotIn p (rd, lg) σ) :
    ∃ σ', semL C env ω (toACodeL (qRegsPC Q.cfg (qLen Q) ++ qBucketsPC Q.cfg (qLen Q) ++
        qPowersPC Q.cfg (qLen Q))) V0 σ = .next (regVars Q.cfg (wd rd.y) V0) σ' ∧
      AccRep Q.cfg rd.y .zero σ' ∧ ∀ k, ¬ bodyW k → σ' k = σ k := by
  have F := quotFacts S.toQPlanned
  have hy : σ (.mem "data" Q.cfg.yIdx) = wd rd.y := by rw [F.yIdx]; exact h.y
  -- the registers
  have e1 : semL C env ω (toACodeL (qRegsPC Q.cfg (qLen Q))) V0 σ =
      .next (regVars Q.cfg (wd rd.y) V0) (σ.set (.mem "numer" 0) 0) := by
    simp only [qRegsPC_toACode, semL, ACode.sem, AExpr.eval, hy, al]; rfl
  obtain ⟨σ₂, e2, b2, f2⟩ := buckets_sem (C := C) (env := env) (ω := ω) Q.cfg (qLen Q)
    (regVars Q.cfg (wd rd.y) V0) (σ.set (.mem "numer" 0) 0)
  obtain ⟨σ₃, e3, b3, f3⟩ := powers_sem (C := C) (env := env) (ω := ω) Q.cfg (qLen Q) rd.y
    (V := regVars Q.cfg (wd rd.y) V0) (by simpa [regVars, look_cons] using hr)
    (by simp [regVars, look_cons]) F.nopow σ₂
  have h0 : (0 : U256) = frWord (0 : Fr r) := zero_w r_frMod
  refine ⟨σ₃, ?_, ⟨⟨?_, fun s hs => ?_⟩, b3⟩, fun k hk => ?_⟩
  · rw [toACodeL_append, toACodeL_append, semL_append_next _ (by rw [semL_append_next _ e1, e2]),
      e3]
  · rw [f3 _ (by simp), f2 _ (by simp)]; simp only [Store.set, ite_true]; exact h0
  · rw [f3 _ (by simp), b2 s hs, h0]; rfl
  · have h1 : ∀ i, k ≠ .mem "spow" i := fun i e => hk (.inr ⟨i, e⟩)
    have h2 : ∀ i, k ≠ .mem "sel" i := fun i e => hk (.inl ⟨i, .inr (.inl e)⟩)
    have h3 : k ≠ .mem "numer" 0 := fun e => hk (.inl ⟨0, .inl e⟩)
    rw [f3 k h1, f2 k h2]; simp [Store.set, h3]

end

end Midfall.Proofs.Algebra.Stages
