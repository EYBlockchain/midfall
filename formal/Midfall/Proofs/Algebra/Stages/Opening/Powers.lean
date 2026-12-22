import Midfall.Proofs.Algebra.Stages.Opening.Rules
import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Proofs.Algebra.Stages.TranscriptStep

/-!
# Midfall.Proofs.Algebra.Stages.Opening.Powers: the powers of `x1`

## Purpose
Sub-block 2 of the opening section: the powers of the challenge `x1`, which batch the polynomials of
a point set. Layer: algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `PowInv`: the state of the loop. `powBody`: its body.

## Main statements
* `and_mask_wd`: **`and(w, 2^128 - 1)` is Rust's `truncate`** on the word of a field element.
* `powT_zero`: the power 0 is 1, cut or not. `powT_eval`: the expression that is stored.
* `pow_iter`, `pow_loop`: one iteration, the loop.
* `x1Powers_refines`: **the block writes the powers of `x1`.**

## Proof strategy
`forIter_inv` with the invariant "the product is `x1^j` and the powers `0, …, j` are written". The
product is never cut; only the stored word is.

## Assumptions
None.

## Not covered
That there are enough powers for every set: `coms_le_x1Count` (EvalRow.lean).

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:947-994`; deployed contract lines 2796–2836;
`proofs/src/utils/arithmetic.rs:255-257` (`truncated_powers`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan)

/-! ### The cut -/

/-- **`and(w, 2^128 - 1)` is Rust's `truncate`**: on the word of `a` it gives the word of `a` cut to
    its low 128 bits. The cut value is below `r`, so its word is canonical. -/
theorem and_mask_wd (a : Fr r) :
    Op2.eval .and (wd a) (BitVec.ofNat 256 mask128) = wd (truncate frFc.numBits a) := by
  have hn : frFc.numBits = 255 := rfl
  rw [hn, truncate_eq_cutX3, cutX3, ite_eq_left rfl]
  refine eq_wd ?_
  have hlt : a.val % 2 ^ 128 < r := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  change (wd a &&& BitVec.ofNat 256 mask128).toNat = _
  rw [BitVec.toNat_and, wd_toNat, show (BitVec.ofNat 256 mask128).toNat = 2 ^ 128 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Power 0 is 1, cut or not. -/
theorem powT_zero (trunc : Bool) (x : Fr r) : powT trunc x 0 = 1 := by
  cases trunc
  · simp [powT]
  · rw [powT, ite_eq_left rfl, pow_zero]
    refine wd_inj ?_
    rw [← and_mask_wd, wd, ZMod.val_one]
    decide

/-- The expression that is stored for a power: the product, cut or not. -/
theorem powT_eval (trunc : Bool) (x : Fr r) (i : ℕ) (env : ExecEnv) (V : Vars) (σ : Store)
    {y : String} (h : Holds V y (x ^ i)) :
    (if trunc then PExpr.op2 .and (pv y) (pm mask128) else pv y).toAExpr.eval env V σ =
      wd (powT trunc x i) := by
  cases trunc
  · have h' : (pv y).toAExpr.eval env V σ = wd (x ^ i) := Ev.var h
    simpa [powT] using h'
  · have h' : (look V y).getD 0 = wd (x ^ i) := by rw [h]; rfl
    simp only [ite_true, PExpr.toAExpr, AExpr.eval, h', powT, and_mask_wd]

/-! ### The block -/

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {Pc : Precompiles}

/-- **The loop's state before iteration `j`**: the product is `x1^j`, the powers `0, …, j` are
    written, and nothing outside the window has changed since `σ`. The counter `i` and the cursor
    `p` have some values: no annotated address depends on them. -/
def PowInv (p : Plan) (x1 : Fr r) (V : Vars) (σ : Store) (j : ℕ) (V' : Vars) (τ : Store) : Prop :=
  (∃ w w', V' = ("i", w) :: ("p", w') :: ("acc", wd (x1 ^ j)) :: ("x1", wd x1) :: V) ∧
  (∀ i ≤ j, τ (.mem "data" (p.opening.ix .x1Powers + i)) = wd (powT (cutT p) x1 i)) ∧
  ∀ k, (∀ i ≤ j, k ≠ .mem "data" (p.opening.ix .x1Powers + i)) → τ k = σ k

/-- The body of the loop, with the three variables that it changes. -/
def powBody (p : Plan) (i : ℕ) : List PCode :=
  [.assign "p" (padd (pv "p") (pm 32)),
    .assign "acc" (pmulmod (pv "acc") (pv "x1") (pv "r")),
    .store (pv "p") "data" (p.opening.ix .x1Powers + (i + 1))
      (if p.opening.truncated then .op2 .and (pv "acc") (pm mask128) else pv "acc")]

/-- **One iteration** writes one more power. -/
theorem pow_iter (p : Plan) (x1 : Fr r) (V : Vars) (σ : Store) (hr : look V "r" = some rW)
    (j : ℕ) (V' : Vars) (τ : Store) (h : PowInv p x1 V σ j V' τ) :
    ∃ V'' τ', iterStep (fun i W τ => blockRes W (semL C env ω (toACodeL (powBody p i)) W τ))
        (fun _ W τ => blockRes W (semL C env ω (toACodeL [.assign "i" (padd (pv "i") (pd 1))]) W τ))
        j V' τ = .next V'' τ' ∧ PowInv p x1 V σ (j + 1) V'' τ' := by
  obtain ⟨⟨w, w', rfl⟩, hw, hf⟩ := h
  have he : ∀ w₁ w₂, (if p.opening.truncated then PExpr.op2 .and (pv "acc") (pm mask128)
      else pv "acc").toAExpr.eval env (("i", w₁) :: ("p", w₂) :: ("acc", wd (x1 ^ (j + 1))) ::
        ("x1", wd x1) :: V) τ = wd (powT (cutT p) x1 (j + 1)) := fun w₁ w₂ =>
    powT_eval _ x1 (j + 1) env _ τ (by simp [Holds, look_cons])
  refine ⟨("i", Op2.eval .add w (BitVec.ofNat 256 1)) ::
      ("p", Op2.eval .add w' (BitVec.ofNat 256 32)) :: ("acc", wd (x1 ^ (j + 1))) ::
      ("x1", wd x1) :: V,
    τ.set (.mem "data" (p.opening.ix .x1Powers + (j + 1))) (wd (powT (cutT p) x1 (j + 1))), ?_,
    ⟨_, _, rfl⟩, fun i hi => ?_, fun k hk => ?_⟩
  · simp only [iterStep, powBody, toACodeL, PCode.toACode, semL, ACode.sem]
    simp only [PExpr.toAExpr, AExpr.eval, look_cons, vset, hr, wd_mul, ← pow_succ, String.reduceEq,
      ite_true, ite_false, Option.getD_some, he, blockRes_next]
    simp only [restoreV, List.length_cons, Nat.sub_self, List.drop_zero, look_cons, vset,
      ite_true, Option.getD_some]
  · by_cases hij : i = j + 1
    · subst hij; simp [Store.set]
    · simp only [Store.set, Slot.mem.injEq, true_and, Nat.add_left_cancel_iff, hij, ite_false]
      exact hw i (by omega)
  · have h1 : k ≠ .mem "data" (p.opening.ix .x1Powers + (j + 1)) := hk _ (Nat.le_refl _)
    simp only [Store.set, h1, ite_false]
    exact hf k fun i hi => hk i (by omega)

/-- **The loop**: `n` more powers after the power 0. -/
theorem pow_loop (p : Plan) (x1 : Fr r) (V : Vars) (σ : Store) (hr : look V "r" = some rW) (n : ℕ) :
    ∃ τ, (∃ w, semL C env ω (toACodeL
        [.letE "acc" (pd 1), .letE "p" (p.opening.adr .x1Powers),
         .forN n [.letE "i" (pd 0)] (.op2 .lt (pv "i") (pm n))
           (fun _ => [.assign "i" (padd (pv "i") (pd 1))]) (powBody p) .line])
        (("x1", wd x1) :: V) (σ.set (.mem "data" (p.opening.ix .x1Powers)) (wd 1)) =
      .next (("p", w) :: ("acc", wd (x1 ^ n)) :: ("x1", wd x1) :: V) τ) ∧
      (∀ i ≤ n, τ (.mem "data" (p.opening.ix .x1Powers + i)) = wd (powT (cutT p) x1 i)) ∧
      ∀ k, (∀ i ≤ n, k ≠ .mem "data" (p.opening.ix .x1Powers + i)) → τ k = σ k := by
  have h0 : PowInv p x1 V σ 0 (("i", BitVec.ofNat 256 0) ::
      ("p", BitVec.ofNat 256 (p.opening.at' .x1Powers)) :: ("acc", wd (x1 ^ 0)) ::
      ("x1", wd x1) :: V) (σ.set (.mem "data" (p.opening.ix .x1Powers)) (wd 1)) := by
    refine ⟨⟨_, _, rfl⟩, fun i hi => ?_, fun k hk => ?_⟩
    · obtain rfl : i = 0 := by omega
      simp [Store.set, powT_zero]
    · have h1 : k ≠ .mem "data" (p.opening.ix .x1Powers) := hk 0 (Nat.le_refl _)
      simp [Store.set, h1]
  obtain ⟨V₂, τ, e, ⟨⟨w, w', rfl⟩, hw, hf⟩⟩ := forIter_inv _ (PowInv p x1 V σ) n 0
    (fun j _ _ V' τ h => pow_iter (C := C) (env := env) (ω := ω) p x1 V σ hr j V' τ h) _ _ h0
  rw [Nat.zero_add] at e hw hf
  refine ⟨τ, ⟨w', ?_⟩, hw, hf⟩
  have h1 : (BitVec.ofNat 256 1 : U256) = wd (x1 ^ 0) := by rw [pow_zero, wd, ZMod.val_one]
  simp only [toACodeL, PCode.toACode, PExpr.toAExpr, OpeningSchedule.adr, semL, ACode.sem,
    AExpr.eval, h1] at e ⊢
  rw [e, blockRes_next]
  simp [restoreV]

/-- **The powers of `x1`.**

    Reading: from `x1` at `X1_MPTR`, the block writes `x1^0, x1^1, …`, as many as the largest point
    set has commitments, each cut to its low 128 bits when challenges are truncated. The product
    itself is never cut. It never rejects.

    Strategy: the power 0 is stored before the loop; with at most one power there is no loop. -/
theorem x1Powers_refines (C : Ctx) (env : ExecEnv) (p : Plan) :
    RefinesIn (x1PowersW p) (fun (x1 : Fr r) σ => σ (.mem "data" (p.opening.ix .x1)) = wd x1)
      (RepX1 p) some (semL C env (Oracle.ordinary Pc) (x1PowersC p)) := by
  refine refinesIn_own (f := id) fun x1 V σ hV hx => ?_
  have hr : look V "r" = some rW := hV.2
  -- the challenge and the power 0
  have e₁ : semL C env (Oracle.ordinary Pc) (toACodeL
      [.pre [c' s!"pre-compute {p.opening.x1Count} x1 power(s)"] (.letE "x1" (p.opening.ld .x1)),
        .store (p.opening.adr .x1Powers) "data" (p.opening.ix .x1Powers) (pd 1)]) V σ =
      .next (("x1", wd x1) :: V) (σ.set (.mem "data" (p.opening.ix .x1Powers)) (wd 1)) := by
    simp [toACodeL, PCode.toACode, PExpr.toAExpr, OpeningSchedule.ld, semL, ACode.sem, AExpr.eval,
      hx, wd, ZMod.val_one]
  unfold OpeningSchedule.x1PowersPC
  dsimp only
  rw [toACodeL_append, semL_append_next _ e₁]
  split
  · -- at most one power
    rename_i hn
    refine ⟨[("x1", wd x1)], _, rfl, fun i hi => ?_, fun k hk => ?_⟩
    · obtain rfl : i = 0 := by omega
      simp [Store.set, powT_zero]
    · have : k ≠ .mem "data" (p.opening.ix .x1Powers) := fun h => hk ⟨0, by omega, h⟩
      simp [Store.set, this]
  · -- the loop, from the power 0
    rename_i hn
    obtain ⟨τ, ⟨w, h₂⟩, hw, hf⟩ := pow_loop (C := C) (env := env) (ω := Oracle.ordinary Pc) p x1 V
      σ hr (p.opening.x1Count - 1)
    refine ⟨[("p", w), ("acc", wd (x1 ^ (p.opening.x1Count - 1))), ("x1", wd x1)], τ, h₂,
      fun i hi => hw i (by omega), fun k hk => hf k fun i hi h => hk ⟨i, by omega, h⟩⟩

end

end Midfall.Proofs.Algebra.Stages
