import Midfall.Proofs.Algebra.Stages.Lagrange.BatchInvert

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.Denominators: the denominators and their inverses

## Purpose
The second piece of the Lagrange block: it writes `x - root e` for every entry of the table and
`x^n - 1` after them, and inverts all of them at once. This is the only piece that can fail, and it
fails exactly when `x` is in the domain. Layer: algebra (SPEC §10), part 1, group W3 of
docs/STAGES.md.

## Main definitions
* `denT`: the inputs of the inversion.
* `lagV2'`: the variables between the first lines and the inversion.

## Main statements
* `rowRootT_pow`: every root of the table is an `n`-th root of 1.
* `denT_ne_zero`: **the inputs of the inversion are all nonzero exactly when `x^n ≠ 1`.**
* `denominators_sem`: **the piece leaves the inverses, or `success = 0` when `x^n = 1`.**

## Proof strategy
Four steps: the first lines (`denHead_sem`; without public inputs the table has one entry more), the
loop over the table (`overTable_sem`), the word `x^n - 1`, and the call (`batchInvert_sem`). If a
difference `x - root e` is 0 then `x` is an `n`-th root of 1, and the word `x^n - 1` is 0 as well;
that word is an input too, so the two cases of the inversion are the two cases of `x^n = 1`.

## Assumptions
`HonestPrecompiles`, for one call of `0x05`.

## Not covered
That the roots are different from each other: it is not needed.

## References
`Midfall/Ir/Blocks/Lagrange.lean` (`denominatorsPC`), `Lagrange/BatchInvert.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Proofs.Algebra

/-- **A root of the table to the power `n` is 1.** So `x` equal to a root gives `x^n = 1`. -/
theorem rowRootT_pow (om omi : Fr r) (n l e : ℕ) (hω : om ^ n = 1) (hi : om * omi = 1) :
    rowRootT om omi l e ^ n = 1 := by
  have hi' : omi ^ n = 1 := by
    have := congrArg (· ^ n) hi
    simpa [mul_pow, hω] using this
  rw [rowRootT, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm l, Nat.mul_comm e, pow_mul, pow_mul, hω,
    hi', one_pow, one_pow, one_mul]

/-- The inputs of the inversion: the denominators `x - root e` for `e < N`, then `x^n - 1`. -/
def denT (P : LagrangePlan) (x om omi : Fr r) (e : ℕ) : Fr r :=
  if e < P.den then x - rowRootT om omi P.numNegLagranges e else x ^ 2 ^ P.k - 1

/-- **An input of the inversion is 0 exactly when `x^n = 1`.** -/
theorem denT_ne_zero (P : LagrangePlan) (x om omi : Fr r) (hω : om ^ 2 ^ P.k = 1)
    (hi : om * omi = 1) : (∀ e < P.den + 1, denT P x om omi e ≠ 0) ↔ x ^ 2 ^ P.k ≠ 1 := by
  constructor
  · intro h hx
    refine h P.den (by omega) ?_
    rw [denT, ite_eq_right (by omega), hx, sub_self]
  · intro h e _
    rw [denT]
    split
    · intro h0
      rw [sub_eq_zero.mp h0] at h
      exact h (rowRootT_pow om omi _ _ e hω hi)
    · exact fun h0 => h (sub_eq_zero.mp h0)

/-- The variables between the table and the inversion: `lagV2` without `x^n - 1`, with the cursor
    `mptr` at the address `mp`. -/
def lagV2' (P : LagrangePlan) (x om : Fr r) (mp : U256) (V : Vars) : Vars :=
  ("mptr_end", lagEnd P) :: ("mptr", mp) :: ("omega", wd om) :: lagV1 P x V

/-- The first lines: `ω`, the cursor, and the end of the table. -/
theorem denHead_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} (P : LagrangePlan) (x om : Fr r)
    (V : Vars) (σ : Store) (h4 : σ (.mem "vk" 4) = wd om) :
    semL C env ω (toACodeL ([.pre [.blank] (.letE "omega" (.load
        (pn "OMEGA_MPTR" (P.vkMptr + 32 * 4)) "vk" 4)), .letE "mptr" P.xNE,
      .letE "mptr_end" (padd (pv "mptr") (ph (32 * (P.numInstances + P.numNegLagranges))))] ++
      (if P.numInstances = 0 then
        [.assign "mptr_end" (padd (pv "mptr_end") (ph 0x20))] else []))) (lagV1 P x V) σ =
      .next (lagV2' P x om (BitVec.ofNat 256 P.xN) V) σ := by
  by_cases h : P.numInstances = 0
  · rw [ite_eq_left h]
    simp only [List.cons_append, List.nil_append, LagrangePlan.xNE]
    line [h4, eval_add]
    rw [lagV2', lagEnd, LagrangePlan.den, ite_eq_left h,
      show P.xN + 32 * (P.numInstances + P.numNegLagranges) + 0x20 =
        P.xN + 32 * (P.numInstances + P.numNegLagranges + 1) by omega]
  · rw [ite_eq_right h]
    simp only [List.cons_append, List.nil_append, LagrangePlan.xNE]
    line [h4, eval_add]
    rw [lagV2', lagEnd, LagrangePlan.den, ite_eq_right h, Nat.add_zero]

/-- **The denominators, then their inverses.**

    In words: from the variables after `xPow_sem`, with `ω` and `(ω⁻¹)^l` in the key, the piece ends
    normally. If `x^n ≠ 1`, `success` is still 1, entry `e` of the table is the inverse of `x` minus
    the root of entry `e`, and the word after the table is `(x^n - 1)⁻¹`. If `x^n = 1`, `success` is
    0. Only the slots `lagrangeW` change (with `p.lagrange` for `P`).

    Hypotheses: `hω`, `hi` say that `ω` is an `n`-th root of 1 with the inverse `ω⁻¹`; `hl` gives
    two inputs or more; `ha` that the addresses do not overflow; `hF` that the helper is in the
    table of functions. `x = 0` is in the first case. It does not say what the table holds if
    `x^n = 1`. Used by `lagrange_section`. -/
theorem denominators_sem {C : Ctx} {env : ExecEnv} {Pc : Precompiles}
    {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) (P : LagrangePlan) (s : ℕ)
    (hF : C.F.lookup "batch_invert" = some (PFn.sig (batchInvertPF (P.batchAt s))).2)
    (hl : 2 ≤ P.numNegLagranges) (ha : P.xN + 32 * (P.den + 1) < 2 ^ 256) (x om omi : Fr r)
    (hω : om ^ 2 ^ P.k = 1) (hi : om * omi = 1) (V : Vars) (σ : Store) (hV : Flags V)
    (h4 : σ (.mem "vk" 4) = wd om) (h6 : σ (.mem "vk" 6) = wd (omi ^ P.numNegLagranges)) :
    ∃ σ', semL C env (.ordinary Pc) (toACodeL (denominatorsPC P s)) (lagV1 P x V) σ =
        .next (if x ^ 2 ^ P.k = 1 then vset (lagV2 P x om V) "success" 0 else lagV2 P x om V) σ' ∧
      (x ^ 2 ^ P.k ≠ 1 →
        TabIs P (fun e => (x - rowRootT om omi P.numNegLagranges e)⁻¹) σ' ∧
        σ' (.mem "data" (P.tab P.den)) = wd (x ^ 2 ^ P.k - 1)⁻¹) ∧
      ∀ k, ¬ cells "data" (P.tab 0) (P.den + 1) k → ¬ cells "inv" 0 (P.den + 5) k → σ' k = σ k := by
  have hr := hV.2
  have hs := hV.1
  have hden : 2 ≤ P.den := by rw [LagrangePlan.den]; omega
  have htab : ∀ e, P.tab e = P.tab 0 + e := fun e => rfl
  -- the table of the denominators
  have h1 := denHead_sem (C := C) (env := env) (ω := .ordinary Pc) P x om V σ h4
  have h2 := overTable_sem (C := C) (env := env) (ω := .ordinary Pc) P
    (fun _ => .op3 .addmod (pv "x") (.op2 .sub (pv "r") (pv "pow_of_omega")) (pv "r"))
    (fun e => wd (x - rowRootT om omi P.numNegLagranges e)) om omi
    (lagV2' P x om (BitVec.ofNat 256 P.xN) V) σ (by simp [look_cons, lagV2', lagV1, hr])
    (by simp [look_cons, lagV2', lagV1]) (by simp [look_cons, lagV2', lagV1]) h6
    (fun e he w => by
      simp [PExpr.toAExpr, AExpr.eval, look_cons, vset, lagV2', lagV1, hr, wd_sub])
  set τ := (writes σ "data" (fun t => P.tab 0 + t)
    (fun e => wd (x - rowRootT om omi P.numNegLagranges e)) P.den).set (.mem "data" (P.tab P.den))
      (wd (x ^ 2 ^ P.k - 1)) with hτ
  have hu : ∀ e < P.den + 1, τ (.mem "data" (P.tab 0 + e)) = wd (denT P x om omi e) := by
    intro e he
    rw [hτ, denT, Store.set]
    by_cases h : e < P.den
    · rw [ite_eq_left h, ite_eq_right fun h' => by
        have := (Slot.mem.inj h').2; rw [htab P.den] at this; omega]
      exact writes_up _ _ _ h
    · rw [ite_eq_right h, ite_eq_left (by rw [htab P.den, show e = P.den by omega])]
  have h3 : semL C env (.ordinary Pc) [.letE "x_n_minus_1" (.op3 .addmod (av "x_n")
        (.op2 .sub (av "r") (al 1)) (av "r")),
      .store (av "mptr_end") "data" (P.tab P.den) (av "x_n_minus_1")]
      (vset (lagV2' P x om (BitVec.ofNat 256 P.xN) V) "mptr" (lagEnd P))
      (writes σ "data" (fun t => P.tab 0 + t)
        (fun e => wd (x - rowRootT om omi P.numNegLagranges e)) P.den) =
      .next (lagV2 P x om V) τ := by
    simp only [lagV2', lagV1]
    line [hr, show BitVec.ofNat 256 1 = wd 1 from wd_one.symm, wd_sub]
    rfl
  obtain ⟨σ', h5, h6', h7⟩ := batchInvert_sem (C := C) (env := env) hP (P.batchAt s) (by
      show 2 ≤ P.den + 1; omega) (by show "data" ≠ "inv"; decide) hF (denT P x om omi)
    (lagV2 P x om V) τ P.xNE.toAExpr (PExpr.toAExpr (padd (pv "mptr_end") (ph 0x20)))
    (PExpr.toAExpr (pn "BATCH_INV_SCRATCH_MPTR" P.batchInvMptr)) P.xN rfl (by
      simp only [PExpr.toAExpr, AExpr.eval, lagV2, look_cons, String.reduceEq, ite_true, ite_false,
        Option.getD_some, lagEnd, eval_add]
      rfl) ha (by simp [look_cons, lagV2, lagV1, hs]) (by simp [look_cons, lagV2, lagV1, hr]) hu
  have hcode : toACodeL (denominatorsPC P s) = toACodeL ([.pre [.blank] (.letE "omega" (.load (pn
        "OMEGA_MPTR" (P.vkMptr + 32 * 4)) "vk" 4)), .letE "mptr" P.xNE,
      .letE "mptr_end" (padd (pv "mptr") (ph (32 * (P.numInstances + P.numNegLagranges))))] ++
      (if P.numInstances = 0 then
        [.assign "mptr_end" (padd (pv "mptr_end") (ph 0x20))] else [])) ++
      ((overTablePC P fun e => .store (pv "mptr") "data" (P.tab e) (.op3 .addmod (pv "x")
        (.op2 .sub (pv "r") (pv "pow_of_omega")) (pv "r"))).toACode ::
      ([.letE "x_n_minus_1" (.op3 .addmod (av "x_n") (.op2 .sub (av "r") (al 1)) (av "r")),
        .store (av "mptr_end") "data" (P.tab P.den) (av "x_n_minus_1")] ++
      [.call false ["success"] "batch_invert" [av "success", P.xNE.toAExpr,
        PExpr.toAExpr (padd (pv "mptr_end") (ph 0x20)),
        PExpr.toAExpr (pn "BATCH_INV_SCRATCH_MPTR" P.batchInvMptr), av "r"]
        (batchInvertI (P.batchAt s))])) := by
    rw [denominatorsPC, toACodeL_append, toACodeL_append, toACodeL_append, List.append_assoc]
    split <;> rfl
  have hall := denT_ne_zero P x om omi hω hi
  refine ⟨σ', ?_, fun hx => ?_, fun k hk hk' => ?_⟩
  · rw [hcode, semL_append_next _ h1, semL_cons_next _ h2, semL_append_next _ h3, semL_single, h5,
      show (P.batchAt s).n = P.den + 1 from rfl]
    by_cases hx : x ^ 2 ^ P.k = 1
    · rw [ite_eq_left hx, ite_eq_right fun h => hall.mp h hx]
    · rw [ite_eq_right hx, ite_eq_left (hall.mpr hx), vset_self _ _ _ (by
        simp [look_cons, lagV2, lagV1, hs])]
  · have h := h6' (hall.mpr hx)
    refine ⟨fun e he => ?_, ?_⟩
    · have h' := h e (by show e < P.den + 1; omega)
      rwa [denT, ite_eq_left he] at h'
    · have h' := h P.den (by show P.den < P.den + 1; omega)
      rwa [denT, ite_eq_right (by omega)] at h'
  · have hne : k ≠ .mem "data" (P.tab P.den) := fun h => hk ⟨P.den, by omega, h⟩
    rw [h7 k hk hk', hτ, Store.set, ite_eq_right hne]
    exact writes_other _ _ _ fun ⟨t, ht, h⟩ => hk ⟨t, by omega, h⟩

end Midfall.Proofs.Algebra.Stages
