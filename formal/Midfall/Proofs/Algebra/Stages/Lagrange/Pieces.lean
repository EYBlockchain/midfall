import Midfall.Proofs.Algebra.Stages.Lagrange.Loops
import Midfall.Proofs.Algebra.Stages.Linearization

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.Pieces: five of the six pieces of the Lagrange block

## Purpose
The Lagrange block of the contract is six pieces of code in a row. This file proves what five of
them compute, one theorem each; the second piece, with the batch inversion, is in
`Lagrange/Denominators.lean`. Layer: algebra (SPEC §10), part 1, group W3 of docs/STAGES.md.

With `N` entries in the table at `X_N_MPTR`, `l` blinding rows plus one, `ω` the generator of the
domain and `n = 2^k` its size, entry `e` belongs to the row `e - l`, and its root is `ω^(e-l)`
(`rowRootT`).

## Main definitions
* the tactic `line [lemmas]`: runs straight-line code: it unfolds the meaning of the lines and looks
  the variables up.

## Main statements
* `xPow_sem`: `x^n` by `k` squarings.
* `overTable_sem`: **a loop over the table with a running root**: used by the denominators and by
  the values.
* `values_sem`: from the inverses to the Lagrange values.
* `lBlind_sem`: the sum of the values over the rows after the last usable one.
* `instanceEval_sem`: the evaluation of the public inputs.
* `results_sem`: the six results.

## Proof strategy
Each piece is a few lines and one loop. The variables after every round are written as an explicit
list, so the loop rule `forN_flat` (`Lagrange/Loops.lean`) leaves one round to compute, and `line`
computes it. Field arithmetic is on `Fr`: `wd_mul`, `wd_add` turn `mulmod` and `addmod` of two words
into the word of the product and of the sum. The addresses are numbers (`eval_add`).

## Assumptions
None: no piece of this file calls a precompile.

## Not covered
The addresses of the loads and stores are not evaluated by the meaning: that each expression points
at the annotated word is a check of the compiler (`Midfall/Ir/Check.lean`), not of this file. What
the values mean in the Reference: `lagrange_values` (`Stages/Entry/Lagrange.lean`).

## References
`Midfall/Ir/Blocks/Lagrange.lean` (the code), `Stages/EarlyCode.lean` (`lagV1 … lagV5`, `TabIs`),
`Stages/Linearization.lean` (the pattern of `xPow_sem`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Proofs.Algebra

variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- Two literals add up. -/
theorem eval_add (a b : ℕ) :
    Op2.eval .add (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a + b) :=
  BitVec.ofNat_add_ofNat a b

/-- **Run straight-line code**: unfold the meaning of the lines, look the variables up, and rewrite
    with the lemmas given. It closes the goal if both sides become equal. -/
macro "line" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval,
      look_cons, vset, String.reduceEq, ite_true, ite_false, Option.getD_some, $ts,*])

/-- **`x^n` by `k` squarings.** No memory is written.

    In words: with `r` in its variable and the challenge `x` at `X_MPTR`, the first piece ends
    normally and has added the variables `k`, `x` and `x_n = x^(2^k)`.

    It does not say that `2^k` is the size of the key's domain (`domain_of_plan`). Used by
    `lagrange_section`. -/
theorem xPow_sem (P : LagrangePlan) (x : Fr r) (V : Vars) (σ : Store)
    (hr : look V "r" = some rW)
    (hx : σ (.mem "data" (dataIx P.challengeMptr (P.at' 5))) = wd x) :
    semL C env ω (toACodeL (xPowPC P)) V σ = .next (lagV1 P x V) σ := by
  have hloop := forN_flat (C := C) (env := env) (ω := ω) (n := P.k)
    (init := toACodeL [.letE "idx" (pd 0)])
    (c := PExpr.toAExpr (.op2 .lt (pv "idx") (pv "k")))
    (post := fun _ => toACodeL [.assign "idx" (padd (pv "idx") (pd 1))])
    (body := fun _ => toACodeL [.assign "x_n" (pmulmod (pv "x_n") (pv "x_n") (pv "r"))])
    (V := ("x_n", wd x) :: ("x", wd x) :: ("k", BitVec.ofNat 256 P.k) :: V) (σ := σ)
    (fun j => ("idx", BitVec.ofNat 256 j) :: ("x_n", wd (x ^ 2 ^ j)) :: ("x", wd x) ::
      ("k", BitVec.ofNat 256 P.k) :: V)
    (fun j => ("idx", BitVec.ofNat 256 j) :: ("x_n", wd (x ^ 2 ^ (j + 1))) :: ("x", wd x) ::
      ("k", BitVec.ofNat 256 P.k) :: V)
    (fun _ => σ) (fun _ => rfl) (fun _ => rfl)
    (by simp [toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval])
    (fun j _ => by line [hr, wd_mul, pow_dbl]) (fun j _ => by line [eval_add])
  simp only [xPowPC, toACodeL, PCode.toACode, PExpr.toAExpr, semL] at hloop ⊢
  simp only [ACode.sem, AExpr.eval, hx, look_cons, String.reduceEq, ite_true, ite_false,
    Option.getD_some] at hloop ⊢
  rw [hloop]
  simp [restoreV, lagV1]

/-- The root of the next entry. -/
theorem rowRootT_succ (om omi : Fr r) (l e : ℕ) :
    rowRootT om omi l e * om = rowRootT om omi l (e + 1) := by
  rw [rowRootT, rowRootT, pow_succ, mul_assoc]

/-- **A loop over the table with a running root.**

    In words: `overTablePC P` runs `N` rounds; round `e` stores the value of the expression `ex e`
    in entry `e`, and the variable `pow_of_omega` is the root of entry `e` during the round. If the
    expression has the value `f e` when the entries before `e` are already written (`he`), then the
    loop ends normally, entry `e` holds `f e` for all `e < N`, nothing else has changed, and `mptr`
    is at the end of the table.

    Hypotheses: `mptr` starts at the table (`hm`), the key holds `(ω⁻¹)^l` (`h6`). In `he` the word
    `w` is the cursor, of which the value may not depend: the meaning takes the slot from the
    annotation. Used by `denominators_sem` and `values_sem`. -/
theorem overTable_sem (P : LagrangePlan) (ex : ℕ → PExpr) (f : ℕ → U256) (om omi : Fr r)
    (V : Vars) (σ : Store) (hr : look V "r" = some rW) (ho : look V "omega" = some (wd om))
    (hm : look V "mptr" = some (BitVec.ofNat 256 P.xN))
    (h6 : σ (.mem "vk" 6) = wd (omi ^ P.numNegLagranges))
    (he : ∀ e < P.den, ∀ w, (ex e).toAExpr.eval env
      (("pow_of_omega", wd (rowRootT om omi P.numNegLagranges e)) :: vset V "mptr" w)
      (writes σ "data" (fun t => P.tab 0 + t) f e) = f e) :
    (overTablePC P fun e => .store (pv "mptr") "data" (P.tab e) (ex e)).toACode.sem C env ω V σ =
      .next (vset V "mptr" (lagEnd P)) (writes σ "data" (fun t => P.tab 0 + t) f P.den) := by
  have htab : ∀ e, P.tab e = P.tab 0 + e := fun e => rfl
  have hr' : ∀ w, look (vset V "mptr" w) "r" = some rW := fun w => by
    rw [look_vset_ne _ _ _ _ (by decide), hr]
  have ho' : ∀ w, look (vset V "mptr" w) "omega" = some (wd om) := fun w => by
    rw [look_vset_ne _ _ _ _ (by decide), ho]
  have hm' : ∀ w, look (vset V "mptr" w) "mptr" = some w := fun w =>
    look_vset_same _ _ _ (mem_of_look hm)
  have hloop := forN_flat (C := C) (env := env) (ω := ω) (n := P.den)
    (init := toACodeL
      [.letE "pow_of_omega" (.load (pn "OMEGA_INV_TO_L_MPTR" (P.vkMptr + 32 * 6)) "vk" 6)])
    (c := PExpr.toAExpr (.op2 .lt (pv "mptr") (pv "mptr_end")))
    (post := fun _ => toACodeL [.assign "mptr" (padd (pv "mptr") (ph 0x20))])
    (body := fun e => toACodeL [.store (pv "mptr") "data" (P.tab e) (ex e),
      .assign "pow_of_omega" (pmulmod (pv "pow_of_omega") (pv "omega") (pv "r"))])
    (V := V) (σ := σ)
    (fun j => ("pow_of_omega", wd (rowRootT om omi P.numNegLagranges j)) ::
      vset V "mptr" (BitVec.ofNat 256 (P.xN + 32 * j)))
    (fun j => ("pow_of_omega", wd (rowRootT om omi P.numNegLagranges (j + 1))) ::
      vset V "mptr" (BitVec.ofNat 256 (P.xN + 32 * j)))
    (fun j => writes σ "data" (fun t => P.tab 0 + t) f j)
    (fun _ => by simp only [List.length_cons, vset_length])
    (fun _ => by simp only [List.length_cons, vset_length])
    (by
      line [h6, Nat.mul_zero, Nat.add_zero, vset_self V "mptr" _ hm, rowRootT, pow_zero, mul_one]
      rfl)
    (fun j hj => by
      simp only [toACodeL, PCode.toACode, semL, ACode.sem, he j hj]
      line [hr', ho', wd_mul, rowRootT_succ]
      rfl)
    (fun j _ => by line [hm', eval_add, vset_vset_same, Nat.mul_add, Nat.add_assoc, Nat.mul_one])
  refine Eq.trans hloop ?_
  rw [restoreV_cons _ _ _ (vset_length _ _ _)]
  rfl

/-- **From the inverses to the Lagrange values.**

    In words: with the inverses `u` in the table and `ν` (the inverse of `n`) in the key, entry `e`
    becomes `(x^n - 1) · ν · (u e · root e)`. The word after the table does not change.

    It holds for any words `u` and `ν`; that they are inverses is `denominators_sem` and
    `RepRoots` (`Stages/EarlyRel.lean`). Used by `lagrange_outside`. -/
theorem values_sem (P : LagrangePlan) (x om omi ν : Fr r) (u : ℕ → Fr r) (V : Vars) (σ : Store)
    (hr : look V "r" = some rW) (h3 : σ (.mem "vk" 3) = wd ν)
    (h6 : σ (.mem "vk" 6) = wd (omi ^ P.numNegLagranges)) (hu : TabIs P u σ) :
    ∃ σ', semL C env ω (toACodeL (lagrangeValuesPC P)) (lagV2 P x om V) σ =
        .next (lagV3 P x om ν V) σ' ∧
      TabIs P (fun e => (x ^ 2 ^ P.k - 1) * ν * (u e * rowRootT om omi P.numNegLagranges e)) σ' ∧
      ∀ k, ¬ cells "data" (P.tab 0) P.den k → σ' k = σ k := by
  have h := overTable_sem (C := C) (env := env) (ω := ω) P
    (fun e => pmulmod (pv "l_i_common")
       (pmulmod (.load (pv "mptr") "data" (P.tab e)) (pv "pow_of_omega") (pv "r")) (pv "r"))
    (fun e => wd ((x ^ 2 ^ P.k - 1) * ν * (u e * rowRootT om omi P.numNegLagranges e))) om omi
    (("l_i_common", wd ((x ^ 2 ^ P.k - 1) * ν)) :: vset (lagV2 P x om V) "mptr"
      (BitVec.ofNat 256 P.xN)) σ (by simp [look_cons, vset, lagV2, lagV1, hr])
    (by simp [look_cons, vset, lagV2, lagV1]) (by simp [look_cons, vset, lagV2, lagV1]) h6
    (fun e he w => by
      have hw : writes σ "data" (fun t => P.tab 0 + t) (fun e => wd ((x ^ 2 ^ P.k - 1) * ν *
          (u e * rowRootT om omi P.numNegLagranges e))) e (.mem "data" (P.tab e)) = wd (u e) := by
        rw [writes_not _ _ _ _ _ fun t ht h => by
          have h := (Slot.mem.inj h).2
          simp only [LagrangePlan.tab] at h
          omega]
        exact hu e he
      simp [PExpr.toAExpr, AExpr.eval, hw, look_cons, vset, lagV2, lagV1, hr, wd_mul])
  refine ⟨_, ?_, fun e he => writes_up _ _ _ he, fun k hk => writes_other _ _ _ hk⟩
  have h1 : (ACode.assign "mptr" P.xNE.toAExpr).sem C env ω (lagV2 P x om V) σ =
      .next (vset (lagV2 P x om V) "mptr" (BitVec.ofNat 256 P.xN)) σ := rfl
  have h2 : (ACode.letE "l_i_common" (PExpr.toAExpr (pmulmod (pv "x_n_minus_1")
      (.load (pn "N_INV_MPTR" (P.vkMptr + 32 * 3)) "vk" 3) (pv "r")))).sem C env ω
      (vset (lagV2 P x om V) "mptr" (BitVec.ofNat 256 P.xN)) σ =
      .next (("l_i_common", wd ((x ^ 2 ^ P.k - 1) * ν)) :: vset (lagV2 P x om V) "mptr"
      (BitVec.ofNat 256 P.xN)) σ := by
    simp [ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset, lagV2, lagV1, hr, h3, wd_mul]
  show semL C env ω [_, _, _] _ _ = _
  refine (semL_cons_next _ h1).trans ((semL_cons_next _ h2).trans ((semL_single _ _ _).trans
    (h.trans ?_)))
  simp [vset, lagV3, lagV2]
  rfl

/-- **The sum over the rows after the last usable one**: entries `1 … l-1`.

    In words: with the values `v` in the table, the piece ends normally, `l_blind` is the sum of
    `v 1 … v (l-1)`, and the cursor `l_i_cptr` is at entry `l`. No memory is written.

    `hl`: with `l < 2` the first entry read is not one of them and the cursor ends at entry 2; every
    accepted key has `l ≥ 2` (`domain_of_plan`). Used by `lagrange_outside`. -/
theorem lBlind_sem (P : LagrangePlan) (hl : 2 ≤ P.numNegLagranges) (x om ν : Fr r)
    (v : ℕ → Fr r) (V : Vars) (σ : Store) (hr : look V "r" = some rW) (hv : TabIs P v σ) :
    semL C env ω (toACodeL (lBlindPC P)) (lagV3 P x om ν V) σ =
      .next (lagV4 P x om ν
        ((List.range (P.numNegLagranges - 1)).map fun j => v (1 + j)).sum V) σ := by
  have hden : P.numNegLagranges ≤ P.den := by rw [LagrangePlan.den]; omega
  have hr3 : look (lagV3 P x om ν V) "r" = some rW := by simp [look_cons, lagV3, lagV2, lagV1, hr]
  have hloop := forN_flat (C := C) (env := env) (ω := ω) (n := P.numNegLagranges - 2)
    (init := toACodeL [.letE "l_i_cptr_end" (P.entryE P.numNegLagranges)])
    (c := PExpr.toAExpr (.op2 .lt (pv "l_i_cptr") (pv "l_i_cptr_end")))
    (post := fun _ => toACodeL [.assign "l_i_cptr" (padd (pv "l_i_cptr") (ph 0x20))])
    (body := fun j => toACodeL [.assign "l_blind" (.op3 .addmod (pv "l_blind")
       (.load (pv "l_i_cptr") "data" (P.tab (2 + j))) (pv "r"))])
    (V := ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * 2)) :: ("l_blind", wd (v 1)) ::
      lagV3 P x om ν V) (σ := σ)
    (fun j => ("l_i_cptr_end", BitVec.ofNat 256 (P.xN + 32 * P.numNegLagranges)) ::
      ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * (2 + j))) ::
      ("l_blind", wd ((List.range (j + 1)).map fun j => v (1 + j)).sum) :: lagV3 P x om ν V)
    (fun j => ("l_i_cptr_end", BitVec.ofNat 256 (P.xN + 32 * P.numNegLagranges)) ::
      ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * (2 + j))) ::
      ("l_blind", wd ((List.range (j + 1 + 1)).map fun j => v (1 + j)).sum) :: lagV3 P x om ν V)
    (fun _ => σ) (fun _ => rfl) (fun _ => rfl)
    (by
      line [LagrangePlan.entryE, LagrangePlan.xNE, eval_add, List.range_one, List.map_singleton,
        List.sum_singleton, Nat.zero_add, Nat.add_zero])
    (fun j hj => by
      have hj' := hv (2 + j) (by omega)
      rw [List.range_succ (n := j + 1), List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ← wd_add, show 1 + (j + 1) = 2 + j by omega]
      line [hj', hr3])
    (fun j _ => by
      line [eval_add, show P.xN + 32 * (2 + j) + 0x20 = P.xN + 32 * (2 + (j + 1)) by omega])
  have h1 := hv 1 (by omega)
  show semL C env ω [.letE "l_blind" (.load _ "data" (P.tab 1)), .letE "l_i_cptr" _, _] _ _ = _
  refine (semL_cons_next _ (V' := ("l_blind", wd (v 1)) :: lagV3 P x om ν V) (σ' := σ) ?_).trans
    ((semL_cons_next _ (V' := ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * 2)) ::
      ("l_blind", wd (v 1)) :: lagV3 P x om ν V) (σ' := σ) ?_).trans
      ((semL_single _ _ _).trans (hloop.trans ?_)))
  · simp only [ACode.sem, AExpr.eval, h1]
  · simp only [ACode.sem, LagrangePlan.entryE, LagrangePlan.xNE, PExpr.toAExpr, AExpr.eval,
      eval_add]
  · rw [restoreV_cons _ _ _ (by simp only [List.length_cons]),
      show 2 + (P.numNegLagranges - 2) = P.numNegLagranges by omega,
      show P.numNegLagranges - 2 + 1 = P.numNegLagranges - 1 by omega]
    rfl

/-- The sum over a list with its positions, one element longer. -/
theorem sum_zipIdx_append (l : List (Fr r)) (a : Fr r) (v : ℕ → Fr r) :
    ((l ++ [a]).zipIdx.map fun b => v b.2 * b.1).sum =
      (l.zipIdx.map fun b => v b.2 * b.1).sum + v l.length * a := by
  simp [List.zipIdx_append]

/-- **The evaluation of the public inputs**: the entries from `l` on, each times its public input,
    read from the calldata.

    In words: with the values `v` in the table and the public inputs `inst` at `INSTANCE_CPTR`
    (`hi`), `instance_eval` becomes the sum of `v (l + j) · inst j`. With no public input the loop
    has no round and the value is 0. No memory is written.

    `hb`: the addresses in the calldata do not overflow (`calldata_bound`). Used by
    `lagrange_outside`. -/
theorem instanceEval_sem (P : LagrangePlan) (hl : 2 ≤ P.numNegLagranges) (x om ν b : Fr r)
    (v : ℕ → Fr r) (inst : List (Fr r)) (hn : inst.length = P.numInstances)
    (hb : P.instanceCptr + 32 * P.numInstances < 2 ^ 256)
    (hi : ∀ j < P.numInstances,
      wordFrom env.calldata (P.instanceCptr + 32 * j) = wd (inst.getD j 0))
    (V : Vars) (σ : Store) (hr : look V "r" = some rW) (hv : TabIs P v σ) :
    semL C env ω (toACodeL (instanceEvalPC P)) (lagV4 P x om ν b V) σ =
      .next (lagV5 P x om ν b
        (inst.zipIdx.map fun a => v (P.numNegLagranges + a.2) * a.1).sum V) σ := by
  have hr3 : look (lagV3 P x om ν V) "r" = some rW := by simp [look_cons, lagV3, lagV2, lagV1, hr]
  have hloop := forN_flat (C := C) (env := env) (ω := ω) (n := P.numInstances)
    (init := toACodeL [.letE "instance_cptr" (pn "INSTANCE_CPTR" P.instanceCptr),
      .letE "instance_cptr_end" (padd (pv "instance_cptr") (ph (32 * P.numInstances)))])
    (c := PExpr.toAExpr (.op2 .lt (pv "instance_cptr") (pv "instance_cptr_end")))
    (post := fun _ => toACodeL [.assign "instance_cptr" (padd (pv "instance_cptr") (ph 0x20)),
                .assign "l_i_cptr" (padd (pv "l_i_cptr") (ph 0x20))])
    (body := fun j => toACodeL [.assign "instance_eval" (.op3 .addmod (pv "instance_eval")
       (pmulmod (.load (pv "l_i_cptr") "data" (P.tab (2 + (P.numNegLagranges - 2) + j)))
         (.cd (pv "instance_cptr")) (pv "r")) (pv "r"))])
    (V := ("instance_eval", wd 0) :: lagV4 P x om ν b V) (σ := σ)
    (fun j => ("instance_cptr_end", BitVec.ofNat 256 (P.instanceCptr + 32 * P.numInstances)) ::
      ("instance_cptr", BitVec.ofNat 256 (P.instanceCptr + 32 * j)) ::
      ("instance_eval", wd ((inst.take j).zipIdx.map fun a =>
        v (P.numNegLagranges + a.2) * a.1).sum) ::
      ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * (P.numNegLagranges + j))) :: ("l_blind", wd b) ::
        lagV3 P x om ν V)
    (fun j => ("instance_cptr_end", BitVec.ofNat 256 (P.instanceCptr + 32 * P.numInstances)) ::
      ("instance_cptr", BitVec.ofNat 256 (P.instanceCptr + 32 * j)) ::
      ("instance_eval", wd ((inst.take (j + 1)).zipIdx.map fun a =>
        v (P.numNegLagranges + a.2) * a.1).sum) ::
      ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * (P.numNegLagranges + j))) :: ("l_blind", wd b) ::
        lagV3 P x om ν V)
    (fun _ => σ) (fun _ => rfl) (fun _ => rfl)
    (by
      line [eval_add, Nat.mul_zero, Nat.add_zero, List.take_zero, List.zipIdx_nil, List.map_nil,
        List.sum_nil]
      rfl)
    (fun j hj => by
      have hj' := hv (P.numNegLagranges + j) (by rw [LagrangePlan.den]; omega)
      have hc : wordFrom env.calldata
          (BitVec.ofNat 256 (P.instanceCptr + 32 * j)).toNat = wd (inst.getD j 0) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi j hj
      have ht : inst.take (j + 1) = inst.take j ++ [inst.getD j 0] := by
        rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      have hs := sum_zipIdx_append (inst.take j) (inst.getD j 0)
        fun t => v (P.numNegLagranges + t)
      rw [List.length_take, Nat.min_eq_left (by omega)] at hs
      rw [ht, hs, ← wd_add, ← wd_mul]
      line [show 2 + (P.numNegLagranges - 2) = P.numNegLagranges by omega, hj', hr3, hc])
    (fun j _ => by
      line [eval_add, show P.xN + 32 * (P.numNegLagranges + j) + 0x20 =
        P.xN + 32 * (P.numNegLagranges + (j + 1)) by omega,
        show P.instanceCptr + 32 * j + 0x20 = P.instanceCptr + 32 * (j + 1) by omega])
  show semL C env ω [.letE "instance_eval" (.lit 0), _] _ _ = _
  refine (semL_cons_next _ (V' := ("instance_eval", wd 0) :: lagV4 P x om ν b V) (σ' := σ) ?_).trans
    ((semL_single _ _ _).trans (hloop.trans ?_))
  · simp only [ACode.sem, AExpr.eval]; rfl
  · rw [← hn, List.take_length, restoreV, hn]
    simp [lagV5, lagV4]

/-- **The six results**, written over the first six entries of the table.

    In words: with the values `v` in the table and `w` in the word after it, the piece ends normally
    and the first six entries hold `x^n`, `w`, `v 0` (the last usable row), the sum `b`, `v l` (row
    0) and the evaluation `s`. The three values of the table are read before the first store.

    The variables that the piece adds (`D`) are not named: the block drops them. `hl`: entry `l` is
    in the table. Used by `lagrange_outside`. -/
theorem results_sem (P : LagrangePlan) (hl : 2 ≤ P.numNegLagranges) (x om ν b s w : Fr r)
    (v : ℕ → Fr r) (V : Vars) (σ : Store) (hv : TabIs P v σ)
    (hw : σ (.mem "data" (P.tab P.den)) = wd w) :
    ∃ D σ', semL C env ω (toACodeL (lagrangeResultsPC P)) (lagV5 P x om ν b s V) σ =
        .next (D ++ lagV5 P x om ν b s V) σ' ∧
      (∀ e < 6, σ' (.mem "data" (P.tab e)) =
        [wd (x ^ 2 ^ P.k), wd w, wd (v 0), wd b, wd (v P.numNegLagranges), wd s].getD e 0) ∧
      ∀ k, ¬ cells "data" (P.tab 0) 6 k → σ' k = σ k := by
  have hden : P.numNegLagranges < P.den := by rw [LagrangePlan.den]; split <;> omega
  have h0 := hv 0 (by omega)
  have h1 := hv P.numNegLagranges hden
  refine ⟨[("l_0", wd (v P.numNegLagranges)), ("l_last", wd (v 0)), ("x_n_minus_1_inv", wd w)],
    writes σ "data" (fun t => P.tab 0 + t) (fun e =>
      [wd (x ^ 2 ^ P.k), wd w, wd (v 0), wd b, wd (v P.numNegLagranges), wd s].getD e 0) 6,
    ?_, fun e he => writes_up _ _ _ he, fun k hk => writes_other _ _ _ hk⟩
  simp only [lagrangeResultsPC, lagV5, lagV3, lagV2, lagV1]
  line [h0, h1, hw]
  rfl

end Midfall.Proofs.Algebra.Stages
