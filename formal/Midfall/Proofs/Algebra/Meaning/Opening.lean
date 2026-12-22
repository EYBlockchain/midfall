import Midfall.Ir.Blocks.Opening
import Midfall.Ir.Check
import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Algebra.Word.ModR

/-!
# Midfall.Proofs.Algebra.Meaning.Opening: the meaning of the opening family

## Purpose
The meanings (SPEC §5.6) of the opening family's blocks (`Midfall.Ir.Blocks.Opening`): the `x4`
powers and `v`, both variants and every number of point sets, at the word level and as numbers
modulo `r`; and the `scalar_inv` call site, for any precompile function. The link of `scalar_inv`
to the field inverse needs the specification's modexp and is in
`Midfall.Proofs.Algebra.Word.Modexp`. Layer: algebra (SPEC §3, §11).

## Main definitions
* `pV`, `hdV`: the power bindings of the `x4` block.
* `qW`, `vAcc`, `vFin`, `evN`: the evaluations read, the running sum, its final value, and the
  evaluations as numbers.
* `siIO`, `frameStore`, `siIn`: `scalar_inv`'s precompile call, its frame stores and its input.

## Main statements
* `x4_sem_at`: **the `x4` block's meaning**, word level, for any slot of `f_eval`; `x4_sem` is the
  case of the region `fEval`.
* `vFin_toNat`: **the `x4` block as numbers**: `v = Σ_s e_s · x4^s mod r` (each power truncated
  to 128 bits in the truncated variant).
* `si_sem`: **the `scalar_inv` call site's meaning**, for any precompile function.

## Proof strategy
The `x4` block by `semL_rangeMap`/`semL_rangeFlat`, each step by `simp only` with the lookup
lemmas; names told apart by `idxName_ne` and `idxName_inj` (`Midfall.Ir.Names`). As numbers, by
`mulmod_r`, `addmod_r` and induction on the sum. `scalar_inv` by unfolding and a split on the
zero test and the precompile's answer.

## Assumptions
The variables read are bound; `nSets ≥ 1`; the helper table entry.

## References
SPEC §5.6, §8, §18.8; deployed contract lines 3181 and 3197–3213. Moved from the slice (SPEC
§18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-! ### The `x4` powers and `v` -/

/-- The bindings `x4_pow_k … x4_pow_1`, innermost first. -/
def pV (trunc : Bool) (x : U256) : Nat → Vars
  | 0 => []
  | k + 1 => (pw (k + 1), powE trunc x (k + 1)) :: pV trunc x k

/-- The first binding: `x4_pow_full` (the product after `k` steps) or `x4_pow_0 = 1`. -/
def hdV (trunc : Bool) (x : U256) (k : Nat) : String × U256 :=
  if trunc then ("x4_pow_full", powW x k) else (pw 0, BitVec.ofNat 256 1)

/-- A name that is no power name reads through the powers. -/
theorem look_pV_ne (trunc : Bool) (x : U256) {y : String} (hy : ∀ j, pw j ≠ y) :
    ∀ k (V : Vars), look (pV trunc x k ++ V) y = look V y
  | 0, V => rfl
  | k + 1, V => by simp [pV, look_cons, hy (k + 1), look_pV_ne trunc x hy k V]

/-- Power `0 < j ≤ k` reads its value. -/
theorem look_pV (trunc : Bool) (x : U256) {j : Nat} (hj : 0 < j) :
    ∀ k, j ≤ k → ∀ (V : Vars), look (pV trunc x k ++ V) (pw j) = some (powE trunc x j)
  | 0, h, _ => by omega
  | k + 1, h, V => by
      by_cases hjk : j = k + 1
      · subst hjk; simp [pV, look_cons]
      · have hne : pw (k + 1) ≠ pw j := fun h => hjk (idxName_inj h).symm
        simp [pV, look_cons, hne, look_pV trunc x hj k (by omega) V]

/-- The evaluation of set `s ≥ 1` as the code reads it. -/
def qW (cd : List UInt8) (q : U256) (s : Nat) : U256 :=
  wordFrom cd ((q + BitVec.ofNat 256 (32 * s)).toNat)

/-- `v` after the terms of sets `0 … k`, as the code computes it. -/
def vAcc (trunc : Bool) (cd : List UInt8) (q x : U256) : Nat → U256
  | 0 => wordFrom cd q.toNat
  | k + 1 => Op3.eval .addmod (vAcc trunc cd q x k)
      (Op3.eval .mulmod (qW cd q (k + 1)) (powE trunc x (k + 1)) rW) rW

/-- `v` at the end of block 3: the last term is `f` at power `nSets`. -/
def vFin (trunc : Bool) (cd : List UInt8) (q x f : U256) (nSets : Nat) : U256 :=
  Op3.eval .addmod (vAcc trunc cd q x (nSets - 1)) (Op3.eval .mulmod f (powE trunc x nSets) rW) rW

/-- The power bindings bind only power names. -/
theorem fst_pV (trunc : Bool) (x : U256) : ∀ k, ∀ p ∈ pV trunc x k, ∃ j, p.1 = pw j
  | 0, _, hp => by cases hp
  | k + 1, p, hp => by
      simp only [pV, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨k + 1, rfl⟩
      · exact fst_pV trunc x k p hp

/-- A name that is neither a power name nor `x4_pow_full` reads through the first binding. -/
theorem look_hdV (trunc : Bool) (x : U256) (k : Nat) (V : Vars) {y : String}
    (h1 : ∀ j, pw j ≠ y) (h2 : "x4_pow_full" ≠ y) : look (hdV trunc x k :: V) y = look V y := by
  cases trunc <;> simp [hdV, look_cons, h1 0, h2]

/-- The erasure of the `x4` block, for any slot of `f_eval` (`x4BlockPC_toACode` is this for the
    region `fEval`). -/
theorem x4BlockPC_toACode_at (n : Nat) (trunc : Bool) (fA : Nat) (rf : RegionName) (i : Nat) :
    toACodeL (x4BlockPC n trunc fA rf i) = x4Pows trunc n ++
      [.letE "v" (.cd (av "Q_EVAL_CPTR"))] ++
      (List.range (n - 1)).map (fun k => vTerm (qEval (k + 1)) (k + 1)) ++
      [vTerm (.load (al fA) rf i) n] := by
  cases trunc <;> simp only [x4BlockPC, x4Pows, toACodeL_append, toACodeL_map, toACodeL_flatMap,
    toACodeL, Bool.false_eq_true, ite_true, ite_false] <;> rfl

/-- **The block of the powers of `x4` and of `v`, for any slot of `f_eval`.**

    Reading: with `x4`, `r` and `Q_EVAL_CPTR` in variables, the block declares the powers of `x4`
    (`pV`, after the first binding `hdV`) and `v`, whose value is `vFin`: the evaluations in the
    calldata and the word `f_eval` at `rf[i]`, each times its power. The store is unchanged.

    The section reads `data` at `F_EVAL_MPTR`; `x4_sem` is this statement for the region `fEval`,
    word 0, a name of the first examples.

    What it does not say: the value as a number (`vFin_toNat`). -/
theorem x4_sem_at (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (n fA : Nat)
    (trunc : Bool) (x q : U256) (rf : Midfall.Ir.RegionName) (i : Nat) (hn : 0 < n)
    (hx : look V "x4" = some x) (hr : look V "r" = some rW)
    (hq : look V "Q_EVAL_CPTR" = some q) :
    semL C env ω (toACodeL (Midfall.Ir.x4BlockPC n trunc fA rf i)) V σ =
      .next (("v", vFin trunc env.calldata q x (σ (.mem rf i)) n) ::
        pV trunc x n ++ hdV trunc x n :: V) σ := by
  -- Strategy: `semL_rangeMap`/`semL_rangeFlat` for the powers and `semL_rangeMap` for the terms;
  -- each step by `simp only` with the lookup lemmas, then `rfl`; names told apart by the name kit.
  -- (1) name facts; (2) the powers (`hP`); (3) `let v` (`hv`); (4) the middle terms (`hm`);
  -- (5) the last term.
  have ne : ∀ s, idxFree "x4_pow_" s = true → ∀ j, pw j ≠ s := fun s h => idxName_ne h
  have nx := ne "x4" rfl
  have nr := ne "r" rfl
  have nv := ne "v" rfl
  have nq := ne "Q_EVAL_CPTR" rfl
  have nf := ne "x4_pow_full" rfl
  have lk : ∀ t k j y w, (∀ i, pw i ≠ y) → "x4_pow_full" ≠ y → look V y = some w →
      look (pV t x k ++ hdV t x j :: V) y = some w := fun t k j y w h1 h2 h => by
    rw [look_pV_ne t x h1, look_hdV t x j V h1 h2, h]
  have hP : semL C env ω (x4Pows trunc n) V σ =
      .next (pV trunc x n ++ hdV trunc x n :: V) σ := by
    cases trunc
    · have h0 : (ACode.letE (pw 0) (al 1)).sem C env ω V σ =
          .next (pV false x 0 ++ hdV false x 0 :: V) σ := rfl
      rw [x4Pows, ite_eq_right (by decide), semL_cons_next _ h0]
      refine semL_rangeMap _ (fun k => pV false x k ++ hdV false x 0 :: V) (fun _ => σ) n
        fun k _ => ?_
      have hk : look (pV false x k ++ hdV false x 0 :: V) (pw k) = some (powW x k) := by
        cases k with
        | zero => simp [pV, hdV, look_cons]; rfl
        | succ k => exact look_pV false x (Nat.succ_pos k) _ (Nat.le_refl _) _
      simp only [ACode.sem, AExpr.eval, hk, lk false k 0 "x4" x nx (by decide) hx,
        lk false k 0 "r" rW nr (by decide) hr, Option.getD]
      rfl
    · have h0 : (ACode.letE "x4_pow_full" (al 1)).sem C env ω V σ =
          .next (pV true x 0 ++ hdV true x 0 :: V) σ := rfl
      rw [x4Pows, ite_eq_left rfl, semL_cons_next _ h0]
      refine semL_rangeFlat _ (fun k => pV true x k ++ hdV true x k :: V) (fun _ => σ) n
        fun k _ => ?_
      have hA : ∀ p ∈ pV true x k, p.1 ≠ "x4_pow_full" := fun p hp => by
        obtain ⟨j, hj⟩ := fst_pV true x k p hp; rw [hj]; exact nf j
      have hf : ∀ w, look (pV true x k ++ ("x4_pow_full", w) :: V) "x4_pow_full" = some w :=
        fun w => by rw [look_pV_ne true x nf, look_cons, ite_eq_left rfl]
      have hf' : look (pV true x k ++ hdV true x k :: V) "x4_pow_full" = some (powW x k) := hf _
      simp only [semL, ACode.sem, AExpr.eval, hf', lk true k k "x4" x nx (by decide) hx,
        lk true k k "r" rW nr (by decide) hr, Option.getD]
      simp only [hdV, ite_true, vset_append_cons _ _ _ _ _ hA, hf]
      rfl
  have hv : semL C env ω (x4Pows trunc n ++ [.letE "v" (.cd (av "Q_EVAL_CPTR"))]) V σ =
      .next (("v", vAcc trunc env.calldata q x 0) :: pV trunc x n ++ hdV trunc x n ::
          V) σ := by
    rw [semL_append_next _ hP, semL_single]
    simp [ACode.sem, AExpr.eval, lk trunc n n "Q_EVAL_CPTR" q nq (by decide) hq, vAcc]
  have lQ := lk trunc n n "Q_EVAL_CPTR" q nq (by decide) hq
  have lR := lk trunc n n "r" rW nr (by decide) hr
  have hm := semL_rangeMap (C := C) (env := env) (ω := ω)
    (fun k => vTerm (qEval (k + 1)) (k + 1))
    (fun k => ("v", vAcc trunc env.calldata q x k) :: pV trunc x n ++ hdV trunc x n :: V)
    (fun _ => σ) (n - 1) fun k hk => by
      simp [ACode.sem, vTerm, AExpr.eval, look_cons, vset, lQ, lR, (nv _).symm, vAcc, qW,
        Op2.eval, look_pV trunc x (Nat.succ_pos k) n (by omega)]
  rw [x4BlockPC_toACode_at, semL_append_next _ (by rw [semL_append_next _ hv]; exact hm),
    semL_single]
  simp [ACode.sem, vTerm, AExpr.eval, look_cons, vset, lR, (nv _).symm, vFin,
    look_pV trunc x hn n (Nat.le_refl _)]

/-- **The meaning of the `x4` block (word level), both variants, for every `nSets ≥ 1`**: the
    powers are bound in order, `x4_pow_s = powE trunc x s`, and `v` is the accumulated sum
    `vFin`.

    Hypotheses: `x4 = x`, `r = r`, `Q_EVAL_CPTR = q`; `nSets ≥ 1`.

    What it does not say: the value as a number (`vFin_toNat`).

    Used by the slice's meaning (`Midfall.Examples.slP_sem`). -/
theorem x4_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (nSets fA : Nat)
    (trunc : Bool) (x q : U256) (hn : 0 < nSets) (hx : look V "x4" = some x)
    (hr : look V "r" = some rW) (hq : look V "Q_EVAL_CPTR" = some q) :
    semL C env ω (toACodeL (x4BlockPC nSets trunc fA)) V σ =
      .next (("v", vFin trunc env.calldata q x (σ (.mem "fEval" 0)) nSets) ::
        pV trunc x nSets ++ hdV trunc x nSets :: V) σ :=
  x4_sem_at C env ω V σ nSets fA trunc x q "fEval" 0 hn hx hr hq

/-! ### As numbers modulo `r` -/

/-- **`v` after `k` terms, as numbers, up to `r`.** -/
theorem vAcc_mod (trunc : Bool) (cd : List UInt8) (q x : U256) (e : Nat → Nat)
    (he0 : e 0 = (wordFrom cd q.toNat).toNat) :
    ∀ k, (∀ s, 0 < s → s ≤ k → e s = (qW cd q s).toNat) →
      (vAcc trunc cd q x k).toNat % frMod =
        polyS e (fun s => (powE trunc x s).toNat) k % frMod
  | 0, _ => by simp [vAcc, polyS, he0]
  | k + 1, he => by
      rw [vAcc, addmod_r, Nat.mod_mod, mulmod_r, polyS, he (k + 1) (by omega) (Nat.le_refl _),
        Nat.add_mod, vAcc_mod trunc cd q x e he0 k (fun s h1 h2 => he s h1 (by omega)),
        ← Nat.add_mod, Nat.add_mod_mod]

/-- The evaluations of the `x4` block, as numbers: set `0` at `Q_EVAL_CPTR`, set `0 < s < nSets` at
    `Q_EVAL_CPTR + 32 s`, and `f` for `s = nSets`. -/
def evN (cd : List UInt8) (q f : U256) (nSets s : Nat) : Nat :=
  if s = nSets then f.toNat else if s = 0 then (wordFrom cd q.toNat).toNat else (qW cd q s).toNat

/-- **The `x4` block as numbers**: for `nSets ≥ 1`,
    `v = Σ_{s ≤ nSets} e_s · pow_s mod r` with `e_s` the evaluations (`evN`) and `pow_s` as
    `powE_toNat` says (`pow_0 = 1`).

    What it does not say: that this is the value of the Reference's multi-open. For the generated
    contract, `vFin_wd` (`Stages/Opening/MsmValue.lean`) and `vCalc_ok` (`Stages/OpeningMsm.lean`)
    say it. -/
theorem vFin_toNat (trunc : Bool) (cd : List UInt8) (q x f : U256) (nSets : Nat)
    (hn : 0 < nSets) : (vFin trunc cd q x f nSets).toNat =
      polyS (evN cd q f nSets) (fun s => (powE trunc x s).toNat) nSets % frMod := by
  obtain ⟨m, rfl⟩ : ∃ m, nSets = m + 1 := ⟨nSets - 1, by omega⟩
  have hA := vAcc_mod trunc cd q x (evN cd q f (m + 1)) (by simp [evN]) m
    (fun s h1 h2 => by simp [evN, show s ≠ m + 1 by omega, show s ≠ 0 by omega])
  rw [vFin, Nat.add_sub_cancel, addmod_r, mulmod_r, polyS,
    show evN cd q f (m + 1) (m + 1) = f.toNat by simp [evN], Nat.add_mod, hA, ← Nat.add_mod,
    Nat.add_mod_mod]

/-! ### The `scalar_inv` call site -/

/-- The precompile call of `scalar_inv`: six input words at `fr[0]`, one output word at `fr[0]`. -/
abbrev siIO : CallIO := cio 0x05 (av "p") "fr" 0 6 (av "p") "fr" 0 1

/-- The store after the six frame stores: `[32, 32, 32, x, r - 2, r]` at `fr[0 … 5]`. -/
def frameStore (σ : Store) (x : U256) : Store :=
  (((((σ.set (.mem "fr" 0) (BitVec.ofNat 256 32)).set (.mem "fr" 1) (BitVec.ofNat 256 32)).set
    (.mem "fr" 2) (BitVec.ofNat 256 32)).set (.mem "fr" 3) x).set (.mem "fr" 4)
    (BitVec.ofNat 256 frMod - BitVec.ofNat 256 2)).set (.mem "fr" 5) (BitVec.ofNat 256 frMod)

/-- The bytes sent to the modexp precompile for argument `x` (the frame, whatever the store). -/
def siIn (x : U256) : List UInt8 := siIO.input (frameStore (fun _ => 0) x)

/-- The input does not depend on the store. -/
theorem siIn_eq (σ : Store) (x : U256) : siIO.input (frameStore σ x) = siIn x := by
  simp [siIn, CallIO.input, Bytes.wordsBytes, List.range_succ, frameStore, Store.set]

/-- **The meaning of the `scalar_inv` call site `let y := scalar_inv(z)`**, in the ordinary world,
    for any precompile function `P`: zero is rejected; otherwise `y` is the word `P` returns for
    the modexp frame (written over the frame's first word), and a failed call or an answer of the
    wrong length is rejected.

    Hypotheses: `hF`, the helper table has `scalar_inv`'s printed entry; `hx`, `z = x`.

    What it does not say: that the answer is the inverse (that needs honest precompiles:
    `Midfall.Proofs.Algebra.si_inv_link`).

    Used by `si_inv_link` and the slice's meaning (`Midfall.Examples.slP_sem`). -/
theorem si_sem (C : Ctx) (env : ExecEnv) (P : Precompiles) (y z : String) (s : Nat) {A : Nat}
    (V : Vars) (σ : Store) (x : U256) (hF : C.F.lookup "scalar_inv" = some (siSig A).2)
    (hx : look V z = some x) :
    (siCallPC y z s A).toACode.sem C env (Oracle.ordinary P) V σ =
      if x = 0 then .reject else
      match P (BitVec.ofNat 256 5) (siIn x) with
      | none => .reject
      | some out => if siIO.lenOk out then
          .next ((y, siIO.answer (frameStore σ x) out 0) :: V)
            (Store.setOut (frameStore σ x) siIO out)
        else .reject := by
  -- Strategy: unfold the call; split on `x = 0` (the guard) and on the precompile's answer.
  by_cases h0 : x = 0
  · simp [siCallPC, PCode.toACode, PExpr.toAExpr, PFn.sig, scalarInvPF, ACode.sem, semL, hF, siI,
      fnEnv, AExpr.eval, Op1.eval, blockRes, look_cons, hx, h0, b2w]
  · have h0' : (x = 0#256) = False := eq_false h0
    have hin := siIn_eq σ x
    simp only [frameStore] at hin
    simp only [h0, ite_false]
    cases hq : P (BitVec.ofNat 256 5) (siIn x) with
    | none =>
        simp [siCallPC, PCode.toACode, PExpr.toAExpr, PFn.sig, scalarInvPF, ACode.sem, semL, hF,
            siI, fnEnv, AExpr.eval, Op1.eval, Op2.eval, blockRes,
          look_cons, hx, h0', b2w, Oracle.ordinary, hin, hq]
    | some out =>
        simp [siCallPC, PCode.toACode, PExpr.toAExpr, PFn.sig, scalarInvPF, ACode.sem, semL, hF,
            siI, fnEnv, AExpr.eval, Op1.eval, Op2.eval, blockRes,
          look_cons, hx, h0', b2w, Oracle.ordinary, frameStore, hin, hq]
        cases hl : (cio 5 (av "p") "fr" 0 6 (av "p") "fr" 0 1).lenOk out
        · simp
        · simp [restoreV, vset, look_cons, Store.setOut]

end Midfall.Proofs.Algebra
