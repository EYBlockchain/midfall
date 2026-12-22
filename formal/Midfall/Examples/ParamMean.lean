import Midfall.Proofs.Algebra.Rules
import Midfall.Examples.ParamInst

/-!
# Midfall.Examples.ParamMean: the meaning of the instance block, exactly, for every `n`

## Purpose
Regression example (meaning, first loop). Round 3 unrolled the 19 iterations of the instance loop by
`simp`; here the meaning of the parametric block is computed exactly for every `n`: when it rejects,
and otherwise the resulting variables and store.

## Main definitions
* `instWord env cptr0 j`: instance `j` (the calldata word at `cptr0 + 32 j`).
* `instSucc … k`: `success` after `k` iterations; `instStore … k`: the store; `instH … j`: the
  variables at the head of iteration `j`.

## Main statements
* `inst_iter`: one iteration, exactly; `inst_iters`: all `n` (by `forIter_inv`).
* `instBlockP_sem`: **the block's meaning**: reject iff `instSucc … n = 0`, else the normal end with
  `success` and `buf_len` updated and `tr[t0 … t0+n]` written.
* `instSucc_eq`, `instBlockP_rejects`: **the exact rejection condition**.
* `instances_below_r`: round 3's theorem, for every `n`.

## Proof strategy
One `simp` evaluates an iteration on symbolic variables, with the variable-list normal form of
`Midfall.Proofs.Algebra.Rules` (`vset_vset_vset`, `look_vset`, …); `forIter_inv` does the induction.
The block makes no precompile call, so the oracle `ω` plays no part.

## Assumptions
`success`, `buf_len`, `r` bound with the stated values; `cptr0 + 32 n < 2^256`; the helper table
entry of `common_word`.

## References
SPEC §5.6, §18.4. Deployed contract lines 926–940. Transcribed from prototype round 4b,
`Proto/Code/ParamMean.lean`, adapted to the meaning with an oracle.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Algebra

/-- Instance word `j`: the calldata word at `cptr0 + 32 j`. -/
def instWord (env : ExecEnv) (cptr0 j : Nat) : U256 := wordFrom env.calldata (cptr0 + 32 * j)

/-- The `success` flag after `k` iterations. -/
def instSucc (env : ExecEnv) (s rv : U256) (cptr0 : Nat) : Nat → U256
  | 0 => s
  | k + 1 => instSucc env s rv cptr0 k &&& b2w ((instWord env cptr0 k).ult rv)

/-- The store after the first `common_word` call and `k` iterations. -/
def instStore (env : ExecEnv) (σ : Store) (n cptr0 t0 : Nat) : Nat → Store
  | 0 => σ.set (.mem "tr" t0) (BitVec.ofNat 256 n)
  | k + 1 => (instStore env σ n cptr0 t0 k).set (.mem "tr" (t0 + 1 + k)) (instWord env cptr0 k)

/-- The variables at the head of iteration `j`. -/
def instH (env : ExecEnv) (V : Vars) (s rv b : U256) (n cptr0 j : Nat) : Vars :=
  ("instance_cptr_end", BitVec.ofNat 256 cptr0 + BitVec.ofNat 256 (32 * n)) ::
  ("instance_cptr", BitVec.ofNat 256 (cptr0 + 32 * j)) ::
  vset (vset V "success" (instSucc env s rv cptr0 j)) "buf_len" (b + BitVec.ofNat 256 (32 * (j +
      1)))

/-- One iteration of the instance loop, exactly. -/
theorem inst_iter (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (s rv b : U256) (n
    cptr0 t0 j : Nat)
    (hF : C.F.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩)
    (hs : "success" ∈ V.map Prod.fst) (hb : "buf_len" ∈ V.map Prod.fst)
    (hr : look V "r" = some rv) (hc : cptr0 + 32 * j < 2 ^ 256) :
    iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP t0 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ)) j
      (instH env V s rv b n cptr0 j) (instStore env σ n cptr0 t0 j) =
    .next (instH env V s rv b n cptr0 (j + 1)) (instStore env σ n cptr0 t0 (j + 1)) := by
  simp [iterStep, blockRes, semL, ACode.sem, instBodyP, instPostP, cwI, hF, fnEnv, vsetMany,
    instH, look_cons, AExpr.eval, Op2.eval, restoreV, look_vset, vset_names, vset_length, hs, hb,
        hr,
    Nat.mod_eq_of_lt hc, vset_vset_vset, vset_vset_same, instSucc, instStore, instWord, vset]
  refine ⟨?_, ?_⟩
  · rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.ofNat_add_ofNat]
    congr 1
  · rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
    congr 3

/-- The instance loop, exactly, for every `n`. -/
theorem inst_iters (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (s rv b : U256) (n
    cptr0 t0 : Nat)
    (hF : C.F.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩)
    (hs : "success" ∈ V.map Prod.fst) (hb : "buf_len" ∈ V.map Prod.fst)
    (hr : look V "r" = some rv) (hc : cptr0 + 32 * n < 2 ^ 256) :
    forIter (iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP t0 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ))) n 0
      (instH env V s rv b n cptr0 0) (instStore env σ n cptr0 t0 0) =
    .next (instH env V s rv b n cptr0 n) (instStore env σ n cptr0 t0 n) := by
  obtain ⟨V', σ', h, hV,
      hσ⟩ := forIter_inv (iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP t0 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ)))
    (fun j W τ => W = instH env V s rv b n cptr0 j ∧ τ = instStore env σ n cptr0 t0 j) n 0
    (fun j _ hj W τ ⟨hW, hτ⟩ => ⟨_, _, by
      rw [hW, hτ, inst_iter C env ω V σ s rv b n cptr0 t0 j hF hs hb hr (by omega)], rfl, rfl⟩)
    _ _ ⟨rfl, rfl⟩
  rw [h, hV, hσ, Nat.zero_add]

/-- **The meaning of the instance block, exactly, for every `n`.**

    In words: for any helper table that maps `common_word` to its printed body, any call
    environment, any store, and any variables in which `success = s`, `buf_len = b`, `r = rv`: the
    block rejects iff `instSucc … n` (the incoming `s` and-ed with `lt(word_j, rv)` for each
    instance `j < n`) is zero; otherwise it ends normally with exactly the incoming variables except
    `success := instSucc … n` and `buf_len := b + 32 (n + 1)`, and the store with `tr[t0] := n` and
    `tr[t0 + 1 + j] := word_j` for `j < n`.

    Hypotheses: the three `look`s make the block's reads defined (a missing name reads as `0` in
    this meaning, which would change the result); `cptr0 + 32 n < 2^256` makes the calldata offsets
    the plain sums.

    What it does not say: anything about the Yul code (that is the soundness theorem's job). -/
theorem instBlockP_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (s rv b : U256)
    (n cptr0 t0 : Nat)
    (hF : C.F.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩)
    (hs : look V "success" = some s) (hb : look V "buf_len" = some b)
    (hr : look V "r" = some rv) (hc : cptr0 + 32 * n < 2 ^ 256) :
    (instBlockP n cptr0 t0).sem C env ω V σ =
      if instSucc env s rv cptr0 n = 0 then .reject
      else .next (vset (vset V "success" (instSucc env s rv cptr0 n)) "buf_len"
        (b + BitVec.ofNat 256 (32 * (n + 1)))) (instStore env σ n cptr0 t0 n) := by
  -- Strategy: (1) the loop by `inst_iters`;
  -- (2) the first call, the `let`, the loop's scope exit and the final guard by `simp`.
  have hs' := mem_of_look hs
  have hb' := mem_of_look hb
  have hloop := inst_iters C env ω V σ s rv b n cptr0 t0 hF hs' hb' hr hc
  simp only [instH, instStore, instSucc, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one,
    vset_self V "success" s hs] at hloop
  simp [ACode.sem, semL, instBlockP, hF, cwI, fnEnv, vsetMany, look_cons, AExpr.eval, Op2.eval,
    restoreV, vset, hb, blockRes_next, blockRes_reject, hloop, vset_length, look_vset, vset_names,
        hs', hb',
    Op1.eval]
  by_cases h : instSucc env s rv cptr0 n = 0
  · simp [h, b2w]
  · have h' : ¬ instSucc env s rv cptr0 n = 0#256 := h
    rw [decide_eq_false h', show b2w false = 0#256 from rfl, ite_eq_left rfl]
    simp [restoreV, vset_length]
    exact h'

/-- **The `success` flag in closed form**: after `0` iterations it is the incoming `s`; after
    `k ≥ 1` it is `s &&& 1` when the first `k` instance words are all below `rv`, and `0` otherwise.
-/
theorem instSucc_eq (env : ExecEnv) (s rv : U256) (cptr0 : Nat) : ∀ k, 0 < k →
    instSucc env s rv cptr0 k =
      if ∀ j < k, (instWord env cptr0 j).ult rv = true then s &&& 1#256 else 0#256 := by
  -- Strategy: (1) induction on `k`;
  -- (2) each step and-s a 0/1 comparison into the flag: `s &&& 1` while all pass, 0 after a
  -- failure.
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [instSucc]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simp only [instSucc]
        by_cases h : (instWord env cptr0 0).ult rv = true
        · rw [ite_eq_left (fun j hj => by rw [show j = 0 by omega]; exact h), h]; rfl
        · rw [ite_eq_right (fun hall => h (hall 0 (by omega)))]
          simp only [Bool.not_eq_true] at h
          rw [h]; exact BitVec.and_zero
      · rw [ih hk0]
        by_cases h : (instWord env cptr0 k).ult rv = true
        · rw [h, show b2w true = 1#256 from rfl]
          by_cases hall : ∀ j < k, (instWord env cptr0 j).ult rv = true
          · rw [ite_eq_left hall, ite_eq_left (fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
              · exact hall j hj
              · rw [hj]; exact h), BitVec.and_assoc, BitVec.and_self]
          · rw [ite_eq_right hall, ite_eq_right (fun h2 => hall (fun j hj => h2 j (by omega)))]
            exact BitVec.zero_and
        · simp only [Bool.not_eq_true] at h
          rw [h, show b2w false = 0#256 from rfl, BitVec.and_zero,
            ite_eq_right (fun h2 => by have := h2 k (by omega); rw [h] at this; cases this)]

/-- **When the instance block rejects, exactly.**

    In words: for `n ≥ 1` the block rejects if and only if bit 0 of the incoming `success` is clear
    or some instance word is not below `rv`; for `n = 0` if and only if the incoming `success` is
    zero (the final `iszero(success)` test sees the untouched word). Otherwise the result is the
    normal end of `instBlockP_sem`.

    Hypotheses: as `instBlockP_sem`.

    What it does not say: that the incoming `success` is `1` (the contract's earlier code sets it; a
    caller that passes `2` would see every proof rejected, which is the finding). -/
theorem instBlockP_rejects (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (s rv b : U256)
    (n cptr0 t0 : Nat)
    (hF : C.F.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩)
    (hs : look V "success" = some s) (hb : look V "buf_len" = some b)
    (hr : look V "r" = some rv) (hc : cptr0 + 32 * n < 2 ^ 256) :
    (instBlockP n cptr0 t0).sem C env ω V σ = .reject ↔
      (n = 0 ∧ s = 0#256) ∨
      (0 < n ∧ (s &&& 1#256 = 0#256 ∨
        ∃ j < n, (wordFrom env.calldata (cptr0 + 32 * j)).ult rv = false)) := by
  -- Strategy: (1) rewrite by `instBlockP_sem`;
  -- (2) `n = 0`: the flag is the incoming word; `n ≥ 1`: `instSucc_eq`, then case on whether all
  -- instance words pass.
  rw [instBlockP_sem C env ω V σ s rv b n cptr0 t0 hF hs hb hr hc]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [instSucc]
    by_cases h : s = 0#256 <;> simp [h]
  · rw [instSucc_eq env s rv cptr0 n hn]
    by_cases hall : ∀ j < n, (instWord env cptr0 j).ult rv = true
    · rw [ite_eq_left hall]
      have : ¬ ∃ j < n, (wordFrom env.calldata (cptr0 + 32 * j)).ult rv = false := by
        rintro ⟨j, hj,
            h⟩; have := hall j hj; simp only [instWord] at this; rw [h] at this; cases this
      by_cases h : s &&& 1#256 = 0#256 <;> simp [h, this, Nat.pos_iff_ne_zero.mp hn, hn]
    · rw [ite_eq_right hall]
      have : ∃ j < n, (wordFrom env.calldata (cptr0 + 32 * j)).ult rv = false := by
        apply Classical.byContradiction; intro h2; apply hall; intro j hj
        apply Classical.byContradiction; intro h3; apply h2
        exact ⟨j, hj, by simpa [instWord] using h3⟩
      simp [this, hn]

/-- **The instances are canonical when the instance block does not reject**, for every `n ≥ 1`
    (round 3's `excerpt_instances_below_r`, which unrolled the 19 iterations in 152 s, is the case
    `n = 19`, `cptr0 = 0x1ee4`). -/
theorem instances_below_r (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (s rv b : U256)
    (n cptr0 t0 : Nat)
    (hF : C.F.lookup "common_word" = some ⟨["buf_len", "word"], ["ret"], cwYul⟩)
    (hs : look V "success" = some s) (hb : look V "buf_len" = some b)
    (hr : look V "r" = some rv) (hc : cptr0 + 32 * n < 2 ^ 256)
    (h : (instBlockP n cptr0 t0).sem C env ω V σ ≠ .reject) :
    ∀ j < n, (wordFrom env.calldata (cptr0 + 32 * j)).ult rv = true := by
  intro j hj
  have hn : 0 < n := by omega
  apply Classical.byContradiction
  intro hc'
  apply h
  rw [instBlockP_rejects C env ω V σ s rv b n cptr0 t0 hF hs hb hr hc]
  exact Or.inr ⟨hn, Or.inr ⟨j, hj, by simpa using hc'⟩⟩

end Midfall.Examples
