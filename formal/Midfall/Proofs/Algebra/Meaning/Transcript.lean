import Midfall.Ir.Blocks.Transcript
import Midfall.Ir.Check
import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Algebra.Word.ModR

/-!
# Midfall.Proofs.Algebra.Meaning.Transcript: the meaning of the transcript family

## Purpose
The meanings (SPEC §5.6) of the transcript family's blocks (`Midfall.Ir.Blocks.Transcript`),
exactly, as functions of the variables and the store before: the advice loop, for every number of
points, and the squeeze call site (the advice loop as the G1 read loop at `advice_walk` over
`adv`, the squeeze into a named challenge constant). Each is stated for any context whose helper
table has the helper's printed entry, so a composition uses it unchanged (PLAN §3, decision 44).
Layer: algebra (SPEC §3, §11).

## Main definitions
* `rangeOk`, `g1Ok cd p`: `common_uncompressed_g1`'s checks on the point at calldata offset `p`,
  written as the meaning computes them.
* `advF … j`, `advStore … j`, `advEndV`: the variables and the store after `j` iterations of the
  advice loop, and the loop's own bound.
* `sqHash`, `sqStore`: the squeezed hash and the store after the squeeze.

## Main statements
* `g1_sem`: one helper call, exactly (a 16-way case split on the four checks).
* `adv_iter`: one iteration of the advice loop, exactly.
* `advLoopP_sem`: **the advice loop's meaning**: if every point `j < n` passes `g1Ok`, the normal
  end with `advF … n` and `advStore … n`, else reject.
* `sq_sem`: **the squeeze call site's meaning**.

## Proof strategy
The advice loop by the cursor-loop meaning rule `forCursor_sem` with `adv_iter` as the step; the
helper call by unfolding and a case split on its four checks. The squeeze by unfolding. Neither
block makes a precompile call, so the oracle `ω` plays no part.

## Assumptions
The variables read are bound; `p0 + 128 n < 2^256`; the helper table entries.

## References
SPEC §5.6, §18.4; deployed contract lines 391–411 (`common_uncompressed_g1`), 992–1004 (an advice
loop), 1210 (a squeeze). Moved from the former `Midfall.Examples.ParamAdvMean` and the slice
(SPEC §18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-! ### The advice loop -/

/-- The range check of one coordinate passes, as the meaning computes it. -/
def rangeOk (hi lo : U256) : Prop :=
  b2w (decide (b2w (BitVec.ult hi (BitVec.ofNat 256 bPHi)) = 0#256) &&
    decide (b2w (decide (hi = BitVec.ofNat 256 bPHi)) &&&
      b2w (decide (b2w ((BitVec.ofNat 256 bPLo).ult lo) = 0#256)) = 0#256)) = 0#256

/-- The point at calldata offset `p` passes `common_uncompressed_g1`'s four checks. -/
def g1Ok (cd : List UInt8) (p : Nat) : Prop :=
  wordFrom cd p >>> 128 = 0#256 ∧ wordFrom cd (p + 64) >>> 128 = 0#256 ∧
  rangeOk (wordFrom cd p &&& BitVec.ofNat 256 mask128) (wordFrom cd (p + 32)) ∧
  rangeOk (wordFrom cd (p + 64) &&& BitVec.ofNat 256 mask128) (wordFrom cd (p + 96))

/-- `g1Ok` is decidable (each conjunct is an equation of words). -/
instance (cd : List UInt8) (p : Nat) : Decidable (g1Ok cd p) := by
  unfold g1Ok rangeOk; infer_instance

/-- **One `common_uncompressed_g1` call, exactly**: it rejects unless the point at calldata offset
    `p` passes the helper's checks (`g1Ok`); then `buf_len` advances by 128 and the point's four
    words are copied to `tr[i …]`. Used by `adv_iter`. -/
theorem g1_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b : U256)
    (p i : Nat)
    (hF : C.F.lookup "common_uncompressed_g1" = some g1Sig.2)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p))
    (hp' : p + 96 < 2 ^ 256) :
    (ACode.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len",
        av "proof_cptr"] (g1I i)).sem
      C env ω V σ =
    if g1Ok env.calldata p then .next (vset V "buf_len" (b + 128#256)) (Store.setCd σ "tr" i 4 p
        env.calldata)
    else .reject := by
  -- Strategy: (1) unfold the call: arguments, the helper body, the scope exit;
  -- (2) the four range checks become four `if`s on calldata words: split on each (16 cases);
  -- (3) each case evaluates by `simp` to a rejection or to the normal end with the writes.
  have h0 : p < 2 ^ 256 := by omega
  have m0 : p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      p :=
    Nat.mod_eq_of_lt (by omega)
  have m1 : (p + 32) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 = p + 32 :=
    Nat.mod_eq_of_lt (by omega)
  have m2 : (p + 64) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 = p + 64 :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : (p + 96) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 = p + 96 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [ACode.sem, semL, hF, g1I, rangeI, fnEnv, look_cons, AExpr.eval, Op2.eval, Op1.eval,
    blockRes_reject, hb, hp, List.map, List.zip, List.zipWith, Option.getD,
    BitVec.toNat_ofNat, ite_true, ite_false, String.reduceEq, PFn.sig, g1PF]
  by_cases h1 : wordFrom env.calldata p >>> 128 = 0#256 <;>
  by_cases h2 : wordFrom env.calldata (p + 64) >>> 128 = 0#256 <;>
  by_cases h3 : rangeOk (wordFrom env.calldata p &&& BitVec.ofNat 256 mask128) (wordFrom
      env.calldata (p + 32)) <;>
  by_cases h4 : rangeOk (wordFrom env.calldata (p + 64) &&& BitVec.ofNat 256 mask128)
    (wordFrom env.calldata (p + 96)) <;>
  simp only [rangeOk] at h3 h4 <;>
  simp [g1Ok, rangeOk, h1, h2, h3, h4, m0, m1, m2, m3, vsetMany, restoreV, vset, look_cons]
/-- The variables after `j` iterations of the advice loop (outside the loop's own `end`). -/
def advF (V : Vars) (b aw : U256) (p0 j : Nat) : Vars :=
  vset (vset (vset V "buf_len" (b + BitVec.ofNat 256 (128 * j))) "advice_walk"
    (aw + BitVec.ofNat 256 (128 * j))) "proof_cptr" (BitVec.ofNat 256 (p0 + 128 * j))

/-- The store after `j` iterations of the advice loop: point `k < j` copied to `tr[t0+4k …]` and
    to `adv[a0+4k …]`. -/
def advStore (cd : List UInt8) (σ : Store) (p0 t0 a0 : Nat) : Nat → Store
  | 0 => σ
  | k + 1 => Store.setCd (Store.setCd (advStore cd σ p0 t0 a0 k) "tr" (t0 + 4 * k) 4
      (p0 + 128 * k) cd) "adv" (a0 + 4 * k) 4 (p0 + 128 * k) cd

/-- The loop's own variable `end`. -/
def advEndV (p0 n : Nat) : String × U256 := ("end",
    BitVec.ofNat 256 p0 + BitVec.ofNat 256 (128 * n))

/-- One iteration of the advice loop, exactly: it ends normally iff point `j` passes its checks.
    Used by `advLoopP_sem` as the step of `forCursor_sem`. -/
theorem adv_iter (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b aw : U256)
    (n p0 t0 a0 j : Nat)
    (hF : C.F.lookup "common_uncompressed_g1" = some g1Sig.2)
    (hb : "buf_len" ∈ V.map Prod.fst) (hp : "proof_cptr" ∈ V.map Prod.fst)
    (ha : "advice_walk" ∈ V.map Prod.fst) (hc : p0 + 128 * j + 128 < 2 ^ 256) :
    iterStep (fun i W τ => blockRes W (semL C env ω (g1BodyP "advice_walk" "adv" t0 a0 i) W τ))
      (fun i W τ => blockRes W (semL C env ω ((fun _ => ([] : List ACode)) i) W τ)) j
      (advEndV p0 n :: advF V b aw p0 j) (advStore env.calldata σ p0 t0 a0 j) =
    if g1Ok env.calldata (p0 + 128 * j) then
      .next (advEndV p0 n :: advF V b aw p0 (j + 1)) (advStore env.calldata σ p0 t0 a0 (j + 1))
    else .reject := by
  -- Strategy: (1) the helper call by `g1_sem`;
  -- (2) the `calldatacopy` and the two cursor updates by `simp` in the variable normal form.
  have hg := g1_sem C env ω (advEndV p0 n :: advF V b aw p0 j)
    (advStore env.calldata σ p0 t0 a0 j) (b + BitVec.ofNat 256 (128 * j)) (p0 + 128 * j)
    (t0 + 4 * j) hF
    (by simp [advEndV, advF, look_cons, look_vset, vset_names, hb, ha, hp])
    (by simp [advEndV, advF, look_cons, look_vset, vset_names, hp]) (by omega)
  have m0 : (p0 + 128 * j) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936
      = p0 + 128 * j := Nat.mod_eq_of_lt (by omega)
  simp only [iterStep, semL, g1BodyP]
  rw [hg]
  by_cases h : g1Ok env.calldata (p0 + 128 * j)
  · simp only [h, ite_true]
    simp [ACode.sem, AExpr.eval, Op2.eval, advEndV, advF, look_cons, look_vset, vset_names, ha,
      hp, vset, m0, vset_vset_vset, vset_vset_same, vset_vset4, restoreV, vset_length, advStore]
    have e1 : ∀ x : U256,
        x + BitVec.ofNat 256 (128 * j) + 128#256 = x + BitVec.ofNat 256 (128 * (j + 1)) := by
      intro x
      rw [show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.add_assoc,
          BitVec.ofNat_add_ofNat]
      congr 2
    rw [e1, e1, show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.ofNat_add_ofNat]
    congr 2
  · simp [h]

open Classical in
/-- **The meaning of the advice loop, exactly, for every `n`.**

    In words: for any helper table that maps `common_uncompressed_g1` to its printed entry, any
    call environment and store, and variables with `buf_len = b`, `proof_cptr = p0`,
    `advice_walk = aw`: the loop rejects iff some point `j < n` fails the helper's checks (`g1Ok`
    at calldata offset `p0 + 128 j`); otherwise it ends normally with the three cursors advanced
    by `128 n` and every other variable unchanged, and the store with the 4 words of point `j`
    copied to `tr[t0 + 4 j …]` and to `adv[a0 + 4 j …]`.

    Hypotheses: the three `look`s make the reads defined; `p0 + 128 n < 2^256` makes the calldata
    offsets the plain sums.

    What it does not say: what `g1Ok` means for the curve (it is the helper's checks, verbatim:
    the high 128 bits of each high word are zero and each coordinate is below the base-field
    modulus).

    Proof: `forCursor_sem` with `adv_iter` as the step. Used by the slice's meaning
    (`Midfall.Examples.slP_sem`). -/
theorem advLoopP_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (b aw : U256) (n p0 t0 a0 : Nat)
    (hF : C.F.lookup "common_uncompressed_g1" = some g1Sig.2)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p0))
    (ha : look V "advice_walk" = some aw) (hc : p0 + 128 * n < 2 ^ 256) :
    (g1LoopP "advice_walk" "adv" n t0 a0).sem C env ω V σ =
      if ∀ j < n, g1Ok env.calldata (p0 + 128 * j) then
        .next (advF V b aw p0 n) (advStore env.calldata σ p0 t0 a0 n)
      else .reject :=
  forCursor_sem C env ω n 128 p0 "proof_cptr" "end" (g1BodyP "advice_walk" "adv" t0 a0) V σ
    (advF V b aw p0) (advStore env.calldata σ p0 t0 a0) _ hp
    (by simp only [advF, Nat.mul_zero, BitVec.add_zero, Nat.add_zero]
        rw [vset_self _ _ _ hb, vset_self V "advice_walk" aw ha, vset_self V "proof_cptr" _ hp])
    rfl (fun j => by simp [advF, vset_length])
    (fun j hj => adv_iter C env ω V σ b aw n p0 t0 a0 j hF (mem_of_look hb) (mem_of_look hp)
      (mem_of_look ha) (by omega))

/-! ### The squeeze call site -/

/-- The squeezed hash: Keccak of the bytes of the words `tr[0 … w-1]`. -/
def sqHash (env : ExecEnv) (σ : Store) (w : Nat) : U256 :=
  env.keccakOf (Bytes.wordsBytes (fun j => σ (.mem "tr" j)) w)

/-- The store after the squeeze: the hash at `tr[0]`, the hash mod `r` at `ch[ic]`. -/
def sqStore (env : ExecEnv) (σ : Store) (w ic : Nat) : Store :=
  (σ.set (.mem "tr" 0) (sqHash env σ w)).set (.mem "ch" ic) (sqHash env σ w % rW)

/-- **The meaning of the squeeze call site**: `buf_len` becomes `TRANSCRIPT_MPTR + 32`, `tr[0]`
    the hash of the `w` absorbed words, the challenge slot `ch[ic]` that hash mod `r`.

    Hypothesis: `hF`, the helper table has `squeeze_to`'s printed entry.

    What it does not say: anything about `buf_len`'s old value (the helper ignores it beyond the
    hash's length, which is fixed by the annotation `w`; the coverage triple ties the two).

    Used by the slice's meaning (`Midfall.Examples.slP_sem`). -/
theorem sq_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (cn : String)
    (tm w ic cA : Nat) (hF : C.F.lookup "squeeze_to" = some (sqSig tm).2) :
    (sqCallPC (pn cn cA) tm w ic).toACode.sem C env ω V σ =
      .next (vset V "buf_len" (BitVec.ofNat 256 tm + 32#256)) (sqStore env σ w ic) := by
  have hr : (BitVec.ofNat 256 frMod = 0#256) = False := by decide
  simp [sqCallPC, PCode.toACode, PExpr.toAExpr, ACode.sem, semL, hF, squeezeI, fnEnv,
    AExpr.eval, Op2.eval, blockRes, restoreV, look_cons, vsetMany, vset, sqStore, sqHash, hr,
    PFn.sig, squeezePF]

end Midfall.Proofs.Algebra
