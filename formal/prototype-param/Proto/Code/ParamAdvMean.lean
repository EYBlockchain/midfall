import Proto.Code.MeanGen
import Proto.Code.ParamAdv

/-!
# Proto.Code.ParamAdvMean: the meaning of the advice loop, exactly, for every `n`

## Purpose
G2 of round 4, second loop. The helper `common_uncompressed_g1` rejects on four checks of the
point's calldata words, so the loop's meaning rejects iff some point fails them; otherwise the
cursors advance and both regions receive the point words.

## Main definitions
* `rangeOk`, `g1Ok cd p`: the helper's checks on the point at calldata offset `p`, written as
  the meaning computes them.
* `advF … j`, `advStore … j`: the variables and the store after `j` iterations.

## Main statements
* `g1_sem`: one helper call, exactly (a 16-way case split on the four checks).
* `adv_iter`: one iteration, exactly.
* `advLoopP_sem`: **the loop's meaning**: if every point `j < n` passes `g1Ok` then the normal
  end with `advF … n` and `advStore … n`, else reject.

## Proof strategy
`forIter_exact` of `Proto.Code.MeanGen` (the rule with rejection), with `adv_iter` as the step.

## Assumptions
`buf_len`, `proof_cptr`, `advice_walk` bound; `p0 + 128 n < 2^256`; the helper table entry.

## References
Deployed contract lines 391–411 (helper), 941–950 (loop).
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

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
instance (cd : List UInt8) (p : Nat) : Decidable (g1Ok cd p) := by unfold g1Ok rangeOk; infer_instance

/-- **One `common_uncompressed_g1` call, exactly.** -/
theorem g1_sem (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (b : U256) (p i : Nat)
    (hF : C.F.lookup "common_uncompressed_g1" = some ⟨["buf_len", "cptr"], ["ret"], g1Yul⟩)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p))
    (hp' : p + 96 < 2 ^ 256) :
    (ACode.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len", av "proof_cptr"] (g1I i)).sem
      C env V σ =
    if g1Ok env.calldata p then .next (vset V "buf_len" (b + 128#256)) (Store.setCd σ "tr" i 4 p env.calldata)
    else .reject := by
  have h0 : p < 2 ^ 256 := by omega
  have m0 : p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p :=
    Nat.mod_eq_of_lt (by omega)
  have m1 : (p + 32) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p + 32 :=
    Nat.mod_eq_of_lt (by omega)
  have m2 : (p + 64) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p + 64 :=
    Nat.mod_eq_of_lt (by omega)
  have m3 : (p + 96) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p + 96 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [ACode.sem, semL, hF, g1I, rangeI, fnEnv, look_cons, AExpr.eval, Op2.eval, Op1.eval,
    blockRes_next, blockRes_reject, hb, hp, List.map, List.zip, List.zipWith, Option.getD,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0, ite_true, ite_false, String.reduceEq]
  by_cases h1 : wordFrom env.calldata p >>> 128 = 0#256 <;>
  by_cases h2 : wordFrom env.calldata (p + 64) >>> 128 = 0#256 <;>
  by_cases h3 : rangeOk (wordFrom env.calldata p &&& BitVec.ofNat 256 mask128) (wordFrom env.calldata (p + 32)) <;>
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
  | k + 1 => Store.setCd (Store.setCd (advStore cd σ p0 t0 a0 k) "tr" (t0 + 4 * k) 4 (p0 + 128 * k) cd)
      "adv" (a0 + 4 * k) 4 (p0 + 128 * k) cd

/-- The loop's own variable `end`. -/
def advEndV (p0 n : Nat) : String × U256 := ("end", BitVec.ofNat 256 p0 + BitVec.ofNat 256 (128 * n))

/-- One iteration of the advice loop, exactly: it ends normally iff point `j` passes its checks. -/
theorem adv_iter (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (b aw : U256) (n p0 t0 a0 j : Nat)
    (hF : C.F.lookup "common_uncompressed_g1" = some ⟨["buf_len", "cptr"], ["ret"], g1Yul⟩)
    (hb : "buf_len" ∈ V.map Prod.fst) (hp : "proof_cptr" ∈ V.map Prod.fst)
    (ha : "advice_walk" ∈ V.map Prod.fst) (hc : p0 + 128 * j + 128 < 2 ^ 256) :
    iterStep (fun i W τ => blockRes W (semL C env (advBodyP t0 a0 i) W τ))
      (fun i W τ => blockRes W (semL C env ((fun _ => ([] : List ACode)) i) W τ)) j
      (advEndV p0 n :: advF V b aw p0 j) (advStore env.calldata σ p0 t0 a0 j) =
    if g1Ok env.calldata (p0 + 128 * j) then
      .next (advEndV p0 n :: advF V b aw p0 (j + 1)) (advStore env.calldata σ p0 t0 a0 (j + 1))
    else .reject := by
  have hg := g1_sem C env (advEndV p0 n :: advF V b aw p0 j) (advStore env.calldata σ p0 t0 a0 j)
    (b + BitVec.ofNat 256 (128 * j)) (p0 + 128 * j) (t0 + 4 * j) hF
    (by simp [advEndV, advF, look_cons, look_vset, vset_names, hb, ha, hp])
    (by simp [advEndV, advF, look_cons, look_vset, vset_names, hb, ha, hp]) (by omega)
  have m0 : (p0 + 128 * j) % 115792089237316195423570985008687907853269984665640564039457584007913129639936
      = p0 + 128 * j := Nat.mod_eq_of_lt (by omega)
  simp only [iterStep, semL, advBodyP]
  rw [hg]
  by_cases h : g1Ok env.calldata (p0 + 128 * j)
  · simp only [h, ite_true]
    simp [ACode.sem, semL, AExpr.eval, Op2.eval, advEndV, advF, look_cons, look_vset, vset_names, hb, ha,
      hp, vset, m0, vset_vset_vset, vset_vset_same, vset_vset4, restoreV, vset_length, advStore]
    have e1 : ∀ x : U256, x + BitVec.ofNat 256 (128 * j) + 128#256 = x + BitVec.ofNat 256 (128 * (j + 1)) := by
      intro x
      rw [show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2
    rw [e1, e1, show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.ofNat_add_ofNat]
    congr 2
  · simp [h]

open Classical in
/-- **The meaning of the advice loop, exactly, for every `n`.**

    In words: for any helper table that maps `common_uncompressed_g1` to its printed body, any
    call environment and store, and variables with `buf_len = b`, `proof_cptr = p0`,
    `advice_walk = aw`: the loop rejects iff some point `j < n` fails the helper's checks
    (`g1Ok` at calldata offset `p0 + 128 j`); otherwise it ends normally with the three cursors
    advanced by `128 n` and every other variable unchanged, and the store with the 4 words of
    point `j` copied to `tr[t0 + 4 j …]` and to `adv[a0 + 4 j …]`.

    Hypotheses: the three `look`s make the reads defined; `p0 + 128 n < 2^256` makes the
    calldata offsets the plain sums.

    What it does not say: what `g1Ok` means for the curve (it is the helper's checks, verbatim:
    the high 128 bits of each high word are zero and each coordinate is below the base-field
    modulus). -/
theorem advLoopP_sem (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (b aw : U256) (n p0 t0 a0 : Nat)
    (hF : C.F.lookup "common_uncompressed_g1" = some ⟨["buf_len", "cptr"], ["ret"], g1Yul⟩)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p0))
    (ha : look V "advice_walk" = some aw) (hc : p0 + 128 * n < 2 ^ 256) :
    (advLoopP n t0 a0).sem C env V σ =
      if ∀ j < n, g1Ok env.calldata (p0 + 128 * j) then
        .next (advF V b aw p0 n) (advStore env.calldata σ p0 t0 a0 n)
      else .reject := by
  have hb' := mem_of_look hb
  have hp' := mem_of_look hp
  have ha' := mem_of_look ha
  have hloop := forIter_exact _ (fun j => advEndV p0 n :: advF V b aw p0 j)
    (fun j => advStore env.calldata σ p0 t0 a0 j) (fun j => g1Ok env.calldata (p0 + 128 * j)) n 0
    (fun j _ hj => adv_iter C env V σ b aw n p0 t0 a0 j hF hb' hp' ha' (by omega))
  have h0 : advF V b aw p0 0 = V := by
    simp only [advF, Nat.mul_zero, BitVec.add_zero, Nat.add_zero]
    rw [vset_self _ _ _ hb]
    rw [vset_self V "advice_walk" aw ha, vset_self V "proof_cptr" _ hp]
  simp only [h0, Nat.zero_add, semL, advStore] at hloop
  have hall : (∀ j, 0 ≤ j → j < n → g1Ok env.calldata (p0 + 128 * j)) ↔ ∀ j < n, g1Ok env.calldata (p0 + 128 * j) :=
    ⟨fun h j hj => h j (Nat.zero_le _) hj, fun h j _ hj => h j hj⟩
  simp only [ACode.sem, advLoopP, semL, AExpr.eval, Op2.eval, hp, Option.getD]
  rw [show (("end", BitVec.ofNat 256 p0 + BitVec.ofNat 256 (128 * n)) :: V) = advEndV p0 n :: V from rfl]
  rw [hloop]
  by_cases h : ∀ j < n, g1Ok env.calldata (p0 + 128 * j)
  · rw [if_pos (hall.mpr h), if_pos h]
    simp [restoreV, advF, vset_length]
  · rw [if_neg (fun h' => h (hall.mp h')), if_neg h]
    rfl

end Proto.AC
