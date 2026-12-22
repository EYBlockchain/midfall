import Proto.Code.Excerpt

/-!
# Proto.Code.Meaning: a fact about the excerpt's meaning

## Purpose
A first statement about what the excerpt means (not about how its Yul runs): if the meaning of
lines 917–1009 does not reject, every one of the 19 public-input words read from calldata is
below `r`. With `excerpt_sound`, this is a fact about every run of the deployed code.

This module is NOT imported by `Proto` (the default build): its proof unrolls the meaning by
`simp` and takes about 150 s (elaboration and kernel). Build it with
`lake build Proto.Code.Meaning`.

## Main definitions
None.

## Main statements
* `excerpt_instances_below_r`.

## Proof strategy
Brute force: `simp` unfolds `semL` on the excerpt with symbolic calldata, `success` and `r`
(19 + 15 iterations, the helper instances inlined), which leaves a hypothesis whose only
rejection test on the instance path is `iszero(success)` with `success` the `and` of `s` and the
19 comparisons. For each `j`, assuming comparison `j` false makes that `and` zero, so the meaning
rejects: contradiction.

## Assumptions
None.

## References
Deployed contract lines 950–964.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- `b2w false` is the zero word. -/
theorem b2w_false' : b2w false = 0 := rfl
/-- `b2w true` is the word one. -/
theorem b2w_true' : b2w true = 1 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The instances are canonical when the excerpt does not reject.** For any calldata, any
    store, any precompile oracle (the excerpt makes no call), `r = rv` and any incoming
    `success = s`: if the meaning of the excerpt is not a
    rejection, then each of the 19 words at `INSTANCE_CPTR + 32 j` is below `rv`.

    Does not say: anything when the meaning rejects (any word may then be out of range), or that
    `rv` is the field modulus (the invariant at the start fixes `r = FR_MODULUS`). -/
theorem excerpt_instances_below_r (env : ExecEnv) (ω : Oracle) (s rv : U256) (σ : Store)
    (h : semL excC env ω excIR [("success", s), ("r", rv)] σ ≠ .reject) :
    (List.range 19).all (fun j => (wordFrom env.calldata (0x1ee4 + 32 * j)).ult rv) = true := by
  -- Strategy: see the module header.
  simp only [excIR] at h
  simp [ACode.sem, semL, forIter, iterStep, blockRes, excC, excF, List.lookup, instBody, cwI, tiI, look_cons, AExpr.eval, Op2.eval, Op1.eval, fnEnv, vsetMany, vset, restoreV] at h
  rw [show List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' constructor
  all_goals
    apply Classical.byContradiction
    intro hc
    simp only [Nat.reduceMul, Nat.reduceAdd, Bool.not_eq_true] at hc
    simp [hc, b2w_false', b2w_true', BitVec.and_zero, BitVec.zero_and] at h

end Proto.AC
