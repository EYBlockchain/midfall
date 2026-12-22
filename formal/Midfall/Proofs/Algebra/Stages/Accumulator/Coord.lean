import Midfall.Proofs.Algebra.Stages.Accumulator.Limbs
import Midfall.Proofs.Algebra.Stages.EarlyCode

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Coord: one coordinate is decoded

## Purpose
The helper `load_acc_coord` computes `accCoord`, the Reference's reader of a coordinate.
Layer: algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
* `inField`, `plusOne`: the comparison with `p - 1`, and the step from the number to the coordinate.
* `cV`: the variables of the helper. `coordTail`: its statements after the two calls.

## Main statements
* `accCoord_eq`: `accCoord` in the terms of the code.
* `coordTail_sem`: the statements after the calls compute `plusOne` and the range tests.
* `accCoord_sem`: **the call of `load_acc_coord`.**

## Proof strategy
The code has the number `T` in two words, `T / 2^256` and `T % 2^256`. It compares them with the two
words of `p - 1` (`inField_iff`), replaces `T` by `T + 1` or, at `p - 1`, by 0, and tests that the
high word is below `2^128`. That last test never fails for a coordinate below `p`
(`eipCoord_hi_lt_128`). The two calls before are `packing_sem` and `shifted_sem` (`Limbs.lean`).

## Assumptions
None.

## Not covered
That the two coordinates are a point: the multiplication checks it (`Msm.lean`).

## References
Template `templates/partials/verifier/AccumulatorHelpers.yul` (`load_acc_coord`);
`Midfall/Reference/AccumulatorVerdict.lean` (`accCoord`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc
open Midfall.Halo2 (accFpModulus)
open Midfall.Reference (accCoord)

/-! ### The number behind the two words -/

/-- `p - 1` in the two words that the contract compares with. -/
theorem accFp_split : accFpModulus = bPHi * 2 ^ 256 + bPLo + 1 := by decide

/-- Whether the number `T` is at most `p - 1`, as the contract compares it: on the two words. -/
def inField (T : ℕ) : Bool :=
  decide (T / 2 ^ 256 < bPHi) || (decide (T / 2 ^ 256 = bPHi) && !decide (bPLo < T % 2 ^ 256))

/-- The comparison on two words is the comparison of the number with `p - 1`. -/
theorem inField_iff (T : ℕ) : inField T = true ↔ T ≤ accFpModulus - 1 := by
  have h : bPLo < 2 ^ 256 := by decide
  rw [accFp_split, inField]
  generalize bPHi = H at *
  generalize bPLo = L at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro (h1 | ⟨h1, h2⟩) <;> omega
  · intro h1; omega

/-- Whether the number `T` is `p - 1`, on the two words. -/
theorem isPm1_iff (T : ℕ) :
    (decide (T / 2 ^ 256 = bPHi) && decide (T % 2 ^ 256 = bPLo)) = true ↔ T = accFpModulus - 1 := by
  have h : bPLo < 2 ^ 256 := by decide
  rw [accFp_split]
  generalize bPHi = H at *
  generalize bPLo = L at *
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The coordinate behind the number `T`: `T + 1`, or 0 for `p - 1`. -/
def plusOne (T : ℕ) : ℕ := if T = accFpModulus - 1 then 0 else T + 1

/-- **`accCoord` in the terms of the code.** -/
theorem accCoord_eq (a b : ℕ) :
    accCoord a b = if packed a b 2 && inField (limbs a b 7) then some (plusOne (limbs a b 7))
      else none := by
  have hp : 1 < accFpModulus := by decide
  have h1 : packed a b 2 = true ↔ a < 2 ^ 224 ∧ b < 2 ^ 168 := by
    simp [packed]
  rw [accCoord]
  by_cases h : a < 2 ^ 224 ∧ b < 2 ^ 168
  · rw [h1.mpr h, limbs_seven h.1 h.2, Bool.true_and]
    by_cases h2 : a + 2 ^ 224 * b ≤ accFpModulus - 1
    · rw [ite_eq_left ⟨h.1, h.2, h2⟩, ite_eq_left ((inField_iff _).mpr h2), plusOne]
      split
      · next h3 => rw [h3, Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right fun h' => h2 h'.2.2, ite_eq_right fun h' => h2 ((inField_iff _).mp h')]
  · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_right fun h' => h (h1.mp (by
      rw [Bool.and_eq_true] at h'; exact h'.1))]

/-! ### The body of the decoder -/

/-- The variables of `load_acc_coord`: the parameters and the three results. -/
def cV (s : ℕ) (ok hi lo : U256) : Vars :=
  [("src", BitVec.ofNat 256 s), ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
    ("base", BitVec.ofNat 256 (2 ^ 56)), ("limbs_per_word", BitVec.ofNat 256 4), ("ok", ok),
    ("hi", hi), ("lo", lo)]

/-- The first call hands its result to `ok`. -/
theorem coord_call1 {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store}
    (hF : C.F.lookup "check_acc_coord_packing" = some (PFn.sig (accPackingPF 2)).2)
    (s : ℕ) (ok : Bool) (h : semL C env ω (toACodeL (accPackingPF 2).body)
      [("src", BitVec.ofNat 256 s), ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
        ("limbs_per_word", BitVec.ofNat 256 4), ("ok", 0)] σ = .next (pkV s ok) σ) :
    (ACode.call false ["ok"] "check_acc_coord_packing" [av "src", av "bits", av "n",
      av "limbs_per_word"] (toACodeL (accPackingPF 2).body)).sem C env ω (cV s 0 0 0) σ =
      .next (cV s (b2w ok) 0 0) σ :=
  call_next hF (D := [("coord_words", BitVec.ofNat 256 2)]) (Ve := (pkV s ok).tail) h rfl

/-- The second call hands its two results to `hi` and `lo`. -/
theorem coord_call2 {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store} (kind : AccKind)
    (hF : C.F.lookup "load_acc_coord_shifted" = some (PFn.sig (accShiftedPF kind 7)).2)
    (s : ℕ) (ok hi lo m : U256) (h : semL C env ω (toACodeL (accShiftedPF kind 7).body)
      [("src", BitVec.ofNat 256 s), ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
        ("base", BitVec.ofNat 256 (2 ^ 56)), ("limbs_per_word", BitVec.ofNat 256 4), ("hi", 0),
        ("lo", 0)] σ = .next [("mask", m), ("src", BitVec.ofNat 256 s),
        ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
        ("base", BitVec.ofNat 256 (2 ^ 56)), ("limbs_per_word", BitVec.ofNat 256 4), ("hi", hi),
        ("lo", lo)] σ) :
    (ACode.call false ["hi", "lo"] "load_acc_coord_shifted" [av "src", av "bits", av "n", av "base",
      av "limbs_per_word"] (toACodeL (accShiftedPF kind 7).body)).sem C env ω (cV s ok 0 0) σ =
      .next (cV s ok hi lo) σ :=
  call_next hF (D := [("mask", m)]) (Ve := [("src", BitVec.ofNat 256 s),
    ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
    ("base", BitVec.ofNat 256 (2 ^ 56)), ("limbs_per_word", BitVec.ofNat 256 4), ("hi", hi),
    ("lo", lo)]) h rfl

set_option exponentiation.threshold 512 in
/-- The high word of the number has 136 bits. -/
theorem limbs_hi (a b : ℕ) : limbs a b 7 / 2 ^ 256 < 2 ^ 136 := by
  have h := limbs_lt a b 7
  rw [show 2 ^ (7 * 56) = 2 ^ 136 * 2 ^ 256 from by decide] at h
  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- The statements after the two calls: the comparison with `p - 1`, the step from `T` to `T + 1`,
    and the test of the high word. -/
def coordTail : List ACode :=
  [.assign "ok" (.op2 .and (av "ok") (.op2 .or (.op2 .lt (av "hi") (al bPHi))
      (.op2 .and (.op2 .eq (av "hi") (al bPHi)) (.op1 .iszero (.op2 .gt (av "lo") (al bPLo)))))),
    .call true ["was_p_minus_one"] "is_bls_p_minus_one" [av "hi", av "lo"]
      (toACodeL accIsPm1PF.body),
    .ifNZ (av "was_p_minus_one") [.assign "hi" (al 0), .assign "lo" (al 0)],
    .ifNZ (.op1 .iszero (av "was_p_minus_one"))
      [.letE "next_lo" (.op2 .add (av "lo") (al 1)),
        .assign "hi" (.op2 .add (av "hi") (.op2 .lt (av "next_lo") (av "lo"))),
        .assign "lo" (av "next_lo")],
    .assign "ok" (.op2 .and (av "ok") (.op2 .lt (av "hi") (.op2 .shl (al 128) (al 1))))]

/-- The body of the decoder: the two calls and `coordTail`. -/
theorem coord_code (kind : AccKind) : toACodeL (accCoordPF kind 7).body =
    .call false ["ok"] "check_acc_coord_packing" [av "src", av "bits", av "n", av "limbs_per_word"]
      (toACodeL (accPackingPF 2).body) ::
    .call false ["hi", "lo"] "load_acc_coord_shifted" [av "src", av "bits", av "n", av "base",
      av "limbs_per_word"] (toACodeL (accShiftedPF kind 7).body) :: coordTail := rfl

/-- The step from `T` to `T + 1` on the two words: the low word may wrap, then the high word gets
    the carry. -/
theorem next_hi (T : ℕ) :
    Op2.eval .add (BitVec.ofNat 256 (T / 2 ^ 256)) (Op2.eval .lt
        (BitVec.ofNat 256 (T % 2 ^ 256 + 1)) (BitVec.ofNat 256 (T % 2 ^ 256))) =
      BitVec.ofNat 256 ((T + 1) / 2 ^ 256) := by
  rw [← ofNat_mod (T % 2 ^ 256 + 1), eval_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    b2w_decide]
  split
  · rw [show (1 : U256) = BitVec.ofNat 256 1 from rfl, eval_add]; congr 1; omega
  · rw [show (0 : U256) = BitVec.ofNat 256 0 from rfl, eval_add]; congr 1; omega

/-- **The statements after the calls** turn the number `T` into the coordinate, and add the two
    range tests to `ok`. -/
theorem coordTail_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store}
    (hF : C.F.lookup "is_bls_p_minus_one" = some (PFn.sig accIsPm1PF).2)
    (s : ℕ) (pk : Bool) (T : ℕ) (hT : T / 2 ^ 256 < 2 ^ 136) :
    ∃ y : U256, semL C env ω coordTail (cV s (b2w pk) (BitVec.ofNat 256 (T / 2 ^ 256))
        (BitVec.ofNat 256 (T % 2 ^ 256))) σ =
      .next (("was_p_minus_one", y) :: cV s
        (b2w ((pk && inField T) && decide (plusOne T / 2 ^ 256 < 2 ^ 128)))
        (coordHi (plusOne T)) (coordLo (plusOne T))) σ := by
  have hL : T % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hH : T / 2 ^ 256 < 2 ^ 256 := Nat.lt_trans hT (by decide)
  have e1 := eval_lt hH (b := bPHi) (by decide)
  have e2 := eval_eq hH (b := bPHi) (by decide)
  have e3 := eval_gt hL (b := bPLo) (by decide)
  have e4 := eval_eq hL (b := bPLo) (by decide)
  have e5 : (decide (T / 2 ^ 256 < bPHi) || (decide (T / 2 ^ 256 = bPHi) &&
      !decide (bPLo < T % 2 ^ 256))) = inField T := rfl
  have hq : plusOne T / 2 ^ 256 < 2 ^ 256 := by
    rw [plusOne]; split
    · decide
    · omega
  have e6 := eval_lt hq (b := 2 ^ 128) (by decide)
  have e7 : Op2.eval .shl (BitVec.ofNat 256 128) (BitVec.ofNat 256 1) =
      BitVec.ofNat 256 (2 ^ 128) := by
    decide
  have hcall : (ACode.call true ["was_p_minus_one"] "is_bls_p_minus_one" [av "hi", av "lo"]
      (toACodeL accIsPm1PF.body)).sem C env ω (cV s (b2w (pk && inField T))
        (BitVec.ofNat 256 (T / 2 ^ 256)) (BitVec.ofNat 256 (T % 2 ^ 256))) σ =
      .next (("was_p_minus_one", b2w (decide (T = accFpModulus - 1))) ::
        cV s (b2w (pk && inField T)) (BitVec.ofNat 256 (T / 2 ^ 256))
          (BitVec.ofNat 256 (T % 2 ^ 256))) σ := by
    have e8 : (decide (T / 2 ^ 256 = bPHi) && decide (T % 2 ^ 256 = bPLo)) =
        decide (T = accFpModulus - 1) := by
      rw [Bool.eq_iff_iff, isPm1_iff, decide_eq_true_eq]
    refine (call_next hF (D := []) (Ve := [("hi", BitVec.ofNat 256 (T / 2 ^ 256)),
      ("lo", BitVec.ofNat 256 (T % 2 ^ 256)), ("yes", b2w (decide (T = accFpModulus - 1)))])
      ?_ rfl).trans rfl
    show semL C env ω [.assign "yes" (.op2 .and (.op2 .eq (av "hi") (al bPHi))
      (.op2 .eq (av "lo") (al bPLo)))] [("hi", BitVec.ofNat 256 (T / 2 ^ 256)),
        ("lo", BitVec.ofNat 256 (T % 2 ^ 256)), ("yes", 0)] σ = _
    line [e2, e4, and_b2w, e8]
    rfl
  refine ⟨b2w (decide (T = accFpModulus - 1)), ?_⟩
  have h1 : (ACode.assign "ok" (.op2 .and (av "ok") (.op2 .or (.op2 .lt (av "hi") (al bPHi))
      (.op2 .and (.op2 .eq (av "hi") (al bPHi)) (.op1 .iszero
        (.op2 .gt (av "lo") (al bPLo))))))).sem C env ω (cV s (b2w pk)
        (BitVec.ofNat 256 (T / 2 ^ 256)) (BitVec.ofNat 256 (T % 2 ^ 256))) σ =
      .next (cV s (b2w (pk && inField T)) (BitVec.ofNat 256 (T / 2 ^ 256))
        (BitVec.ofNat 256 (T % 2 ^ 256))) σ := by
    simp only [cV]
    line [e1, e2, e3, iszero_b2w, and_b2w, or_b2w, e5]
  refine (semL_cons_next _ h1).trans ((semL_cons_next _ hcall).trans ?_)
  by_cases h : T = accFpModulus - 1
  · have hp : plusOne T = 0 := ite_eq_left h
    rw [hp] at e6
    simp only [cV, decide_eq_true h, hp]
    lineB [show b2w true = 1 from rfl, show ((1 : U256) = 0) = False from eq_false (by decide),
      ne_eq, not_false_iff, not_true_eq_false, show Op1.eval .iszero (1 : U256) = 0 from rfl, e7,
      show BitVec.ofNat 256 0 = BitVec.ofNat 256 (0 / 2 ^ 256) from rfl, e6, and_b2w]
    rfl
  · have hp : plusOne T = T + 1 := ite_eq_right h
    have e9 := next_hi T
    rw [hp] at e6
    simp only [cV, decide_eq_false h, hp]
    lineB [show b2w false = 0 from rfl, show ((1 : U256) = 0) = False from eq_false (by decide),
      ne_eq, not_false_iff, not_true_eq_false, show Op1.eval .iszero (0 : U256) = 1 from rfl, e7,
      eval_add, e9, Nat.reduceSub, List.drop_succ_cons, e6, and_b2w]
    rw [coordHi, coordLo, ofNat_mod, ← ofNat_mod (T % 2 ^ 256 + 1), Nat.mod_add_mod, ofNat_mod]

/-! ### The call -/

/-- **The decoder of one coordinate computes `accCoord`.**

    In words: call `load_acc_coord` on the two calldata words `a`, `b` at byte `s`, for 7 limbs of
    56 bits, 4 in a word. It touches no memory and returns three words: `ok`, and the coordinate
    in two words. `ok` is 1 and the coordinate is `accCoord a b` if that has a value; otherwise
    `ok` is 0, and nothing is said of the two words.

    The three checks behind `ok`: no bit above the limbs (`a < 2^224`, `b < 2^168`), the number
    `v = a + 2^224 b` at most `p - 1`, and a high word below `2^128`, which follows. The value is
    `v + 1`, or 0 for `v = p - 1`.

    `hF`: the table of functions has the helpers `check_acc_coord_packing`,
    `load_acc_coord_shifted`, `is_bls_p_minus_one`, `load_acc_coord`. The decoder of a point may be
    another function, because its annotation depends on the slot. Used by `accCoord_call`. -/
theorem accCoord_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (kind : AccKind) (hF : ∀ f ∈ accDecodersPF kind 7 0, C.F.lookup f.name = some (PFn.sig f).2 ∨
      f.name = "load_acc_point")
    (o h l : String) (src eb en eB eL : AExpr) (s a b : ℕ)
    (hs : src.eval env V σ = BitVec.ofNat 256 s) (hs' : s + 64 < 2 ^ 256)
    (hb : eb.eval env V σ = 56) (hn : en.eval env V σ = 7)
    (hB : eB.eval env V σ = BitVec.ofNat 256 (2 ^ 56)) (hL : eL.eval env V σ = 4)
    (ha : a < 2 ^ 256) (hb' : b < 2 ^ 256) (hwa : wordFrom env.calldata s = BitVec.ofNat 256 a)
    (hwb : wordFrom env.calldata (s + 32) = BitVec.ofNat 256 b) :
    ∃ ok hi lo : U256,
      (ACode.call true [o, h, l] "load_acc_coord" [src, eb, en, eB, eL]
        (toACodeL (accCoordPF kind 7).body)).sem C env ω V σ =
          .next ((o, ok) :: (h, hi) :: (l, lo) :: V) σ ∧
      match accCoord a b with
      | some x => ok = 1 ∧ hi = coordHi x ∧ lo = coordLo x
      | none => ok = 0 := by
  have hf : ∀ f ∈ accDecodersPF kind 7 0, f.name ≠ "load_acc_point" →
      C.F.lookup f.name = some (PFn.sig f).2 := fun f hm hn => (hF f hm).resolve_right hn
  have f1 := hf (accShiftedPF kind 7) (by simp [accDecodersPF])
    (show "load_acc_coord_shifted" ≠ _ by decide)
  have f2 := hf accIsPm1PF (by simp [accDecodersPF]) (by decide)
  have f3 := hf (accPackingPF 2) (by simp [accDecodersPF, coordWords, limbsPerWord]) (by decide)
  have f4 := hf (accCoordPF kind 7) (by simp [accDecodersPF]) (show "load_acc_coord" ≠ _ by decide)
  -- the three pieces of the body
  have h1 := coord_call1 (env := env) (ω := ω) (σ := σ) f3 s _
    (packing_sem C env ω σ s a b hs' ha hb' hwa hwb 0)
  have h2 := coord_call2 (env := env) (ω := ω) (σ := σ) kind f1 s (b2w (packed a b 2)) _ _ _
    (shifted_sem C env ω kind σ s a b hs' ha hb' hwa hwb)
  obtain ⟨y, h3⟩ := coordTail_sem (env := env) (ω := ω) (σ := σ) f2 s (packed a b 2) (limbs a b 7)
    (limbs_hi a b)
  generalize hT : limbs a b 7 = T at h2 h3
  have harg : fnEnv (PFn.sig (accCoordPF kind 7)).2
      ([src, eb, en, eB, eL].map (AExpr.eval env V σ)) = cV s 0 0 0 := by
    simp only [List.map_cons, List.map_nil, hs, hb, hn, hB, hL]; rfl
  refine ⟨_, _, _, call_next f4 (D := [("was_p_minus_one", y)]) (Ve := cV s
    (b2w ((packed a b 2 && inField T) && decide (plusOne T / 2 ^ 256 < 2 ^ 128)))
    (coordHi (plusOne T)) (coordLo (plusOne T))) ?_ rfl, ?_⟩
  · rw [harg, coord_code]
    exact (semL_cons_next _ h1).trans ((semL_cons_next _ h2).trans h3)
  · -- the results are those of `accCoord`; the last test of the code never fails
    rw [accCoord_eq, hT]
    by_cases hg : (packed a b 2 && inField T) = true
    · have hlt : plusOne T / 2 ^ 256 < 2 ^ 128 := by
        have h5 : T ≤ accFpModulus - 1 := (inField_iff T).mp (by
          rw [Bool.and_eq_true] at hg; exact hg.2)
        have h6 : plusOne T < accFpModulus := by
          have : 0 < accFpModulus := by decide
          rw [plusOne]; split <;> omega
        exact Midfall.Halo2.eipCoord_hi_lt_128 _ h6
      rw [ite_eq_left hg, hg, decide_eq_true hlt]
      exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hg, Bool.eq_false_iff.mpr hg]
      rfl

end Midfall.Proofs.Algebra.Stages
