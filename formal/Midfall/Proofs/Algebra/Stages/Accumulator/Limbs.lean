import Midfall.Proofs.Algebra.Stages.Accumulator.Words
import Midfall.Reference.AccumulatorVerdict

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Limbs: the limbs of a coordinate

## Purpose
Two helpers of the contract read a coordinate from two calldata words that hold seven limbs of 56
bits: `load_acc_coord_shifted` adds the limbs up in two words, `check_acc_coord_packing` tests that
no other bit is set. This file says what they compute. Layer: algebra (SPEC §10).

## Main definitions
* `limb`, `limbs`: a limb, and the sum of the first ones, each at its place.
* `packed`: whether the first words have no bit above their limbs.
* `shV`, `pkV`: the variables of the two helpers.
* `shRound`, `pkRound`: one round of each loop.

## Main statements
* `limbs_seven`: **the seven limbs are the number `a + 2^224 b`**, when no other bit is set.
* `shifted_sem`: **`load_acc_coord_shifted` leaves the sum of the limbs** in `hi`, `lo`.
* `packing_sem`: **`check_acc_coord_packing` says whether `a < 2^224` and `b < 2^168`.**

## Proof strategy
The invariant of the first loop is `hi · 2^256 + lo = limbs a b j`. A round adds one limb. Below bit
256 only `lo` changes (`lo_step`). Limb 4 starts at bit 224, so its low 32 bits go to `lo` and the
other 24 to `hi`; the limbs 5 and 6 go to `hi` (`hi_step`, `lo_keep`). The second loop has two
rounds and each is computed. Both loops go through `forN_sem` (`Lagrange/Loops.lean`).

## Assumptions
None.

## Not covered
The comparison with the modulus: `Coord.lean`.

## References
Template `templates/partials/verifier/AccumulatorHelpers.yul`; `Midfall/Ir/Blocks/Accumulator.lean`
(`accShiftedPF`, `accPackingPF`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Acc

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages

/-! ### The limbs of a coordinate -/

/-- Limb `j` of a coordinate given by the two words `a`, `b`: 56 bits, four to a word. -/
def limb (a b j : ℕ) : ℕ := (if j < 4 then a else b) / 2 ^ (j % 4 * 56) % 2 ^ 56

/-- The sum of the first `j` limbs, each at its place. -/
def limbs (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => limbs a b j + limb a b j * 2 ^ (j * 56)

/-- A limb has 56 bits. -/
theorem limb_lt (a b j : ℕ) : limb a b j < 2 ^ 56 := Nat.mod_lt _ (by decide)

/-- The first `j` limbs have `56 j` bits. -/
theorem limbs_lt (a b : ℕ) : ∀ j, limbs a b j < 2 ^ (j * 56)
  | 0 => Nat.zero_lt_one
  | j + 1 => by
      have h1 := limbs_lt a b j
      have h2 := limb_lt a b j
      have h3 : limb a b j * 2 ^ (j * 56) + 2 ^ (j * 56) ≤ 2 ^ 56 * 2 ^ (j * 56) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
      rw [show (j + 1) * 56 = 56 + j * 56 by omega, Nat.pow_add, limbs]
      omega

/-- **The seven limbs are the number `a + 2^224 b`**, if no word has a bit above its limbs. -/
theorem limbs_seven {a b : ℕ} (ha : a < 2 ^ 224) (hb : b < 2 ^ 168) :
    limbs a b 7 = a + 2 ^ 224 * b := by
  simp only [limbs, limb, Nat.reduceLT, ite_true, ite_false, Nat.reduceMod, Nat.reduceMul,
    Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add]
  omega

/-- **One round on the low word**, for a limb below bit 256. -/
theorem lo_step (a b j : ℕ) :
    Op2.eval .add (BitVec.ofNat 256 (limbs a b j % 2 ^ 256))
        (BitVec.ofNat 256 (limb a b j * 2 ^ (j * 56))) =
      BitVec.ofNat 256 (limbs a b (j + 1) % 2 ^ 256) := by
  rw [eval_add, ← ofNat_mod, Nat.mod_add_mod, ofNat_mod, ofNat_mod]; rfl

set_option exponentiation.threshold 512 in
/-- **One round on the high word.** Limb 4 crosses bit 256: its upper 24 bits go to the high word.
    The limbs after it belong to the high word. -/
theorem hi_step (a b j : ℕ) (hj : j < 7) :
    BitVec.ofNat 256 (limbs a b (j + 1) / 2 ^ 256) =
      if j < 4 then BitVec.ofNat 256 (limbs a b j / 2 ^ 256)
      else if j = 4 then Op2.eval .add (BitVec.ofNat 256 (limbs a b j / 2 ^ 256))
        (BitVec.ofNat 256 (limb a b j / 2 ^ (256 - j * 56)))
      else Op2.eval .add (BitVec.ofNat 256 (limbs a b j / 2 ^ 256))
        (BitVec.ofNat 256 (limb a b j * 2 ^ (j * 56 - 256))) := by
  have h1 := limbs_lt a b j
  have h2 := limb_lt a b j
  have h3 : limbs a b (j + 1) = limbs a b j + limb a b j * 2 ^ (j * 56) := rfl
  simp only [eval_add]
  rw [h3]
  clear h3
  generalize limbs a b j = S at *
  generalize limb a b j = L at *
  interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceLT, Nat.reduceSub, Nat.reducePow,
    Nat.reduceEqDiff, ite_true, ite_false] at * <;> congr 1 <;> omega

set_option exponentiation.threshold 512 in
/-- The limbs after limb 4 do not touch the low word. -/
theorem lo_keep (a b j : ℕ) (h : 4 < j) (hj : j < 7) :
    limbs a b (j + 1) % 2 ^ 256 = limbs a b j % 2 ^ 256 := by
  rw [limbs]
  generalize limbs a b j = S
  generalize limb a b j = L
  interval_cases j <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega

/-! ### The sum of the limbs, as the code computes it -/

/-- Straight-line code with branches: `line`, and the scopes of the branches. -/
macro "lineB" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| line [blockRes_next, restoreV, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.sub_self, List.drop_zero, $ts,*])

/-- The variables of `load_acc_coord_shifted` after `j` rounds, for the words `a`, `b` at byte `s`:
    `hi · 2^256 + lo` is the sum of the first `j` limbs. -/
def shV (s a b j : ℕ) : Vars :=
  [("mask", BitVec.ofNat 256 (2 ^ 56 - 1)), ("src", BitVec.ofNat 256 s),
    ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7), ("base", BitVec.ofNat 256 (2 ^ 56)),
    ("limbs_per_word", BitVec.ofNat 256 4), ("hi", BitVec.ofNat 256 (limbs a b j / 2 ^ 256)),
    ("lo", BitVec.ofNat 256 (limbs a b j % 2 ^ 256))]

/-- One round of `load_acc_coord_shifted`, without its comments: read the packed word, take the limb
    out, and add it to the low word, to the high word, or to both. -/
def shRound : List ACode :=
  [.letE "packed" (.cd (.op2 .add (av "src")
      (.op2 .mul (.op2 .div (av "i") (av "limbs_per_word")) (al 0x20)))),
    .letE "limb" (.op2 .and (.op2 .shr (.op2 .mul (.op2 .mod (av "i") (av "limbs_per_word"))
      (av "bits")) (av "packed")) (av "mask")),
    .letE "shift" (.op2 .mul (av "i") (av "bits")),
    .ifNZ (.op2 .lt (av "shift") (al 256))
      [.assign "lo" (.op2 .add (av "lo") (.op2 .shl (av "shift") (av "limb"))),
        .ifNZ (.op2 .gt (.op2 .add (av "shift") (av "bits")) (al 256))
          [.assign "hi" (.op2 .add (av "hi")
            (.op2 .shr (.op2 .sub (al 256) (av "shift")) (av "limb")))]],
    .ifNZ (.op1 .iszero (.op2 .lt (av "shift") (al 256)))
      [.assign "hi" (.op2 .add (av "hi")
        (.op2 .shl (.op2 .sub (av "shift") (al 256)) (av "limb")))]]

/-- The body of `load_acc_coord_shifted`: the mask and the loop. -/
theorem shifted_code (kind : AccKind) : toACodeL (accShiftedPF kind 7).body =
    [.letE "mask" (.op2 .sub (av "base") (al 1)), .forN 7 [.letE "i" (al 0)]
      (.op2 .lt (av "i") (av "n")) (fun _ => [.assign "i" (.op2 .add (av "i") (al 1))])
      fun _ => shRound] := rfl

/-- The word that holds limb `j` is a word. -/
theorem limb_word {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (j : ℕ) :
    (if j < 4 then a else b) < 2 ^ 256 := by split <;> assumption

/-- **One round of `load_acc_coord_shifted`** takes the sum of `j` limbs to the sum of `j + 1`.

    `a` and `b` are the two calldata words at byte `s`. The three cases are a limb below bit 256,
    limb 4 across it, and a limb above it. Used by `shifted_sem`. -/
theorem shifted_round (C : Ctx) (env : ExecEnv) (ω : Oracle) (σ : Store)
    (s a b j : ℕ) (hj : j < 7) (hs : s + 64 < 2 ^ 256) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hwa : wordFrom env.calldata s = BitVec.ofNat 256 a)
    (hwb : wordFrom env.calldata (s + 32) = BitVec.ofNat 256 b) :
    semL C env ω shRound (("i", BitVec.ofNat 256 j) :: shV s a b j) σ =
      .next (("shift", BitVec.ofNat 256 (j * 56)) :: ("limb", BitVec.ofNat 256 (limb a b j)) ::
        ("packed", BitVec.ofNat 256 (if j < 4 then a else b)) ::
        ("i", BitVec.ofNat 256 j) :: shV s a b (j + 1)) σ := by
  have hw := limb_word ha hb j
  have hl := limb_lt a b j
  have e1 := eval_div (a := j) (b := 4) (by omega) (by decide) (by decide)
  have e2 := eval_mod (a := j) (b := 4) (by omega) (by decide) (by decide)
  have e3 : wordFrom env.calldata (BitVec.ofNat 256 (s + j / 4 * 0x20)).toNat =
      BitVec.ofNat 256 (if j < 4 then a else b) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : j < 4
    · rw [ite_eq_left h, show s + j / 4 * 0x20 = s by omega, hwa]
    · rw [ite_eq_right h, show s + j / 4 * 0x20 = s + 32 by omega, hwb]
  have e4 := eval_shr (s := j % 4 * 56) (by omega) hw
  have e5 := eval_mask (k := 56) (a := (if j < 4 then a else b) / 2 ^ (j % 4 * 56))
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw) (by decide)
  have e6 := eval_lt (a := j * 56) (b := 256) (by omega) (by decide)
  have e7 := eval_gt (a := j * 56 + 56) (b := 256) (by omega) (by decide)
  have e8 := eval_shl (s := j * 56) (by omega) (limb a b j)
  have hh := hi_step a b j hj
  have hlo := lo_step a b j
  have e9 : ∀ (p : Prop) [Decidable p], (b2w (decide p) ≠ 0) ↔ p := fun p _ => by
    rw [b2w_decide]; split <;> simp_all
  have e10 : ∀ (p : Prop) [Decidable p], (b2w (!decide p) ≠ 0) ↔ ¬ p := fun p _ => by
    rw [← decide_not, e9]
  have e5' : (if j < 4 then a else b) / 2 ^ (j % 4 * 56) % 2 ^ 56 = limb a b j := rfl
  simp only [shRound, shV]
  rcases Nat.lt_trichotomy j 4 with h | h | h
  · rw [ite_eq_left h] at hh
    lineB [eval_mul, eval_add, e1, e2, e3, e4, e5, e5', e6, e7, e8, hlo, e9, e10, iszero_b2w,
      show j * 56 < 256 by omega, show ¬ 256 < j * 56 + 56 by omega, not_true_eq_false, hh]
  · rw [ite_eq_right (by omega), ite_eq_left h] at hh
    have e11 := eval_sub (a := 256) (b := j * 56) (by omega)
    have e12 := eval_shr (s := 256 - j * 56) (a := limb a b j) (by omega)
      (Nat.lt_trans hl (by decide))
    lineB [eval_mul, eval_add, e1, e2, e3, e4, e5, e5', e6, e7, e8, hlo, e9, e10, iszero_b2w, e11,
      e12, show j * 56 < 256 by omega, show 256 < j * 56 + 56 by omega, not_true_eq_false, hh]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hh
    have e11 := eval_sub (a := j * 56) (b := 256) (by omega)
    have e12 := eval_shl (s := j * 56 - 256) (by omega) (limb a b j)
    have e13 := lo_keep a b j h hj
    lineB [eval_mul, eval_add, e1, e2, e3, e4, e5, e5', e6, e11, e12, e9, e10, iszero_b2w,
      show ¬ j * 56 < 256 by omega, not_false_iff, hh, e13]

/-- **`load_acc_coord_shifted`** leaves the sum of the seven limbs in `hi`, `lo`. -/
theorem shifted_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (kind : AccKind) (σ : Store)
    (s a b : ℕ) (hs : s + 64 < 2 ^ 256) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hwa : wordFrom env.calldata s = BitVec.ofNat 256 a)
    (hwb : wordFrom env.calldata (s + 32) = BitVec.ofNat 256 b) :
    semL C env ω (toACodeL (accShiftedPF kind 7).body) [("src", BitVec.ofNat 256 s),
      ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
      ("base", BitVec.ofNat 256 (2 ^ 56)), ("limbs_per_word", BitVec.ofNat 256 4), ("hi", 0),
      ("lo", 0)] σ = .next (shV s a b 7) σ := by
  have hloop := forN_sem (C := C) (env := env) (ω := ω) (n := 7)
    (init := [.letE "i" (al 0)]) (c := .op2 .lt (av "i") (av "n"))
    (post := fun _ => [.assign "i" (.op2 .add (av "i") (al 1))]) (body := fun _ => shRound)
    (V := shV s a b 0) (σ := σ) (fun j => ("i", BitVec.ofNat 256 j) :: shV s a b j)
    (fun j => ("shift", BitVec.ofNat 256 (j * 56)) :: ("limb", BitVec.ofNat 256 (limb a b j)) ::
      ("packed", BitVec.ofNat 256 (if j < 4 then a else b)) ::
      ("i", BitVec.ofNat 256 j) :: shV s a b (j + 1))
    (fun j => ("i", BitVec.ofNat 256 j) :: shV s a b (j + 1))
    (fun j => ("i", BitVec.ofNat 256 (j + 1)) :: shV s a b (j + 1)) (fun _ => σ) rfl
    (fun j hj => shifted_round C env ω σ s a b j hj hs ha hb hwa hwb) (fun _ _ => rfl)
    (fun j _ => by line [eval_add]) (fun _ _ => rfl)
  rw [shifted_code]
  refine (semL_cons_next (V' := shV s a b 0) (σ' := σ) _ ?_).trans ((semL_single _ _ _).trans hloop)
  simp only [shV, limbs, Nat.zero_div, Nat.zero_mod]
  line [show Op2.eval .sub (BitVec.ofNat 256 (2 ^ 56)) (BitVec.ofNat 256 1) =
    BitVec.ofNat 256 (2 ^ 56 - 1) from eval_sub (by decide)]
  rfl

/-! ### The unused bits -/

/-- Whether the first `j` words of a coordinate have no bit above their limbs. -/
def packed (a b j : ℕ) : Bool :=
  (decide (j = 0) || decide (a < 2 ^ 224)) && (decide (j ≤ 1) || decide (b < 2 ^ 168))

/-- The variables of `check_acc_coord_packing` before the loop, with the result `ok`. -/
def pkV (s : ℕ) (ok : Bool) : Vars :=
  [("coord_words", BitVec.ofNat 256 2), ("src", BitVec.ofNat 256 s), ("bits", BitVec.ofNat 256 56),
    ("n", BitVec.ofNat 256 7), ("limbs_per_word", BitVec.ofNat 256 4), ("ok", b2w ok)]

/-- One round of `check_acc_coord_packing`, without its comments. -/
def pkRound : List ACode :=
  [.letE "remaining" (.op2 .sub (av "n") (.op2 .mul (av "word_idx") (av "limbs_per_word"))),
    .letE "limbs_in_word" (av "limbs_per_word"),
    .ifNZ (.op2 .lt (av "remaining") (av "limbs_per_word"))
      [.assign "limbs_in_word" (av "remaining")],
    .letE "used_bits" (.op2 .mul (av "limbs_in_word") (av "bits")),
    .ifNZ (.op2 .lt (av "used_bits") (al 256))
      [.assign "ok" (.op2 .and (av "ok") (.op2 .lt
        (.cd (.op2 .add (av "src") (.op2 .mul (av "word_idx") (al 0x20))))
        (.op2 .shl (av "used_bits") (al 1))))]]

/-- The body of `check_acc_coord_packing`: two lines and the loop over the two words. -/
theorem packing_code : toACodeL (accPackingPF 2).body =
    [.assign "ok" (al 1), .letE "coord_words" (.op2 .div (.op2 .add (av "n")
      (.op2 .sub (av "limbs_per_word") (al 1))) (av "limbs_per_word"))] ++
    [.forN 2 [.letE "word_idx" (al 0)] (.op2 .lt (av "word_idx") (av "coord_words"))
      (fun _ => [.assign "word_idx" (.op2 .add (av "word_idx") (al 1))]) fun _ => pkRound] := rfl

/-- **`check_acc_coord_packing`** says whether `a < 2^224` and `b < 2^168`. -/
theorem packing_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (σ : Store)
    (s a b : ℕ) (hs : s + 64 < 2 ^ 256) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hwa : wordFrom env.calldata s = BitVec.ofNat 256 a)
    (hwb : wordFrom env.calldata (s + 32) = BitVec.ofNat 256 b) (w : U256) :
    semL C env ω (toACodeL (accPackingPF 2).body) [("src", BitVec.ofNat 256 s),
      ("bits", BitVec.ofNat 256 56), ("n", BitVec.ofNat 256 7),
      ("limbs_per_word", BitVec.ofNat 256 4), ("ok", w)] σ = .next (pkV s (packed a b 2)) σ := by
  have hcd : ∀ j < 2, wordFrom env.calldata (BitVec.ofNat 256 (s + j * 0x20)).toNat =
      BitVec.ofNat 256 (if j = 0 then a else b) := by
    intro j hj
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hwa
    · exact hwb
  have hloop := forN_sem (C := C) (env := env) (ω := ω) (n := 2)
    (init := [.letE "word_idx" (al 0)]) (c := .op2 .lt (av "word_idx") (av "coord_words"))
    (post := fun _ => [.assign "word_idx" (.op2 .add (av "word_idx") (al 1))])
    (body := fun _ => pkRound) (V := pkV s (packed a b 0)) (σ := σ)
    (fun j => ("word_idx", BitVec.ofNat 256 j) :: pkV s (packed a b j))
    (fun j => ("used_bits", BitVec.ofNat 256 (min 4 (7 - j * 4) * 56)) ::
      ("limbs_in_word", BitVec.ofNat 256 (min 4 (7 - j * 4))) ::
      ("remaining", BitVec.ofNat 256 (7 - j * 4)) ::
      ("word_idx", BitVec.ofNat 256 j) :: pkV s (packed a b (j + 1)))
    (fun j => ("word_idx", BitVec.ofNat 256 j) :: pkV s (packed a b (j + 1)))
    (fun j => ("word_idx", BitVec.ofNat 256 (j + 1)) :: pkV s (packed a b (j + 1))) (fun _ => σ) rfl
    (fun j hj => by
      have h1 := hcd j hj
      have h10 : ((1 : U256) = 0) = False := eq_false (by decide)
      simp only [pkRound, pkV]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have h2 : Op2.eval .and (b2w (packed a b 0)) (b2w (decide (a < 2 ^ 224))) =
            b2w (packed a b 1) := by rw [and_b2w]; simp [packed]
        have h3 := eval_lt ha (b := 2 ^ 224) (by decide)
        lineB [eval_mul, eval_add, h1, h2, h3, show Op2.eval .sub (BitVec.ofNat 256 7)
            (BitVec.ofNat 256 (0 * 4)) = BitVec.ofNat 256 (7 - 0 * 4) from rfl,
          show Op2.eval .lt (BitVec.ofNat 256 (7 - 0 * 4)) (BitVec.ofNat 256 4) = 0 from rfl,
          show Op2.eval .lt (BitVec.ofNat 256 (4 * 56)) (BitVec.ofNat 256 256) = 1 from rfl,
          show Op2.eval .shl (BitVec.ofNat 256 (4 * 56)) (BitVec.ofNat 256 1) =
            BitVec.ofNat 256 (2 ^ 224) from by decide, ne_eq, not_true_eq_false, h10,
          not_false_iff]
        rfl
      · replace h1 : wordFrom env.calldata (BitVec.ofNat 256 (s + 1 * 0x20)).toNat =
          BitVec.ofNat 256 b := h1
        have h2 : Op2.eval .and (b2w (packed a b 1)) (b2w (decide (b < 2 ^ 168))) =
            b2w (packed a b 2) := by rw [and_b2w]; simp [packed]
        have h3 := eval_lt hb (b := 2 ^ 168) (by decide)
        lineB [eval_mul, eval_add, h1, h2, h3, show Op2.eval .sub (BitVec.ofNat 256 7)
            (BitVec.ofNat 256 (1 * 4)) = BitVec.ofNat 256 (7 - 1 * 4) from rfl,
          show Op2.eval .lt (BitVec.ofNat 256 (7 - 1 * 4)) (BitVec.ofNat 256 4) = 1 from rfl,
          show Op2.eval .lt (BitVec.ofNat 256 ((7 - 1 * 4) * 56)) (BitVec.ofNat 256 256) = 1
            from rfl,
          show Op2.eval .shl (BitVec.ofNat 256 ((7 - 1 * 4) * 56)) (BitVec.ofNat 256 1) =
            BitVec.ofNat 256 (2 ^ 168) from by decide, ne_eq, not_true_eq_false, h10,
          not_false_iff]
        rfl)
    (fun _ _ => rfl) (fun j _ => by line [eval_add]) (fun _ _ => rfl)
  rw [packing_code]
  refine (semL_append_next (a := [_, _]) (V' := pkV s (packed a b 0)) (σ' := σ) _ ?_).trans
    ((semL_single _ _ _).trans hloop)
  simp only [pkV]
  line [show Op2.eval .sub (BitVec.ofNat 256 4) (BitVec.ofNat 256 1) = BitVec.ofNat 256 3 from rfl,
    eval_add, show Op2.eval .div (BitVec.ofNat 256 (7 + 3)) (BitVec.ofNat 256 4) =
      BitVec.ofNat 256 2 from rfl]
  rfl

end Midfall.Proofs.Algebra.Stages.Acc
