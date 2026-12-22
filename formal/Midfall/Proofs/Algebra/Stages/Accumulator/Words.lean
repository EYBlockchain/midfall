import Midfall.Proofs.Algebra.Stages.Lagrange.Pieces

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Words: words as numbers

## Purpose
The operations of the code on 256-bit words, as operations on natural numbers, and the rule for a
call of a helper. The accumulator's decoder computes with limbs, so its proofs are about numbers;
this file is the step between the two. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `eval_mul`, `eval_sub`, `eval_div`, `eval_mod`, `eval_lt`, `eval_gt`, `eval_eq`, `eval_shl`,
  `eval_shr`, `eval_mask`: each operation on the words of numbers.
* `b2w_decide`, `and_b2w`, `or_b2w`, `iszero_b2w`: truth values as words.
* `call_next`: **a call whose body ends normally** hands its results to the caller.

## Proof strategy
Each operation is one of `BitVec`; both sides have the same `toNat`. `eval_add` is in
`Lagrange/Pieces.lean`. The numbers are variables here, so no proof evaluates a large constant.

## Assumptions
None.

## Not covered
Operations modulo the field's order: `Midfall/Proofs/Algebra/Word`.

## References
`Midfall/Ir/Sem.lean` (`Op1.eval`, `Op2.eval`, `ACode.sem`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Acc

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Yul (ofNat_inj_lt)

/-! ### Operations on the words of numbers -/

/-- The word of a number modulo `2^256` is its word. -/
theorem ofNat_mod (a : ℕ) : BitVec.ofNat 256 (a % 2 ^ 256) = BitVec.ofNat 256 a := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The product of the words of two numbers is the word of the product. No bound is needed. -/
theorem eval_mul (a b : ℕ) :
    Op2.eval .mul (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [Op2.eval, Nat.mul_mod]

/-- The difference, when it is not negative. -/
theorem eval_sub {a b : ℕ} (h : b ≤ a) :
    Op2.eval .sub (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a - b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Op2.eval, Nat.add_comm, Nat.add_sub_cancel, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The quotient. The divisor is not 0: the machine gives 0 for a division by 0. -/
theorem eval_div {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : b ≠ 0) :
    Op2.eval .div (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a / b) := by
  have h0 : BitVec.ofNat 256 b ≠ 0 := fun h' => h ((ofNat_inj_lt hb (by decide)).mp h')
  apply BitVec.eq_of_toNat_eq
  simp only [Op2.eval, h0, ite_false]
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- The remainder. The divisor is not 0. -/
theorem eval_mod {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : b ≠ 0) :
    Op2.eval .mod (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a % b) := by
  have h0 : BitVec.ofNat 256 b ≠ 0 := fun h' => h ((ofNat_inj_lt hb (by decide)).mp h')
  apply BitVec.eq_of_toNat_eq
  simp only [Op2.eval, h0, ite_false]
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-- The comparison `lt` of two words is the comparison of the numbers, as 0 or 1. -/
theorem eval_lt {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Op2.eval .lt (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = b2w (decide (a < b)) := by
  simp only [Op2.eval, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The comparison `gt`. -/
theorem eval_gt {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Op2.eval .gt (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = b2w (decide (b < a)) :=
  eval_lt hb ha

/-- The test `eq` of two words is the equality of the numbers, as 0 or 1. -/
theorem eval_eq {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Op2.eval .eq (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = b2w (decide (a = b)) :=
  congrArg b2w (decide_eq_decide.mpr (ofNat_inj_lt ha hb))

/-- A shift to the left by `s` bits multiplies by `2^s`; the bits above 256 are lost. -/
theorem eval_shl {s : ℕ} (hs : s < 2 ^ 256) (a : ℕ) :
    Op2.eval .shl (BitVec.ofNat 256 s) (BitVec.ofNat 256 a) = BitVec.ofNat 256 (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 256 a <<< (BitVec.ofNat 256 s).toNat).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- A shift to the right by `s` bits divides by `2^s`. -/
theorem eval_shr {s a : ℕ} (hs : s < 2 ^ 256) (ha : a < 2 ^ 256) :
    Op2.eval .shr (BitVec.ofNat 256 s) (BitVec.ofNat 256 a) = BitVec.ofNat 256 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 256 a >>> (BitVec.ofNat 256 s).toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- `and` with the mask of the `k` low bits is the remainder modulo `2^k`. -/
theorem eval_mask {a k : ℕ} (ha : a < 2 ^ 256) (hk : k ≤ 256) :
    Op2.eval .and (BitVec.ofNat 256 a) (BitVec.ofNat 256 (2 ^ k - 1)) =
      BitVec.ofNat 256 (a % 2 ^ k) := by
  have h : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hk
  have h' : 0 < 2 ^ k := Nat.pow_pos (by decide)
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 256 a &&& BitVec.ofNat 256 (2 ^ k - 1)).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-- A truth value as a word is 0 or 1. -/
theorem b2w_decide (p : Prop) [Decidable p] :
    b2w (decide p) = if p then 1 else 0 := by
  by_cases h : p
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- `and` of two truth values. -/
theorem and_b2w (a b : Bool) : Op2.eval .and (b2w a) (b2w b) = b2w (a && b) := by
  cases a <;> cases b <;> decide

/-- `or` of two truth values. -/
theorem or_b2w (a b : Bool) : Op2.eval .or (b2w a) (b2w b) = b2w (a || b) := by
  cases a <;> cases b <;> decide

/-- `iszero` of a truth value is its negation. -/
theorem iszero_b2w (a : Bool) : Op1.eval .iszero (b2w a) = b2w (!a) := by
  cases a <;> decide

/-! ### A call of a helper -/

/-- **A call whose body ends normally** gives the results of the helper to the caller.

    In words: the table of functions has the helper `f` with the parameters and results `sg`. Run
    with the arguments, its body ends with the variables `D ++ Ve`, where `Ve` is as long as the
    list at the start: `D` are the body's own variables. Then the call ends normally with the same
    store, and the names `xs` get the values that `Ve` has for the results: as new variables for a
    `let` (`d`), as new values otherwise.

    It does not say that `Ve` has a value for each result; a missing one counts as 0. Used by every
    call of this folder. -/
theorem call_next {C : Ctx} {env : ExecEnv} {ω : Oracle} {d : Bool} {xs : List String} {f : String}
    {args : List AExpr} {B : List ACode} {V : Vars} {σ : Store} {sg : FnSig}
    (hF : C.F.lookup f = some sg) {D Ve : Vars} {σ' : Store}
    (hB : semL C env ω B (fnEnv sg (args.map (AExpr.eval env V σ))) σ = .next (D ++ Ve) σ')
    (hl : Ve.length = (fnEnv sg (args.map (AExpr.eval env V σ))).length) :
    (ACode.call d xs f args B).sem C env ω V σ =
      .next (if d then xs.zip (sg.rets.map fun x => (look Ve x).getD 0) ++ V
        else vsetMany V xs (sg.rets.map fun x => (look Ve x).getD 0)) σ' := by
  rw [ACode.sem, hF]
  dsimp only
  rw [hB, blockRes, restoreV_own _ _ _ hl]

end Midfall.Proofs.Algebra.Stages.Acc
