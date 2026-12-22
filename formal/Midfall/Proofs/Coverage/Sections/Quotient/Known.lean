import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Coverage.Sections.Lin

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Known: values that the check knows

## Purpose
Generated code computes addresses at run time, from variables whose values the check knows: the
address of a table plus the offset of a word, or the address of a power of `y`. This file has the
rules for such expressions. Layer: coverage (SPEC §3).

## Main definitions
* `Holds K e n`: the check knows that `e` has the value `n`.

## Main statements
* `stat_add'`, `stat_mul`, `stat_sub`, `stat_shl5`: the value of an operation on known values.
* `stat_gt`: the comparison of two known values.

## Proof strategy
The values are words `BitVec.ofNat 256 n`; the ring operations commute with `BitVec.ofNat`, so no
bound is needed except for a comparison and for a difference.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
Loads and stores at known addresses: `Frame.lean`, `Perm/Rules.lean`.

## References
`AExpr.stat` in `Midfall/Ir/Check.lean`; SPEC §7.1.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-- **The check knows that the expression `e` has the value `n`.** -/
abbrev Holds (K : List (String × U256)) (e : AExpr) (n : Nat) : Prop :=
  e.stat K = some (BitVec.ofNat 256 n)

section
variable {K : List (String × U256)} {a b : AExpr} {x y : Nat}

/-- A sum of known values. -/
theorem stat_add' (ha : Holds K a x) (hb : Holds K b y) : Holds K (.op2 .add a b) (x + y) := by
  simp only [Holds, AExpr.stat] at ha hb ⊢
  rw [ha, hb]; simp only [Op2.eval, BitVec.ofNat_add]

/-- A product of known values. -/
theorem stat_mul (ha : Holds K a x) (hb : Holds K b y) : Holds K (.op2 .mul a b) (x * y) := by
  simp only [Holds, AExpr.stat] at ha hb ⊢
  rw [ha, hb]; simp only [Op2.eval, BitVec.ofNat_mul]

/-- A difference of known values that is not negative. -/
theorem stat_sub (ha : Holds K a x) (hb : Holds K b y) (hxy : y ≤ x) :
    Holds K (.op2 .sub a b) (x - y) := by
  simp only [Holds, AExpr.stat] at ha hb ⊢
  rw [ha, hb]; simp only [Op2.eval, Option.some.injEq]
  have : BitVec.ofNat 256 x = BitVec.ofNat 256 (x - y) + BitVec.ofNat 256 y := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hxy]
  rw [this, BitVec.add_sub_cancel]

/-- A shift by 5 of a known value: the offset of a word. -/
theorem stat_shl5 (hb : Holds K b y) : Holds K (.op2 .shl (.lit 5) b) (32 * y) := by
  simp only [Holds, AExpr.stat] at hb ⊢
  rw [hb]; simp only [Op2.eval, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  norm_num
  rw [Nat.mul_comm 32 y]

/-- A number. -/
theorem stat_lit (n : Nat) : Holds K (.lit n) n := rfl

/-- The comparison `gt` of known values below `2^256`. -/
theorem stat_gt (ha : Holds K a x) (hb : Holds K b y) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (AExpr.op2 .gt a b).stat K = some (b2w (decide (y < x))) := by
  have := stat_lt hb ha hy hx
  simp only [Holds, AExpr.stat] at ha hb this ⊢
  rw [ha, hb] at this ⊢; exact this

end

/-- A name with a known value. -/
theorem stat_var {K : List (String × U256)} {x : String} {n : Nat}
    (h : look K x = some (BitVec.ofNat 256 n)) : Holds K (.var x) n := h

end Midfall.Proofs.Coverage.Qvm
