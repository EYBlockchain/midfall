import Midfall.Compiler.Request.Codec

/-! Unsigned LEB128 naturals and zigzag signed integers. No field has a
machine-word bound. The decoder refuses missing, truncated and padded
encodings, including a high zero digit. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

namespace Codec

private def writeNat (n : Nat) : Octets :=
  if n < 128 then [n.toUInt8]
  else (128 + n % 128).toUInt8 :: writeNat (n/128)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private def readNat (mult acc : Nat) : Octets → Option (Nat × Octets)
  | [] => none
  | b :: bs =>
    if b.toNat < 128 then
      if mult = 1 ∨ b.toNat ≠ 0 then some (acc + mult * b.toNat, bs) else none
    else readNat (mult * 128) (acc + mult * (b.toNat - 128)) bs

private theorem octet_of_lt (n : Nat) (h : n < 256) : n.toUInt8.toNat = n :=
  UInt8.toNat_ofNat_of_lt h

private theorem readNat_writeNat (n mult acc : Nat) (tail : Octets)
    (h : mult = 1 ∨ n ≠ 0) :
    readNat mult acc (writeNat n ++ tail) = some (acc + mult * n,tail) := by
  rw [writeNat]
  split
  · rename_i small
    rw [List.cons_append,List.nil_append,readNat,octet_of_lt _ (by omega),
      ite_eq_left small,ite_eq_left h]
  · rename_i big
    have hb : 128 + n % 128 < 256 := by omega
    rw [List.cons_append,readNat,octet_of_lt _ hb,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      readNat_writeNat _ _ _ _ (.inr (by omega)),Nat.add_assoc,Nat.mul_assoc,
      ← Nat.mul_add,Nat.mod_add_div]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def natural : Codec Nat where
  put := writeNat
  get := readNat 1 0
  read x tail := by simpa using readNat_writeNat x 1 0 tail (.inl rfl)

theorem natural_padding {tail : Octets} {b : UInt8} (h : 128 ≤ b.toNat) :
    natural.get (b :: 0 :: tail) = none := by
  simp [natural,readNat,not_lt.mpr h]

private def zigzag : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private def unzigzag (n : Nat) : Int :=
  if n % 2 = 0 then .ofNat (n / 2) else .negSucc (n / 2)

def integer : Codec Int :=
  natural.map zigzag unzigzag (by
    intro x
    cases x with
    | ofNat n =>
      rw [zigzag,unzigzag,ite_eq_left (by omega)]
      exact congrArg Int.ofNat (by omega)
    | negSucc n =>
      rw [zigzag,unzigzag,ite_eq_right (by omega)]
      exact congrArg Int.negSucc (by omega))

end Codec

#assert_axioms Codec.natural [propext, Quot.sound] native []
#assert_axioms Codec.natural_padding [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.integer [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Request

