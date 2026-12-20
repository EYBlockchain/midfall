import Midfall.Compiler.Request.Key

/-! Version 1 of the canonical input for `Release.Pinned`.

**Disposable public test setups only.** This file *reveals* the exponent of
the G2 test point. Never serialize private or ceremony material through it.

* Header is `magic` below, followed by version byte 01.
* Records and pairs concatenate their fields in Lean declaration order.
  This includes every VK, domain and constraint-system field.
* Naturals are shortest unsigned LEB128. Signed numbers use zigzag first.
  Booleans and options use 00/01. Arrays and lists begin with element counts.
  Strings begin with their UTF-8 byte count.
* Rotation tags 00 through 03 denote cur, next, prev and value. Column kind
  tags 00 through 02 denote advice, fixed and instance.
* Expressions begin with a byte count. In that frame each node carries one
  tag, 00 through 09 in declaration order, then fields in preorder.
* Field elements and words occupy 32 bytes big-endian. Field values must be
  below the scalar modulus. G1 uses the 128-byte EIP representation.
  The G2 exponent is a scalar. Nothing in this format protects its value.

A successful decode certifies exact reproduction of these bytes by a unique
typed request. Compiler admissibility is checked separately. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

def magic : Bytes := "MIDFALL PUBLIC TEST ONLY - G2 EXPONENT IN CLEAR\n".toUTF8

def version : UInt8 := 1

def format : Codec Release.Pinned.Request :=
  Codec.header (unpack magic ++ [version]) Codec.payload

/-- Produces a file containing the public G2 test exponent in clear. Never
use with private or ceremony parameters. -/
def encode (q : Release.Pinned.Request) : Bytes := format.encode q

/-- Decode a complete canonical public-test request, rejecting spare bytes. -/
def decode (bs : Bytes) : Option Release.Pinned.Request := format.decode bs

variable {q u : Release.Pinned.Request} {bs tail : Bytes}

@[simp] theorem decode_encode (x : Release.Pinned.Request) :
    decode (encode x) = some x := format.decode_encode x

theorem decode_iff : decode bs = some q ↔ encode q = bs := format.decode_iff

theorem injective : Function.Injective encode := format.injective

theorem unique (h : decode bs = some q) (he : encode u = bs) : q = u :=
  injective ((decode_iff.mp h).trans he.symm)

theorem accepted_iff : (decode bs).isSome = true ↔ ∃! x, encode x = bs := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x,decode_iff.mp hx,fun y hy => (unique hx hy).symm⟩
  · rintro ⟨x,hx,_⟩
    rw [decode_iff.mpr hx]
    rfl

theorem trailing (ht : tail.size ≠ 0) : decode (encode q ++ tail) = none :=
  format.trailing ht

theorem incomplete (he : bs ++ tail = encode q) (ht : tail.size ≠ 0) :
    decode bs = none := format.truncated he ht

theorem truncated {n : Nat} (hn : n < (encode q).size) :
    decode ((encode q).extract 0 n) = none := by
  apply incomplete (q := q) (tail := (encode q).extract n (encode q).size)
  · rw [ByteArray.extract_append_extract,min_eq_left (Nat.zero_le _),
      max_eq_right hn.le,ByteArray.extract_zero_size]
  · rw [ByteArray.size_extract,min_self]
    omega

theorem written (x : Release.Pinned.Request) :
    unpack (encode x) = unpack magic ++ version :: Codec.payload.put x := by
  simp [encode,Codec.encode,format,Codec.header]

theorem wrong_magic (h : (unpack bs).take magic.size ≠ unpack magic) :
    decode bs = none := by
  cases hd : decode bs with
  | none => rfl
  | some x =>
    apply False.elim ∘ h
    rw [← decode_iff.mp hd,written]
    simpa only [unpack_length] using
      (List.take_left (l₁ := unpack magic) (l₂ := version :: Codec.payload.put x))

theorem unknown_version {v : UInt8} (hv : v ≠ version) (rest : Octets) :
    decode (pack (unpack magic ++ v :: rest)) = none := by
  cases hd : decode (pack (unpack magic ++ v :: rest)) with
  | none => rfl
  | some x =>
    have h := congrArg unpack (decode_iff.mp hd)
    rw [written,unpack_pack] at h
    exact (hv (List.cons.inj (List.append_cancel_left h)).1.symm).elim

#assert_axioms decode_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms trailing [propext, Classical.choice, Quot.sound] native []
#assert_axioms incomplete [propext, Classical.choice, Quot.sound] native []
#assert_axioms truncated [propext, Classical.choice, Quot.sound] native []
#assert_axioms written [propext, Classical.choice, Quot.sound] native []
#assert_axioms wrong_magic [propext, Classical.choice, Quot.sound] native []
#assert_axioms unknown_version [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

