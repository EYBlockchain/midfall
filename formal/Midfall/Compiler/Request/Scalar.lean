import Midfall.Compiler.Request.Sequence

/-! The pinned field and group codecs. G1 uses the executable, canonical
128-byte EIP frame. G2fold is a PUBLIC TEST EXPONENT, stored in clear.
Only disposable, public test parameters belong in this format. Never use
private or ceremony material. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances

namespace Codec

def word : Codec Word256 :=
  fixed 32 wordToBytesBE (fun bs => some (bytesToWordBE bs))
    LoweringV2.wordToBytesBE_size (by simp [bytesToWordBE_wordToBytesBE])

private def parseScalar (bs : Bytes) : Option (Fr r) :=
  let n := bytesToNatBE bs
  if n < r then some n else none

private theorem parseScalar_write (x : Fr r) :
    parseScalar (natToBytesBE x.val 32) = some x := by
  have hx : x.val < r := ZMod.val_lt x
  have hb : x.val < 256 ^ 32 := hx.trans (by decide)
  simp only [parseScalar,bytesToNatBE_natToBytesBE,Nat.mod_eq_of_lt hb,
    ite_eq_left hx,ZMod.natCast_zmod_val]

def scalar : Codec (Fr r) :=
  fixed 32 (fun x => natToBytesBE x.val 32) parseScalar
    (fun _ => LoweringV2.natToBytesBE_size _ _) parseScalar_write

theorem noncanonical_scalar {bs : Bytes} (len : bs.size = 32) (h : r ≤ bytesToNatBE bs)
    (tail : Octets) : scalar.get (unpack bs ++ tail) = none := by
  have tk := List.take_left (l₁ := unpack bs) (l₂ := tail)
  rw [unpack_length,len] at tk
  simp [scalar,fixed,tk,len,parseScalar,not_lt.mpr h]

def g1 : Codec G₁z :=
  fixed 128 g1CodecC.toEip g1CodecC.ofEip? Backend.codec.eipWidth Backend.codec.ofEip_toEip

/-- The scalar itself, without any secrecy. Public test setups only. -/
def publicExponent : Codec G2fold :=
  scalar.map (fun q => q.toAdd) (fun s => Multiplicative.ofAdd s) (fun _ => rfl)

end Codec

#assert_axioms Codec.word [propext, Quot.sound] native []
#assert_axioms Codec.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.noncanonical_scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.g1 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.publicExponent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

