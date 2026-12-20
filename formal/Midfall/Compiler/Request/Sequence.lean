import Midfall.Compiler.Request.Natural

/-! Counted arrays and UTF-8. The reader consumes entries one at a time.
It never allocates a buffer based only on an untrusted count. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

namespace Codec

variable {α : Type}

private def readList (c : Codec α) : Nat → Octets → List α → Option (List α × Octets)
  | 0,bs,acc => some (acc.reverse,bs)
  | n+1,bs,acc =>
    match c.get bs with
    | none => none
    | some (x,rest) => readList c n rest (x::acc)

private theorem readList_write (c : Codec α) (xs acc : List α) (tail : Octets) :
    readList c xs.length (xs.flatMap c.put ++ tail) acc =
      some (acc.reverse ++ xs, tail) := by
  induction xs generalizing acc with
  | nil => simp [readList]
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,readList,c.read]
    simp [ih]

def list (c : Codec α) : Codec (List α) where
  put xs := natural.put xs.length ++ xs.flatMap c.put
  get bs := do
    let (n,rest) ← natural.get bs
    readList c n rest []
  read xs tail := by simp [List.append_assoc,read,readList_write]

def array (c : Codec α) : Codec (Array α) :=
  c.list.map Array.toList List.toArray (by simp)

def bytes : Codec Bytes where
  put bs := natural.put bs.size ++ unpack bs
  get bs := do
    let (n,s) ← natural.get bs
    let xs := s.take n
    if xs.length = n then some (pack xs,s.drop n) else none
  read bs tail := by
    have tk := List.take_left (l₁ := unpack bs) (l₂ := tail)
    have dr := List.drop_left (l₁ := unpack bs) (l₂ := tail)
    rw [unpack_length] at tk dr
    simp [List.append_assoc,read,tk,dr]

def utf8 : Codec String :=
  bytes.partialMap String.toUTF8 String.fromUTF8? (by
    intro s
    unfold String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    rfl)

private def parseBool : UInt8 → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

def boolean : Codec Bool :=
  octet.partialMap (fun b => if b then 1 else 0) parseBool (by rintro (_|_) <;> rfl)

theorem unknown_bool {b : UInt8} (h : b ≠ 0) (k : b ≠ 1) (s : Octets) :
    boolean.get (b::s) = none := by
  simp [boolean,partialMap,octet,parseBool]

theorem unknown_option (c : Codec α) {b : UInt8} (h : b ≠ 0) (k : b ≠ 1) (s : Octets) :
    c.option.get (b::s) = none := by
  simp [option,h,k]

end Codec

#assert_axioms Codec.list [propext, Quot.sound] native []
#assert_axioms Codec.array [propext, Quot.sound] native []
#assert_axioms Codec.utf8 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.unknown_option [propext, Quot.sound] native []
#assert_axioms Codec.unknown_bool [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Request

