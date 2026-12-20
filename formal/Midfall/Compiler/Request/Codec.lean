import Midfall.Compiler.Public.Pinned

/-! Prefix codes for the executable input to the public test profile.
The internal reader consumes one field and returns a suffix. At the file
boundary, require complete consumption and compare against the canonical
serialization. The latter check is part of the executable decoder. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

abbrev Octets := List UInt8

def pack (xs : Octets) : Bytes := ⟨xs.toArray⟩

def unpack (bs : Bytes) : Octets := bs.data.toList

@[simp] theorem unpack_pack (xs : Octets) : unpack (pack xs) = xs := by
  simp [pack,unpack]

@[simp] theorem pack_unpack (bs : Bytes) : pack (unpack bs) = bs := by
  apply ByteArray.ext
  simp [pack,unpack]

@[simp] theorem unpack_append (xs ys : Bytes) : unpack (xs ++ ys) = unpack xs ++ unpack ys := by
  simp [unpack]

@[simp] theorem unpack_length (bs : Bytes) : (unpack bs).length = bs.size := by
  simp [unpack]

@[simp] theorem pack_size (xs : Octets) : (pack xs).size = xs.length := by
  rw [← unpack_length,unpack_pack]

/-- A writer and a reader that recovers its input in front of any suffix.
This stronger round trip is what permits unambiguous composition. -/
structure Codec (α : Type) where
  put : α → Octets
  get : Octets → Option (α × Octets)
  read (x : α) (tail : Octets) : get (put x ++ tail) = some (x,tail)

namespace Codec

variable {α β : Type}

def encode (c : Codec α) (a : α) : Bytes := pack (c.put a)

/-- Closed-file decoding. Only canonical files with no spare bytes succeed. -/
def decode (c : Codec α) (bs : Bytes) : Option α := do
  let (x,[]) ← c.get (unpack bs) | none
  if c.encode x = bs then some x else none

@[simp] theorem read_nil (c : Codec α) (a : α) : c.get (c.put a) = some (a,[]) := by
  simpa using c.read a []

@[simp] theorem decode_encode (c : Codec α) (a : α) : c.decode (c.encode a) = some a := by
  simp [decode,encode,read_nil]

theorem decode_iff (c : Codec α) {bs : Bytes} {a : α} :
    c.decode bs = some a ↔ c.encode a = bs := by
  constructor
  · intro h
    obtain ⟨⟨x,tail⟩,_,hx⟩ := Option.bind_eq_some_iff.mp h
    cases tail with
    | cons => contradiction
    | nil =>
      change (if c.encode x = bs then some x else none) = some a at hx
      split at hx
      · cases hx
        assumption
      · contradiction
  · rintro rfl
    exact c.decode_encode a

theorem injective (c : Codec α) : Function.Injective c.encode := by
  intro x y h
  exact Option.some.inj (by rw [← c.decode_encode x, h, c.decode_encode])

/-- No canonical record can be a proper prefix of another one. -/
theorem unique (c : Codec α) {x y : α} {xs ys : Octets}
    (h : c.put x ++ xs = c.put y ++ ys) : x = y ∧ xs = ys := by
  have hx := c.read x xs
  rw [h,c.read] at hx
  exact Prod.mk.inj (Option.some.inj hx.symm)

theorem trailing (c : Codec α) {x : α} {extra : Bytes} (h : extra.size ≠ 0) :
    c.decode (c.encode x ++ extra) = none := by
  cases he : c.decode (c.encode x ++ extra) with
  | none => rfl
  | some y =>
    have hw := congrArg unpack (c.decode_iff.mp he)
    simp only [encode, unpack_append, unpack_pack] at hw
    have ht := (c.unique (xs := []) (ys := unpack extra) (x := y) (y := x) (by
      rw [List.append_nil]
      exact hw)).2
    have hn := congrArg List.length ht
    exact (h (by simpa using hn.symm)).elim

theorem truncated (c : Codec α) {x : α} {start missing : Bytes}
    (he : start ++ missing = c.encode x) (h : missing.size ≠ 0) :
    c.decode start = none := by
  cases hs : c.decode start with
  | none => rfl
  | some y =>
    rw [← c.decode_iff.mp hs] at he
    have hh := c.trailing (x := y) h
    rw [he,c.decode_encode] at hh
    contradiction

def map (c : Codec α) (toInner : β → α) (fromInner : α → β)
    (inv : ∀ x, fromInner (toInner x) = x) : Codec β where
  put x := c.put (toInner x)
  get bs := do
    let (v,s) ← c.get bs
    return (fromInner v,s)
  read x tail := by simp [c.read,inv]

def partialMap (c : Codec α) (toInner : β → α) (fromInner : α → Option β)
    (inv : ∀ x, fromInner (toInner x) = some x) : Codec β where
  put x := c.put (toInner x)
  get bs := do
    let (v,s) ← c.get bs
    return (← fromInner v,s)
  read x tail := by simp [c.read,inv]

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  put x := a.put x.1 ++ b.put x.2
  get bs := do
    let (x,s) ← a.get bs
    let (y,t) ← b.get s
    return ((x,y),t)
  read x tail := by simp [List.append_assoc,read]

def fixed (n : Nat) (write : α → Bytes) (parse : Bytes → Option α)
    (len : ∀ x, (write x).size = n) (inv : ∀ x, parse (write x) = some x) : Codec α where
  put x := unpack (write x)
  get bs :=
    let xs := bs.take n
    if xs.length = n then (parse (pack xs)).map (·,bs.drop n)
    else none
  read x tail := by
    have hl : (unpack (write x)).length = n := by rw [unpack_length,len]
    have tk := List.take_left (l₁ := unpack (write x)) (l₂ := tail)
    have dr := List.drop_left (l₁ := unpack (write x)) (l₂ := tail)
    rw [hl] at tk dr
    simp [tk,dr,len,inv]

def header (magic : Octets) (c : Codec α) : Codec α where
  put x := magic ++ c.put x
  get bs := if bs.take magic.length = magic then c.get (bs.drop magic.length) else none
  read x tail := by simp [List.append_assoc,c.read]

def octet : Codec UInt8 where
  put x := [x]
  get
    | [] => none
    | x::xs => some (x,xs)
  read _ _ := rfl

def option (c : Codec α) : Codec (Option α) where
  put
    | none => [0]
    | some x => 1 :: c.put x
  get
    | 0::xs => some (none,xs)
    | 1::xs => (c.get xs).map fun (v,s) => (some v,s)
    | _ => none
  read x tail := by
    cases x with
    | none => rfl
    | some x =>
      change (c.get (c.put x ++ tail)).map _ = _
      rw [c.read]
      rfl

end Codec

#assert_axioms Codec.decode_encode [propext, Quot.sound] native []
#assert_axioms Codec.decode_iff [propext, Quot.sound] native []
#assert_axioms Codec.injective [propext, Quot.sound] native []
#assert_axioms Codec.unique [] native []
#assert_axioms Codec.trailing [propext, Quot.sound] native []
#assert_axioms Codec.truncated [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Request

