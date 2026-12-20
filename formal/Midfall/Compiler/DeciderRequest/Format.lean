import Midfall.Compiler.Ceremony.Format

/-! Canonical decider request format v1.

The first byte after the version selects one of two disjoint setups.
00 chooses the fixed, disposable public test vector at τ = 1.
01 is followed by a counted Lagrange basis and the 256-byte EIP-2537
representation of the positive public G2 point, with subgroup validation.
Neither representation contains a ceremony exponent.

These fields are followed by the full key, the public instance count,
the optional accumulator offset, and an optional provenance word.
They use the canonical primitive encodings of Request.Format. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)

/-- The supported accumulator profile has one committed instance column
and a 12-word point-and-scalar suffix with no fixed-scalar tail. -/
structure Input where
  key : VerifyingKey (Fr r) G₁z
  instances : Nat
  accOffset : Option Nat
  tag : Option Word256
  setup : Option (List G₁z × Ceremony.Point)

def magic : Bytes := "DECIDER MIDFALL - PUBLIC TEST TAU=1 OR PUBLIC G2 POINT\n".toUTF8

def version : UInt8 := 1

local infixr:60 " ×ᶜ " => Codec.pair

def payload : Codec Input :=
  ((Codec.g1.list ×ᶜ Ceremony.Point.codec).option ×ᶜ Codec.key ×ᶜ Codec.natural ×ᶜ
    Codec.natural.option ×ᶜ Codec.word.option).map
    (fun q => (q.setup,q.key,q.instances,q.accOffset,q.tag))
    (fun (s,k,n,i,t) => ⟨k,n,i,t,s⟩) (fun _ => rfl)

def format : Codec Input := Codec.header (unpack magic ++ [version]) payload

def encode (q : Input) : Bytes := format.encode q

def decode (bs : Bytes) : Option Input := format.decode bs

variable {q x : Input} {bs tail : Bytes}

@[simp] theorem decode_encode (q : Input) : decode (encode q) = some q := format.decode_encode q

theorem decode_iff : decode bs = some q ↔ encode q = bs := format.decode_iff

theorem injective : Function.Injective encode := format.injective

theorem accepted_iff : (decode bs).isSome = true ↔ ∃! x, encode x = bs := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x,decode_iff.mp hx,fun _ hy => injective (hy.trans (decode_iff.mp hx).symm)⟩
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

theorem written (q : Input) : unpack (encode q) = unpack magic ++ version :: payload.put q := by
  simp [encode,Codec.encode,format,Codec.header]

theorem wrong_magic (h : (unpack bs).take magic.size ≠ unpack magic) :
    decode bs = none := by
  cases hd : decode bs with
  | none => rfl
  | some x =>
    apply False.elim ∘ h
    rw [← decode_iff.mp hd,written]
    simpa only [Request.unpack_length] using
      (List.take_left (l₁ := unpack magic) (l₂ := version :: payload.put x))

theorem unknown_version {v : UInt8} (hv : v ≠ version) (rest : Octets) :
    decode (pack (unpack magic ++ v :: rest)) = none := by
  cases hd : decode (pack (unpack magic ++ v :: rest)) with
  | none => rfl
  | some x =>
    have h := congrArg unpack (decode_iff.mp hd)
    rw [written,Request.unpack_pack] at h
    exact (hv (List.cons.inj (List.append_cancel_left h)).1.symm).elim

theorem setup_tag (q : Input) :
    (payload.put q).head? = some (if q.setup.isSome then 1 else 0) := by
  rcases q with ⟨_,_,_,_,s⟩
  cases s <;> rfl

theorem unknown_setup {v : UInt8} (h₀ : v ≠ 0) (h₁ : v ≠ 1) (rest : Octets) :
    decode (pack (unpack magic ++ version :: v :: rest)) = none := by
  cases hd : decode (pack (unpack magic ++ version :: v :: rest)) with
  | none => rfl
  | some x =>
    have h := congrArg unpack (decode_iff.mp hd)
    rw [written,Request.unpack_pack] at h
    have he := congrArg List.head? (List.cons.inj (List.append_cancel_left h)).2
    rw [setup_tag,List.head?_cons] at he
    split at he
    · exact (h₁ (Option.some.inj he).symm).elim
    · exact (h₀ (Option.some.inj he).symm).elim

theorem test_disjoint (q : Input) (x : Release.Pinned.Request) :
    encode q ≠ Request.encode x := by
  intro h
  have hw := congrArg unpack h
  rw [written,Request.written] at hw
  exact (by decide : (some (68 : UInt8)) ≠ some 77) (congrArg List.head? hw)

theorem ceremony_disjoint (q : Input) (x : Ceremony.Input) :
    encode q ≠ Ceremony.encode x := by
  intro h
  have hw := congrArg unpack h
  rw [written,Ceremony.written] at hw
  exact (by decide : (some (68 : UInt8)) ≠ some 67) (congrArg List.head? hw)

theorem refuse_test (x : Release.Pinned.Request) : decode (Request.encode x) = none := by
  cases hd : decode (Request.encode x) with
  | none => rfl
  | some q => exact (test_disjoint q x (decode_iff.mp hd)).elim

theorem refuse_ceremony (x : Ceremony.Input) : decode (Ceremony.encode x) = none := by
  cases hd : decode (Ceremony.encode x) with
  | none => rfl
  | some q => exact (ceremony_disjoint q x (decode_iff.mp hd)).elim

#assert_axioms decode_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms trailing [propext, Classical.choice, Quot.sound] native []
#assert_axioms truncated [propext, Classical.choice, Quot.sound] native []
#assert_axioms wrong_magic [propext, Classical.choice, Quot.sound] native []
#assert_axioms unknown_version [propext, Classical.choice, Quot.sound] native []
#assert_axioms unknown_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms refuse_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms refuse_ceremony [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

