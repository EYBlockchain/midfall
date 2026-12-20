import Midfall.Compiler.Ceremony.Attestation
import Midfall.Compiler.Request.Format

/-! Canonical public-point ceremony request. Format v1 has its own magic
and uses the declaration order in `Ceremony.Input`. The key, basis,
instance count and optional provenance tag share the exact primitive
encodings of `Request.Format`. The point occupies a fixed 256-byte
EIP-2537 frame, checked for canonical encoding, curve and subgroup.
There is no exponent on this wire.

`frameOf` returns the 768 bytes whose two-pair result is the sole setup
attestation. The attestation does not establish ceremony provenance or
secrecy. Neither is needed for the compiler equivalence. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release
open Request (Codec Octets unpack pack)

def magic : Bytes := "CEREMONY MIDFALL - PUBLIC G2 POINT\n".toUTF8

def version : UInt8 := 1

local infixr:60 " ×ᶜ " => Codec.pair

def payload : Codec Input :=
  (Codec.key ×ᶜ Codec.g1.list ×ᶜ Point.codec ×ᶜ Codec.natural ×ᶜ Codec.word.option).map
    (fun q => (q.key,q.basis,q.point,q.instances,q.tag))
    (fun (v,b,p,n,t) => ⟨v,b,p,n,t⟩) (fun _ => rfl)

def format : Codec Input := Codec.header (unpack magic ++ [version]) payload

def encode (q : Input) : Bytes := format.encode q

def decode (bs : Bytes) : Option Input := format.decode bs

/-- Submit the returned bytes to the two-pair EIP pairing operation.
Use the exact bytes for this input. A true pairing result is required. -/
def frameOf (bs : Bytes) : Option Bytes := (decode bs).map Input.frame

def Attested (bs : Bytes) : Prop := ∃ f, frameOf bs = some f ∧ Backend.product f = true

/-- The semantic request appears only in proofs. The public compiler
does not construct it, serialize it or compute a discrete logarithm. -/
noncomputable def Input.typed (q : Input) (s : G2fold) : Pinned.Request :=
  ⟨q.key,q.basis,s,q.instances,q.tag⟩

theorem Input.typed_input (q : Input) (s : G2fold) :
    (q.typed s).input = q.model s := rfl

def Denotes (bs : Bytes) (x : Pinned.Request) : Prop :=
  ∃ q s, decode bs = some q ∧ q.Represents s ∧ q.typed s = x

variable {q : Input} {bs tail f : Bytes} {x y : Pinned.Request}

@[simp] theorem decode_encode (v : Input) : decode (encode v) = some v :=
  format.decode_encode v

theorem decode_iff : decode bs = some q ↔ encode q = bs := format.decode_iff

theorem injective : Function.Injective encode := format.injective

theorem truncated {n : Nat} (hn : n < (encode q).size) :
    decode ((encode q).extract 0 n) = none := by
  apply format.truncated (x := q) (missing := (encode q).extract n (encode q).size)
  · rw [ByteArray.extract_append_extract,min_eq_left (Nat.zero_le _),
      max_eq_right hn.le,ByteArray.extract_zero_size]
    rfl
  · rw [ByteArray.size_extract,min_self]
    omega

theorem trailing (ht : tail.size ≠ 0) : decode (encode q ++ tail) = none :=
  format.trailing ht

theorem written (v : Input) :
    unpack (encode v) = unpack magic ++ version :: payload.put v := by
  simp [encode,Codec.encode,format,Codec.header]

theorem unknown_version {v : UInt8} (hv : v ≠ version) (rest : Octets) :
    decode (pack (unpack magic ++ v :: rest)) = none := by
  cases hd : decode (pack (unpack magic ++ v :: rest)) with
  | none => rfl
  | some x =>
    have h := congrArg unpack (decode_iff.mp hd)
    rw [written,Request.unpack_pack] at h
    exact (hv (List.cons.inj (List.append_cancel_left h)).1.symm).elim

theorem disjoint (v : Input) (x : Pinned.Request) : encode v ≠ Request.encode x := by
  intro h
  have hw := congrArg unpack h
  rw [written,Request.written] at hw
  have he := congrArg List.head? hw
  exact (by decide : (some (67 : UInt8)) ≠ some 77) he

theorem refuse_test (x : Pinned.Request) : decode (Request.encode x) = none := by
  cases hd : decode (Request.encode x) with
  | none => rfl
  | some v => exact (disjoint v x (decode_iff.mp hd)).elim

theorem refuse_as_test (v : Input) : Request.decode (encode v) = none := by
  cases hd : Request.decode (encode v) with
  | none => rfl
  | some x => exact (disjoint v x (Request.decode_iff.mp hd).symm).elim

@[simp] theorem frame_encode : frameOf (encode q) = some q.frame := by simp [frameOf]

theorem frame_size (h : frameOf bs = some f) : f.size = 768 := by
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.frame_size

theorem attested_iff (hd : decode bs = some q) : Attested bs ↔ q.Attested := by
  unfold Attested frameOf Input.Attested
  rw [hd,Option.map_some]
  simp

theorem Denotes.functional (hx : Denotes bs x) (hy : Denotes bs y) : x = y := by
  obtain ⟨v,s,hv,hs,rfl⟩ := hx
  obtain ⟨w,t,hw,ht,rfl⟩ := hy
  rw [hv] at hw
  cases hw
  rw [Input.unique hs ht]

theorem unique (hτ : Attested bs) : ∃! x, Denotes bs x := by
  obtain ⟨f,hf,hp⟩ := hτ
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨s,hs,_⟩ := Input.membership (q := v) hp
  have h : Denotes bs (v.typed s) := ⟨v,s,hv,hs,rfl⟩
  exact ⟨_,h,fun _ hi => hi.functional h⟩

#assert_axioms decode_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms truncated [propext, Classical.choice, Quot.sound] native []
#assert_axioms trailing [propext, Classical.choice, Quot.sound] native []
#assert_axioms unknown_version [propext, Classical.choice, Quot.sound] native []
#assert_axioms disjoint [propext, Classical.choice, Quot.sound] native []
#assert_axioms refuse_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms refuse_as_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms attested_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Denotes.functional [propext, Classical.choice, Quot.sound] native []
#assert_axioms unique [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

