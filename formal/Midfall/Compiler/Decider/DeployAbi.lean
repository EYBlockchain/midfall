import Midfall.Compiler.Decider.Shell
import Midfall.Compiler.Constructor.Deploy

/-! Nonpayable constructor ABI and immutable reservations for both layouts. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul.Bridge (Dialect Obs)
open Midfall.Yul (PairingProduct)
open Midfall.LoweringV2 (callsOf wordToBytesBE_size)
open YulSemantics.EVM
open Source (Verifier)
open Shell (Pin)

namespace Deploy

variable {pin : Pin} {v : Verifier} {p : Evaluator.Pin} {W : ExecEnv}
  {src args : Bytes} {addr q : U256} {qe : Option U256}

def encode (addr : U256) : Option U256 → Bytes
  | none => wordToBytesBE addr
  | some q => wordToBytesBE addr ++ wordToBytesBE q

def rest (args : Bytes) : Bytes :=
  (bytesTake args 32 (args.size - 32)).getD Bytes.empty

def decode (pin : Pin) (args : Bytes) : Option (U256 × Option U256) :=
  match pin with
  | none => (Constructor.decode args).map fun a => (a,none)
  | some _ => (Constructor.decode args).bind fun a =>
      (Constructor.decode (rest args)).map fun q => (a,some q)

theorem rest_head (addr : U256) (suffix : Bytes) :
    rest (wordToBytesBE addr ++ suffix) = suffix := by
  rw [rest,ByteArray.size_append,wordToBytesBE_size,Nat.add_sub_cancel_left,
    Lowering.bytesTake_append_right (by rw [wordToBytesBE_size]),
    wordToBytesBE_size,Nat.sub_self,bytesTake_whole_size]
  rfl

/-- Decoding does not enforce that the address words consume the
entire tail. It rejects short words and every dirty high bit. -/
theorem decode_iff : decode pin args = some (addr,qe) ↔
    addr.toNat < 2^160 ∧ (∀ q, qe = some q → q.toNat < 2^160) ∧
    pin.isSome = qe.isSome ∧ ∃ suffix, args = encode addr qe ++ suffix := by
  constructor
  · intro h
    cases pin with
    | none =>
      obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨ha',s,hs⟩ := Constructor.decode_iff.mp ha
      exact ⟨ha',by simp,rfl,s,hs⟩
    | some p =>
      obtain ⟨a,ha,h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp h'
      cases he
      obtain ⟨ha',s,hs⟩ := Constructor.decode_iff.mp ha
      rw [hs,rest_head] at hq
      obtain ⟨hq',u,hu⟩ := Constructor.decode_iff.mp hq
      exact ⟨ha',by simpa using hq',rfl,u,by rw [hs,hu,encode,ByteArray.append_assoc]⟩
  · rintro ⟨ha,hq,hshape,s,rfl⟩
    cases pin <;> cases qe
    · rw [decode,encode,Constructor.decode_suffix,ite_eq_left ha]
      rfl
    · cases hshape
    · cases hshape
    · rw [decode,encode,ByteArray.append_assoc,Constructor.decode_suffix,ite_eq_left ha,
        rest_head,Constructor.decode_suffix,ite_eq_left (hq _ rfl)]
      rfl

theorem decode_canonical (ha : addr.toNat < 2^160) (hq : ∀ q, qe = some q → q.toNat < 2^160)
    (shape : pin.isSome = qe.isSome) :
    decode pin (encode addr qe) = some (addr,qe) :=
  decode_iff.mpr ⟨ha,hq,shape,Bytes.empty,ByteArray.append_empty.symm⟩

/-- The existing constructor entry reserves one immutable at 0x80.
For a second immutable, reserve another zero word at 0xa0 before the
raw arguments. Neither slot has been assigned at probe entry. -/
def reserve (pin : Pin) (args : Bytes) : Bytes :=
  match pin with
  | none => args
  | some _ => wordToBytesBE 0 ++ args

def entry (pin : Pin) (W : ExecEnv) (args : Bytes) : EvmState :=
  Constructor.entry W (reserve pin args)

def limit : Pin → Nat
  | none => 3936
  | some _ => 3904

theorem encode_bound (pin : Pin) (addr : U256) (qe : Option U256) :
    (encode addr qe).size ≤ limit pin := by
  cases pin <;> cases qe <;> simp [encode,limit,wordToBytesBE_size]

theorem space (h : args.size ≤ limit pin) :
    Constructor.allocation (reserve pin args) < 2^64 := by
  cases pin <;> simp only [limit,reserve,Constructor.allocation,ByteArray.size_append,
    wordToBytesBE_size] at * <;> omega

theorem ready (h : Constructor.allocation (reserve pin args) < 2^64) :
    Constructor.Ready (entry pin W args) ↔ args.size ≤ limit pin := by
  rw [entry,Constructor.entry_ready W h]
  cases pin <;> simp [reserve,limit,wordToBytesBE_size]
  omega

def admit (pin : Pin) (W : ExecEnv) (args : Bytes) : Except (List UInt8) (U256 × Option U256) :=
  if W.callvalue ≠ 0 then .error []
  else if 2^64 ≤ Constructor.allocation (reserve pin args) then .error Constructor.overflow
  else match decode pin args with
    | none => .error []
    | some a => .ok a

theorem admit_iff : admit pin W args = .ok (addr,qe) ↔ W.callvalue = 0 ∧
    Constructor.allocation (reserve pin args) < 2^64 ∧ decode pin args = some (addr,qe) := by
  unfold admit
  split
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun he => h he.1)
  · rename_i h
    split
    · rename_i hx
      exact iff_of_false (fun e => by cases e) (fun he => Nat.not_lt_of_ge hx he.2.1)
    · rename_i hx
      rw [and_iff_right (not_not.mp h),and_iff_right (lt_of_not_ge hx)]
      cases decode pin args <;> simp

theorem admit_none (W : ExecEnv) (args : Bytes) :
    admit none W args = (Constructor.admit W args).map (fun a => (a,none)) := by
  unfold admit Constructor.admit
  rw [reserve]
  split
  · rfl
  · split
    · rfl
    · unfold decode
      cases Constructor.decode args <;> rfl

#assert_axioms decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms decode_canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms admit_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms admit_none [propext, Classical.choice, Quot.sound] native []

end Deploy

end Midfall.CheckedGenerator.Decider

