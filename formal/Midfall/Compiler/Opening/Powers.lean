import Midfall.Compiler.Opening.Expressions

/-!
The native truncation reads the low 16 bytes in little-endian order.
The generated mask keeps exactly those 128 bits. Only the saved terms
are truncated, the accumulator for the next power stays in Fr.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


open Vm.Execution (r_bound)

theorem take_digits (n k m : Nat) : (lowDigits n (k+m)).take k = lowDigits n k := by
  induction k generalizing n with
  | zero => simp [lowDigits]
  | succ k ih => rw [Nat.succ_add,lowDigits,List.take_succ_cons,ih,lowDigits]

theorem take_low (n k m : Nat) :
    ByteArray.mk (((natToBytesLE n (k+m)).data.toList.take k).toArray) = natToBytesLE n k := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [natToBytesLE,natToBytesLowFirst,lowDigits_go,
    show Bytes.empty.data.toList = [] from rfl,List.nil_append,take_digits]

theorem truncate_val (x : FrR) : (truncate 255 x).val = x.val % 2^128 := by
  have hb : x.val % 2^128 < r :=
    lt_trans (Nat.mod_lt _ (by decide : 0 < 2^128)) (by decide)
  change (Nat.cast (bytesToNatLE (ByteArray.mk
    (((natToBytesLE x.val (16+16)).data.toList.take 16).toArray))) : FrR).val = _
  rw [take_low,bytesToNatLE_natToBytesLE,show 256^16 = (2:Nat)^128 by decide,
    ZMod.val_natCast,Nat.mod_eq_of_lt hb]

theorem truncate_word (x : FrR) : frWord (truncate 255 x) = frWord x &&& mask := by
  apply BitVec.eq_of_toNat_eq
  rw [frWord_toNat r_bound,truncate_val,BitVec.toNat_and,frWord_toNat r_bound,
    mask,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 2^128-1 < 2^256),
    Nat.and_two_pow_sub_one_eq_mod]

theorem truncate_one : truncate 255 (1 : FrR) = 1 := by
  apply ZMod.val_injective
  rw [truncate_val,ZMod.val_one,Nat.mod_eq_of_lt (by decide : 1 < 2^128)]

theorem powers_from (x a : FrR) (n : Nat) :
    powers.go x n a = (List.range n).map (fun i => a * x^i) := by
  induction n generalizing a with
  | zero => rw [powers.go,List.range_zero,List.map_nil]
  | succ n ih =>
    rw [powers.go,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [pow_zero,mul_one,Function.comp_def,pow_succ',mul_assoc,mul_left_comm]

theorem trunc_power_list (x : FrR) (n : Nat) :
    truncatedPowers 255 x n = (List.range n).map (fun i => truncate 255 (x^i)) := by
  simp only [truncatedPowers,powers,powers_from,one_mul,List.map_map,Function.comp_def]

def powTerm (tag i : Nat) : Term := if i = 0 then .lit 1 else .load (tag,i)

def weights (tag n : Nat) : List Term := (List.range n).map (powTerm tag)

def fullPower (x : Term) : Nat → Term
  | 0 => .lit 1
  | i+1 => times (fullPower x i) x

def masks (x : Term) (tag n : Nat) : List (Term × Term) :=
  (List.range n).map fun i => (fullPower x i,powTerm tag i)

theorem fullPower_eval (m : Memory) (x : Term) (n : Nat) :
    (fullPower x n).eval m = (x.eval m)^n := by
  induction n with
  | zero => rw [fullPower,Term.eval,pow_zero]
  | succ n ih => rw [fullPower,Vm.Execution.times_eval,ih,pow_succ]

def PowerTable (m : Memory) (tag : Nat) (x : FrR) : Prop :=
  ∀ i, m tag i = truncate 255 (x^i)

variable {m : Memory} {tag n : Nat} {x : FrR}

theorem PowerTable.term (h : PowerTable m tag x) (i : Nat) :
    (powTerm tag i).eval m = truncate 255 (x^i) := by
  cases i with
  | zero => rw [powTerm,ite_eq_left rfl,Term.eval,pow_zero,truncate_one]
  | succ i => exact h _

theorem PowerTable.weights (h : PowerTable m tag x) (n : Nat) :
    truncatedPowers 255 x n = (Opening.weights tag n).map (Term.eval m) := by
  simp only [trunc_power_list,Opening.weights,List.map_map,Function.comp_def,h.term]

theorem PowerTable.masks (h : PowerTable m tag x) {e a b : Term}
    (he : e.eval m = x) (hm : (a,b) ∈ Opening.masks e tag n) :
    frWord (b.eval m) = frWord (a.eval m) &&& mask := by
  obtain ⟨i,_,hp⟩ := List.mem_map.mp hm
  cases hp
  rw [h.term,fullPower_eval,he,truncate_word]

#assert_axioms truncate_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms PowerTable.weights [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
