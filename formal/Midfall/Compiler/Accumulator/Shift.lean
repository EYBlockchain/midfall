import Midfall.Compiler.Accumulator.Program

/-! Arithmetic of the two packed calldata words. The fourth zero-based
limb contributes 32 bits to the low output and 24 to the high output.
This identity does not require that either packed word is canonical. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

def encoding (offset : Nat) := AccumulatorEncoding.new offset 7 56

def limb (a : U256) (k : Nat) : U256 := (a >>> k) &&& (word (2^56) - 1)

theorem limb_nat (a : U256) (k : Nat) :
    (limb a k).toNat = a.toNat / 2^k % 2^56 := by
  rw [limb,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (word (2^56) - 1).toNat = 2^56 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]

theorem limb_lt (a : U256) (k : Nat) : (limb a k).toNat < 2^56 := by
  rw [limb_nat]
  exact Nat.mod_lt _ (by decide)

def high (a b c : U256) := ((0#256) + (a >>> 32)) + (b <<< 24) + (c <<< 80)
def low (a b c d e : U256) := (0#256) + (a <<< 0) + (b <<< 56) + (c <<< 112) +
  (d <<< 168) + (e <<< 224)

def highWord (b : U256) := high (limb b 0) (limb b 56) (limb b 112)
def lowWord (a b : U256) := low (limb a 0) (limb a 56) (limb a 112) (limb a 168) (limb b 0)

theorem high_nat {a b c : U256} (ha : a.toNat < 2^56) (hb : b.toNat < 2^56)
    (hc : c.toNat < 2^56) :
    (high a b c).toNat = a.toNat / 2^32 + b.toNat * 2^24 + c.toNat * 2^80 := by
  simp only [high,BitVec.toNat_add,BitVec.toNat_zero,Nat.zero_add,
    BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.mod_add_mod,Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem low_nat (a b c d e : U256) :
    (low a b c d e).toNat =
      (a.toNat + b.toNat * 2^56 + c.toNat * 2^112 + d.toNat * 2^168 + e.toNat * 2^224) % 2^256 := by
  simp only [low, BitVec.toNat_add, BitVec.toNat_zero, Nat.zero_add,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_zero, Nat.mul_one,
    Nat.mod_add_mod, Nat.add_mod_mod]

def radix (a b c d e f g : U256) : Nat :=
  0 + a.toNat * 2^0 + b.toNat * 2^56 + c.toNat * 2^112 +
    d.toNat * 2^168 + e.toNat * 2^224 + f.toNat * 2^280 + g.toNat * 2^336

theorem split_radix {a b c d e f g : U256}
    (ha : a.toNat < 2^56) (hb : b.toNat < 2^56) (hc : c.toNat < 2^56)
    (hd : d.toNat < 2^56) (he : e.toNat < 2^56) (hf : f.toNat < 2^56)
    (hg : g.toNat < 2^56) :
    radix a b c d e f g / 2^256 = (high e f g).toNat ∧
      radix a b c d e f g % 2^256 = (low a b c d e).toNat := by
  rw [Nat.div_mod_unique (by decide),high_nat he hf hg,low_nat]
  refine ⟨?_,Nat.mod_lt _ (by decide)⟩
  let rest := a.toNat + b.toNat * 2^56 + c.toNat * 2^112 + d.toNat * 2^168
  have tail : rest + e.toNat * 2^224 = rest + e.toNat % 2^32 * 2^224 + e.toNat / 2^32 * 2^256 := by
    omega
  have bound : rest + e.toNat % 2^32 * 2^224 < 2^256 := by
    unfold rest
    omega
  unfold radix
  rw [tail,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound]
  unfold rest
  omega

def unpack (a b : U256) :=
  radix (limb a 0) (limb a 56) (limb a 112) (limb a 168) (limb b 0) (limb b 56) (limb b 112)

theorem split_words (a b : U256) :
    unpack a b / 2^256 = (highWord b).toNat ∧ unpack a b % 2^256 = (lowWord a b).toNat :=
  split_radix (limb_lt ..) (limb_lt ..) (limb_lt ..) (limb_lt ..)
    (limb_lt ..) (limb_lt ..) (limb_lt ..)

theorem unpack_lt (a b : U256) : unpack a b / 2^256 < 2^136 := by
  rw [(split_words a b).1,highWord,high_nat (limb_lt ..) (limb_lt ..) (limb_lt ..)]
  have h₁ := limb_lt b 0
  have h₂ := limb_lt b 56
  have h₃ := limb_lt b 112
  omega

theorem limbsPer (offset : Nat) : (encoding offset).limbsPerInstance = 4 := by
  change max 1 (254 / 56) = 4
  decide

theorem wordCount (offset : Nat) : (encoding offset).coordinateWords = 2 := by
  rw [AccumulatorEncoding.coordinateWords,limbsPer]
  change Midfall.Halo2.divCeil 7 4 = 2
  decide

theorem sum7 (f : Nat → Nat) :
    (List.range 7).foldl (fun a i => a + f i) 0 =
      0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide]
  rfl

set_option exponentiation.threshold 512 in
theorem eval7 (F : Nat → Nat) :
    (List.range 7).foldl (fun a i => a + (F (i / 4) / 2^(56*(i%4)) % 2^56) * 2^(56*i)) 0 =
      0 + (F 0 / 2^0 % 2^56) * 2^0 + (F 0 / 2^56 % 2^56) * 2^56 +
        (F 0 / 2^112 % 2^56) * 2^112 + (F 0 / 2^168 % 2^56) * 2^168 +
        (F 1 / 2^0 % 2^56) * 2^224 + (F 1 / 2^56 % 2^56) * 2^280 +
        (F 1 / 2^112 % 2^56) * 2^336 := by
  exact sum7 (fun i => (F (i / 4) / 2^(56*(i%4)) % 2^56) * 2^(56*i))

theorem shifted_eq (offset : Nat) (iw : Array Word256) (src : Nat) :
    loadAccCoordShifted (encoding offset) iw src =
      unpack (iw.getD src 0) (iw.getD (src+1) 0) := by
  unfold loadAccCoordShifted
  rw [limbsPer]
  simp only [unpack,radix,limb_nat]
  exact eval7 (fun i => (iw.getD (src+i) 0).toNat)

def packed (a b : U256) : Bool := decide (a.toNat < 2^224) && decide (b.toNat < 2^168)

theorem all2 (f : Nat → Bool) : (List.range 2).all f = (f 0 && f 1) := by
  rw [show List.range 2 = [0,1] by decide]
  simp only [List.all_cons,List.all_nil,Bool.and_true]

theorem packing_eq (offset : Nat) (iw : Array Word256) (src : Nat) :
    checkAccCoordPacking (encoding offset) iw src =
      packed (iw.getD src 0) (iw.getD (src+1) 0) := by
  rw [checkAccCoordPacking,wordCount,limbsPer,all2]
  rfl

#assert_axioms split_radix [propext, Classical.choice, Quot.sound] native []
#assert_axioms split_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms unpack_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms shifted_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms packing_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

