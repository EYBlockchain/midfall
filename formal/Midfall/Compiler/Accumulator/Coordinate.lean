import Midfall.Compiler.Accumulator.Packing

/-! The coordinate result models all three return variables, including
the two values produced even on failure. The source checks padding
on the final high word. The native check uses the shifted word. The
preceding field bound implies both checks on every accepted input. -/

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

structure Coord where
  ok : Bool
  hi : U256
  lo : U256

def Coord.decode (z : Coord) : Option (Nat × Nat) :=
  if z.ok then some (z.hi.toNat,z.lo.toNat) else none

def allowed (hi lo : U256) : Bool :=
  hi.ult (word accFpHi) ||
    (decide (hi = word accFpHi) && !(word accFpMinusOneLo).ult lo)

def sentinel (hi lo : U256) : Bool :=
  decide (hi = word accFpHi) && decide (lo = word accFpMinusOneLo)

def post (hi lo : U256) : U256 × U256 :=
  if sentinel hi lo then (0,0) else (hi + b2w ((lo+1).ult lo),lo+1)

def finish (ok : Bool) (hi lo : U256) : Coord :=
  let z := post hi lo
  ⟨(ok && allowed hi lo) && z.1.ult (word (2^128)),z.1,z.2⟩

def coordinate (a b : U256) := finish (packed a b) (highWord b) (lowWord a b)

theorem word_eq (x y : U256) : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩

theorem allowed_eq (hi lo : U256) :
    allowed hi lo = (hi.toNat < accFpHi ||
      (hi.toNat == accFpHi && !(lo.toNat > accFpMinusOneLo))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allowed,BitVec.ult,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,word_eq,Nat.beq_eq_true_eq,show (word accFpHi).toNat = accFpHi by decide,
    show (word accFpMinusOneLo).toNat = accFpMinusOneLo by decide]

theorem sentinel_eq (hi lo : U256) :
    sentinel hi lo = isBlsPMinusOne hi.toNat lo.toNat := by
  apply Bool.eq_iff_iff.mpr
  simp only [sentinel,isBlsPMinusOne,Bool.and_eq_true,decide_eq_true_eq,
    word_eq,Nat.beq_eq_true_eq,show (word accFpHi).toNat = accFpHi by decide,
    show (word accFpMinusOneLo).toNat = accFpMinusOneLo by decide]

theorem increment {hi lo : U256} {v : Nat}
    (hh : v / 2^256 = hi.toNat) (hl : v % 2^256 = lo.toNat)
    (hb : hi.toNat ≤ accFpHi) :
    (v+1)/2^256 = (hi + b2w ((lo+1).ult lo)).toNat ∧ (v+1)%2^256 = (lo+1).toNat := by
  obtain ⟨hs,hm⟩ := (Nat.div_mod_unique (by decide)).mp ⟨hh,hl⟩
  have ha : accFpHi+1 < 2^128 := by decide
  have he : (lo+1).toNat = (lo.toNat+1)%2^256 := by rw [BitVec.toNat_add]; rfl
  rw [Nat.div_mod_unique (by decide),BitVec.ult,he,b2w]
  simp only [decide_eq_true_eq]
  split <;> simp only [BitVec.toNat_add,show (1 : U256).toNat = 1 from rfl,
    show (0 : U256).toNat = 0 from rfl] <;> omega

theorem allowed_bound {hi lo : U256} (h : allowed hi lo = true) : hi.toNat ≤ accFpHi := by
  rw [allowed_eq,Bool.or_eq_true] at h
  exact h.elim (fun h => Nat.le_of_lt (of_decide_eq_true h))
    (fun h => le_of_eq (eq_of_beq (Bool.and_eq_true_iff.mp h).1))

theorem post_lt {hi lo : U256} (h : allowed hi lo = true) :
    (post hi lo).1.ult (word (2^128)) = true := by
  have hb := allowed_bound h
  have ha : accFpHi+1 < 2^128 := by decide
  rw [BitVec.ult,show (word (2^128)).toNat = 2^128 by decide,decide_eq_true_eq,post]
  split
  · decide
  · dsimp only
    rw [BitVec.toNat_add,b2w]
    split <;> simp only [show (1 : U256).toNat = 1 from rfl,
      show (0 : U256).toNat = 0 from rfl] <;> omega

theorem finish_eq {hi lo : U256} {v : Nat} (ok : Bool)
    (hh : v / 2^256 = hi.toNat) (hl : v % 2^256 = lo.toNat) :
    (finish ok hi lo).decode =
      if !ok then none
      else if !(allowed hi lo && hi.toNat < 2^128) then none
      else if isBlsPMinusOne hi.toNat lo.toNat then some (0,0)
      else some ((v+1)/2^256,(v+1)%2^256) := by
  rw [Coord.decode,finish]
  dsimp only
  cases ok
  · simp
  cases h : allowed hi lo with
  | false => simp
  | true =>
    have hhi : hi.toNat < 2^128 := lt_of_le_of_lt (allowed_bound h) (by decide)
    simp only [post_lt h,hhi,decide_true,Bool.true_and,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true]
    rw [post,sentinel_eq]
    split
    · rfl
    · have inc := increment hh hl (allowed_bound h)
      rw [inc.1,inc.2]

theorem coordinate_eq (offset : Nat) (iw : Array Word256) (src : Nat) :
    decodeAccCoord (encoding offset) iw src =
      (coordinate (iw.getD src 0) (iw.getD (src+1) 0)).decode := by
  let a := iw.getD src 0
  let b := iw.getD (src+1) 0
  have h := split_words a b
  rw [coordinate,finish_eq _ h.1 h.2,allowed_eq,decodeAccCoord,shifted_eq,packing_eq]
  rw [h.1,h.2]

#assert_axioms increment [propext, Classical.choice, Quot.sound] native []
#assert_axioms post_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms coordinate_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

