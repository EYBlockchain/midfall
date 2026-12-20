import Midfall.Compiler.Accumulator.CoordinateRun

/-! Interpret both branches of load_acc_point. A one flag writes
the EIP identity without inspecting a coordinate. A zero flag needs
two valid coordinates whose affine encoding is nonzero. Other flags
fail even when the coordinate bytes happen to be well formed. -/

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


structure Point where
  ok : Bool
  isId : Bool
  xh : U256
  xl : U256
  yh : U256
  yl : U256

def Point.bytes (q : Point) : Bytes :=
  wordToBytesBE q.xh ++ wordToBytesBE q.xl ++ wordToBytesBE q.yh ++ wordToBytesBE q.yl

def Point.decode (q : Point) : Option (Bytes × Bool) :=
  if q.ok then some (q.bytes,q.isId) else none

theorem Point.width (q : Point) : q.bytes.size = 128 := by
  simp only [Point.bytes,ByteArray.size_append,LoweringV2.wordToBytesBE_size]

def origin : Point := ⟨true,true,0,0,0,0⟩

theorem origin_bytes : origin.bytes = natToBytesBE 0 (4*accWordBytes) := by
  rw [show 4*accWordBytes = 96+32 from rfl,natToBytesBE_zero_add,
    show (96 : Nat) = 64+32 from rfl,natToBytesBE_zero_add,
    show (64 : Nat) = 32+32 from rfl,natToBytesBE_zero_add]
  simp only [Point.bytes,origin,ByteArray.append_assoc]
  rfl

theorem origin_bytes_aux : origin.decode = some (natToBytesBE 0 (4*accWordBytes),true) := by
  rw [←origin_bytes]
  rfl

def zeroAffine (x y : Coord) := decide (((x.hi ||| x.lo) ||| (y.hi ||| y.lo)) = 0)

def nonIdentity (x y : Coord) (flag : U256) : Point :=
  ⟨(flag.ult 2 && (x.ok && y.ok)) && !(zeroAffine x y),false,x.hi,x.lo,y.hi,y.lo⟩

def point (x y : Coord) (flag : U256) : Point :=
  if flag = 1 then origin else nonIdentity x y flag

theorem nat_zero (u : U256) : u.toNat = 0 ↔ u = 0 :=
  (word_eq u 0).symm

theorem flag_one (u : U256) : (u.toNat == 1) = true ↔ u = 1 := by
  rw [Nat.beq_eq_true_eq,word_eq]
  rfl

theorem zero_affine (x y : Coord) :
    zeroAffine x y = (x.hi.toNat == 0 && x.lo.toNat == 0 &&
      y.hi.toNat == 0 && y.lo.toNat == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [zeroAffine,decide_eq_true_eq,Bool.and_eq_true,Nat.beq_eq_true_eq,nat_zero,
    show (0 : U256) = 0#256 from rfl,BitVec.or_eq_zero_iff,and_assoc]

theorem restore (u : U256) : BitVec.ofNat 256 u.toNat = u := by
  simp

theorem affine_decode (x y : Coord) {flag : U256} (h : flag.toNat < 2) :
    (nonIdentity x y flag).decode = (do
      let (xh,xl) ← x.decode
      let (yh,yl) ← y.decode
      if xh == 0 && xl == 0 && yh == 0 && yl == 0 then none
      else some (wordToBytesBE (BitVec.ofNat 256 xh) ++ wordToBytesBE (BitVec.ofNat 256 xl) ++
        wordToBytesBE (BitVec.ofNat 256 yh) ++ wordToBytesBE (BitVec.ofNat 256 yl), false)) := by
  have hf : flag.ult 2 = true := decide_eq_true h
  simp only [Point.decode,nonIdentity,hf,Bool.true_and,Coord.decode]
  cases hx : x.ok
  · simp
  cases hy : y.ok
  · simp
  simp only [Bool.true_and,ite_true,bind,Option.bind,Point.bytes,restore,← zero_affine]
  cases zeroAffine x y <;> rfl

def readPoint (iw : Array Word256) (i : Nat) : Point :=
  point (coordinate (iw.getD i 0) (iw.getD (i+1) 0))
    (coordinate (iw.getD (i+2) 0) (iw.getD (i+3) 0)) (iw.getD (i+4) 0)

theorem point_eq (offset : Nat) (iw : Array Word256) (i : Nat) :
    loadAccPoint (encoding offset) iw i = (readPoint iw i).decode := by
  rw [loadAccPoint,wordCount,readPoint,point]
  dsimp only
  rw [show (2:Nat)*2=4 from rfl]
  generalize iw.getD (i+4) 0 = flag
  by_cases hf : flag = 1
  · rw [ite_eq_left hf,origin_bytes_aux,hf]
    rfl
  rw [ite_eq_right hf]
  by_cases h : flag.toNat < 2
  · rw [affine_decode _ _ h,coordinate_eq,coordinate_eq]
    simp only [h,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,flag_one,hf]
  · have hl : flag.ult 2 = false := decide_eq_false h
    simp only [Point.decode,nonIdentity,hl,Bool.false_and,Bool.false_eq_true,ite_false,h,
      decide_false,Bool.not_false,ite_true]

#assert_axioms Point.width [propext, Classical.choice, Quot.sound] native []
#assert_axioms origin_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms zero_affine [propext, Classical.choice, Quot.sound] native []
#assert_axioms affine_decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

