import Midfall.Compiler.Coverage.MemoryFor
import Midfall.Compiler.Spill

/-! Exact pointer projections for each memory pass, at any VK offset. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Layout (atOffset allocated)
open PlanNew (pn)

def thetaBase (v bytes : Nat) := alignUp (alignUp (v+bytes) 32 + 0) 32
def adviceBase (t evals : Nat) := alignUp (t+7040 + evals*32) 32

theorem pn_offset (a : Nat) : pn (atOffset a) = a := by
  simp [pn,atOffset,ptrMemory,valueFromNat,Value.asUsizeNat]

theorem offset_add (a i : Nat) : (atOffset a).add i = atOffset (a+i*32) := by
  simp [atOffset,Ptr.add,ptrMemory,valueFromNat,Value.add,Generator.wordBytes]

theorem offset_points (a i : Nat) :
    (atOffset a).add (g1WordsCount*i) = atOffset (a+128*i) := by
  rw [offset_add,show g1WordsCount = 4 by rfl,show 4*i*32 = 128*i by omega]

variable {s : Streams} {n k v t a : Nat} {cfg : VerifierMemoryLayoutConfig}
  {key : Halo2VerifyingKey} {m : VerifierMemoryLayout}

theorem base_le (v len : Nat) : v+len ≤ thetaBase v len := by
  unfold thetaBase alignUp; omega

theorem advice_le (t e : Nat) : t+7040+32*e ≤ adviceBase t e := by
  unfold adviceBase alignUp; omega

structure Addresses (s : Streams) (m : VerifierMemoryLayout) (v t a : Nat) : Prop where
  transcript : m.transcriptMptr = 4096
  vk : m.vkMptr = atOffset v
  theta : m.thetaMptr = atOffset t
  beta : m.betaMptr = atOffset (t+32)
  gamma : m.gammaMptr = atOffset (t+64)
  trashChallenge : m.trashChallengeMptr = atOffset (t+96)
  y : m.yMptr = atOffset (t+128)
  x : m.xMptr = atOffset (t+160)
  x1 : m.x1Mptr = atOffset (t+192)
  x2 : m.x2Mptr = atOffset (t+224)
  x3 : m.x3Mptr = atOffset (t+256)
  x4 : m.x4Mptr = atOffset (t+288)
  fCom : m.fComMptr = atOffset (t+320)
  pi : m.piMptr = atOffset (t+448)
  accLhs : m.accLhsMptr = atOffset (t+576)
  accRhs : m.accRhsMptr = atOffset (t+704)
  xN : m.xNMptr = atOffset (t+832)
  xNMinus1Inv : m.xNMinus1InvMptr = atOffset (t+864)
  lLast : m.lLastMptr = atOffset (t+896)
  lBlind : m.lBlindMptr = atOffset (t+928)
  l0 : m.l0Mptr = atOffset (t+960)
  instanceEval : m.instanceEvalMptr = atOffset (t+992)
  quotientEval : m.quotientEvalMptr = atOffset (t+1024)
  quotient : m.quotientMptr = atOffset (t+1056)
  fEval : m.fEvalMptr = atOffset (t+1216)
  v : m.vMptr = atOffset (t+1248)
  finalCom : m.finalComMptr = atOffset (t+1280)
  pairingLhs : m.pairingLhsMptr = atOffset (t+1408)
  pairingRhs : m.pairingRhsMptr = atOffset (t+1536)
  rotPoints : m.rotPointsMptr = atOffset (t+1664) ∨ m.rotPointsMptr = atOffset (Spill.start m)
  x1Powers : m.x1PowersMptr = atOffset (t+2560) ∨ m.x1PowersMptr = atOffset (Spill.powers m)
  qCom : m.qComMptr = atOffset (t+4640)
  qEvalSet : m.qEvalSetMptr = atOffset (t+4640) ∨ m.qEvalSetMptr = atOffset (Spill.evals m)
  qEvalCptr : m.qEvalCptrMptr = atOffset (t+6432)
  g1Identity : m.g1IdentityMptr = atOffset (t+6688)
  reversedEvals : m.reversedEvalsMptr = atOffset (t+7040)
  comms : m.commsMptrBase = atOffset (a)
  adviceComms : m.adviceCommsMptrBase = atOffset (a)
  lookupMComms : m.lookupMCommsMptrBase = atOffset (a+128*s.adv)
  permZComms : m.permZCommsMptrBase = atOffset (a+128*s.adv+128*s.chunks.length)
  lookupHelperComms : m.lookupHelperCommsMptrBase = atOffset (a+128*s.adv+128*s.chunks.length+128*s.sets)
  lookupZComms : m.lookupZCommsMptrBase = atOffset (a+128*s.adv+128*s.chunks.length+128*s.sets+128*s.chunks.sum)
  trashcanComms : m.trashcanCommsMptrBase = atOffset (a+128*s.adv+128*s.chunks.length+128*s.sets+128*s.chunks.sum+128*s.chunks.length)
  quotientLimbComms : m.quotientLimbCommsMptrBase = atOffset (a+128*s.adv+128*s.chunks.length+128*s.sets+128*s.chunks.sum+128*s.chunks.length+128*s.trash)

theorem Addresses.moved {s : Streams} {m : VerifierMemoryLayout} {v t a : Nat}
    (h : Addresses s m v t a) : Addresses s (Spill.adjust m) v t a := by
  refine ⟨h.transcript,h.vk,h.theta,h.beta,
    h.gamma,h.trashChallenge,h.y,h.x,h.x1,
    h.x2,h.x3,h.x4,h.fCom,h.pi,
    h.accLhs,h.accRhs,h.xN,h.xNMinus1Inv,h.lLast,
    h.lBlind,h.l0,h.instanceEval,h.quotientEval,h.quotient,
    h.fEval,h.v,h.finalCom,h.pairingLhs,h.pairingRhs,
    ?_,?_,h.qCom,?_,h.qEvalCptr,
    h.g1Identity,h.reversedEvals,h.comms,h.adviceComms,h.lookupMComms,
    h.permZComms,h.lookupHelperComms,h.lookupZComms,h.trashcanComms,h.quotientLimbComms⟩
  · cases he : Spill.needed m.pcs with
    | true => exact .inr (Spill.reserved he).1
    | false => rw [Spill.retained he]; exact h.rotPoints
  · cases he : Spill.needed m.pcs with
    | true => exact .inr (Spill.reserved he).2.1
    | false => rw [Spill.retained he]; exact h.x1Powers
  · cases he : Spill.needed m.pcs with
    | true => exact .inr (Spill.reserved he).2.2.1
    | false => rw [Spill.retained he]; exact h.qEvalSet

private theorem cast (a b : Nat) (h : a = b) (i : Nat) :
    atOffset (a+i) = atOffset (b+i) := h ▸ rfl

theorem addresses (s : Streams) (n k : Nat) (key : Halo2VerifyingKey)
    (v : Nat) (cfg : VerifierMemoryLayoutConfig) :
    Addresses s (allocated s n k key v cfg) v (thetaBase v key.len)
      (adviceBase (thetaBase v key.len) s.evals.length) := by
  let t' := thetaBase (pn (atOffset v)) key.len
  let a' := alignUp (pn (atOffset (t'+7040)) + s.evals.length*32) 32
  have ht : t' = thetaBase v key.len := by unfold t'; rw [pn_offset]
  have ha : a' = adviceBase (thetaBase v key.len) s.evals.length := by
    unfold a' adviceBase; rw [pn_offset,ht]
  have hx : (s.chunks.foldl (fun a b => a+b) 0) = s.chunks.sum := by rw [List.sum_eq_foldl]
  constructor
  · rfl
  · rfl
  · exact cast t' _ ht 0
  · exact cast t' _ ht 32
  · exact cast t' _ ht 64
  · exact cast t' _ ht 96
  · exact cast t' _ ht 128
  · exact cast t' _ ht 160
  · exact cast t' _ ht 192
  · exact cast t' _ ht 224
  · exact cast t' _ ht 256
  · exact cast t' _ ht 288
  · exact cast t' _ ht 320
  · exact cast t' _ ht 448
  · exact cast t' _ ht 576
  · exact cast t' _ ht 704
  · exact cast t' _ ht 832
  · exact cast t' _ ht 864
  · exact cast t' _ ht 896
  · exact cast t' _ ht 928
  · exact cast t' _ ht 960
  · exact cast t' _ ht 992
  · exact cast t' _ ht 1024
  · exact cast t' _ ht 1056
  · exact cast t' _ ht 1216
  · exact cast t' _ ht 1248
  · exact cast t' _ ht 1280
  · exact cast t' _ ht 1408
  · exact cast t' _ ht 1536
  · exact .inl (cast t' _ ht 1664)
  · exact .inl (cast t' _ ht 2560)
  · exact cast t' _ ht 4640
  · exact .inl (cast t' _ ht 4640)
  · exact cast t' _ ht 6432
  · exact cast t' _ ht 6688
  · exact cast t' _ ht 7040
  · change (atOffset a') = _
    rw [ha]
  · change (atOffset a') = _
    rw [ha]
  · change (atOffset a').add (g1WordsCount * (0+s.adv)) = _
    rw [Nat.zero_add,ha,offset_points]
  · change ((atOffset a').add (g1WordsCount * (0+s.adv))).add (g1WordsCount * s.chunks.length) = _
    rw [Nat.zero_add,ha,offset_points,offset_points]
  · change (((atOffset a').add (g1WordsCount * (0+s.adv))).add (g1WordsCount * s.chunks.length)).add (g1WordsCount * s.sets) = _
    rw [Nat.zero_add,ha,offset_points,offset_points,offset_points]
  · change ((((atOffset a').add (g1WordsCount * (0+s.adv))).add (g1WordsCount * s.chunks.length)).add (g1WordsCount * s.sets)).add (g1WordsCount * (s.chunks.foldl (fun a b => a+b) 0)) = _
    rw [Nat.zero_add,hx,ha,offset_points,offset_points,offset_points,offset_points]
  · change (((((atOffset a').add (g1WordsCount * (0+s.adv))).add (g1WordsCount * s.chunks.length)).add (g1WordsCount * s.sets)).add (g1WordsCount * (s.chunks.foldl (fun a b => a+b) 0))).add (g1WordsCount * s.chunks.length) = _
    rw [Nat.zero_add,hx,ha,offset_points,offset_points,offset_points,offset_points,offset_points]
  · change ((((((atOffset a').add (g1WordsCount * (0+s.adv))).add (g1WordsCount * s.chunks.length)).add (g1WordsCount * s.sets)).add (g1WordsCount * (s.chunks.foldl (fun a b => a+b) 0))).add (g1WordsCount * s.chunks.length)).add (g1WordsCount * s.trash) = _
    rw [Nat.zero_add,hx,ha,offset_points,offset_points,offset_points,offset_points,offset_points,offset_points]

#assert_axioms Addresses.moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms addresses [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
