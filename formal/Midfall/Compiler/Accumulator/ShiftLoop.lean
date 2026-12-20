import Midfall.Compiler.Accumulator.Operations
import Midfall.Compiler.Accumulator.Shift

/-! Execution of all seven iterations of load_acc_coord_shifted.
The ordinary low limbs, the crossing limb and the two high limbs
take three distinct branches of the generated loop. -/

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

variable {c : ExternalCalls} {gas : ExternalGas}
  {f : FunEnv (Dialect c gas)} {V W : VEnv (Dialect c gas)}
  {s t : EvmState} {l : Vm.Plan} {offset : Nat}

structure TwoWords (s : EvmState) (src a b : U256) : Prop where
  lo : wordFrom s.env.calldata (src + 0).toNat = a
  hi : wordFrom s.env.calldata (src + 32).toNat = b

def loopBody : Body → Body
  | .forLoop _ _ _ xs :: _ => xs
  | _ => []

def shiftBody := loopBody (shiftCode.drop 1)

def mask : U256 := word (2^56) - 1

def shiftVars (src i hi lo : U256) : VEnv (Dialect c gas) :=
  [("i",i),("mask",mask),("src",src),("bits",56),("n",7),
   ("base",word (2^56)),("limbs_per_word",4),("hi",hi),("lo",lo)]

def packedAt (s : EvmState) (src i : U256) :=
  wordFrom s.env.calldata (src + i / 4 * 32).toNat

def digitAt (s : EvmState) (src i : U256) :=
  (packedAt s src i >>> (i % 4 * 56).toNat) &&& mask

def lowTest (i : U256) := b2w ((i*56).ult 256)
def crossTest (i : U256) := b2w ((256 : U256).ult (i * 56 + 56))

variable {src a b i hi lo : U256}

open Val (localVar literal)

def localDigits (s : EvmState) (src i hi lo : U256) : VEnv (Dialect c gas) :=
  [("shift",i*56),("limb",digitAt s src i),("packed",packedAt s src i)] ++
    shiftVars (c := c) (gas := gas) src i hi lo

theorem unpack_digit {hi' lo' : U256}
    (tail : ExecStmts (Dialect c gas) ([]::f) (localDigits s src i hi lo) s
      (shiftBody.drop 3) (localDigits s src i hi' lo') s .normal) :
    ExecStmt (Dialect c gas) f (shiftVars src i hi lo) s (.block shiftBody)
      (shiftVars src i hi' lo') s .normal := by
  refine Sequence.scope (W := localDigits s src i hi' lo') ?_ rfl
  refine Val.bind (Val.load (Val.add (localVar "src" src rfl)
    (Val.mul (Val.div (localVar "i" i rfl) (localVar "limbs_per_word" 4 rfl))
      (literal 32)))) ?_
  refine Val.bind (Val.and (Val.shr
    (Val.mul (Val.mod (localVar "i" i rfl) (localVar "limbs_per_word" 4 rfl))
      (localVar "bits" 56 rfl)) (localVar "packed" (packedAt s src i) rfl))
    (localVar "mask" mask rfl)) ?_
  refine Val.bind (Val.mul (localVar "i" i rfl) (localVar "bits" 56 rfl)) ?_
  exact tail

theorem body_low (h₁ : lowTest i ≠ 0) (h₂ : crossTest i = 0) :
    ExecStmt (Dialect c gas) f (shiftVars src i hi lo) s (.block shiftBody)
      (shiftVars src i hi (lo + (digitAt s src i <<< (i*56).toNat))) s .normal := by
  apply unpack_digit
  let U := localDigits (c := c) (gas := gas) s src i hi (lo + (digitAt s src i <<< (i*56).toNat))
  refine Step.seqCons (st1 := s) (V1 := U) (Step.ifTrue (Val.lt (localVar "shift" (i*56) rfl)
    (literal 256)) h₁ (Sequence.scope (W := U) ?_ rfl)) ?_
  · refine Val.assign (Val.add (localVar "lo" lo rfl) (Val.shl (localVar "shift" (i*56) rfl)
      (localVar "limb" (digitAt s src i) rfl))) ?_
    exact Step.seqCons (Step.ifFalse (Val.gt (Val.add (localVar "shift" (i*56) rfl)
      (localVar "bits" 56 rfl)) (literal 256)) h₂) Step.seqNil
  · have hz : b2w (lowTest i = 0) = 0 := by simpa [b2w] using h₁
    exact Step.seqCons (Step.ifFalse (Val.isZero (Val.lt (localVar "shift" (i*56) rfl)
      (literal 256))) hz) Step.seqNil

theorem body_cross (h₁ : lowTest i ≠ 0) (h₂ : crossTest i ≠ 0) :
    ExecStmt (Dialect c gas) f (shiftVars src i hi lo) s (.block shiftBody)
      (shiftVars src i (hi + (digitAt s src i >>> ((256 : U256)-i*56).toNat))
        (lo + (digitAt s src i <<< (i*56).toNat))) s .normal := by
  apply unpack_digit
  let U := localDigits (c := c) (gas := gas) s src i
    (hi + (digitAt s src i >>> ((256 : U256)-i*56).toNat))
    (lo + (digitAt s src i <<< (i*56).toNat))
  refine Step.seqCons (st1 := s) (V1 := U) (Step.ifTrue (Val.lt (localVar "shift" (i*56) rfl)
    (literal 256)) h₁ (Sequence.scope (W := U) ?_ rfl)) ?_
  · refine Val.assign (Val.add (localVar "lo" lo rfl) (Val.shl (localVar "shift" (i*56) rfl)
      (localVar "limb" (digitAt s src i) rfl))) ?_
    refine Sequence.cons (Step.ifTrue (Val.gt (Val.add (localVar "shift" (i*56) rfl)
      (localVar "bits" 56 rfl)) (literal 256)) h₂ (Sequence.scope (W := U) ?_ rfl))
    exact Val.assign (Val.add (localVar "hi" hi rfl)
      (Val.shr (Val.sub (literal 256) (localVar "shift" (i*56) rfl))
        (localVar "limb" (digitAt s src i) rfl))) Step.seqNil
  · have hz : b2w (lowTest i = 0) = 0 := by simpa [b2w] using h₁
    exact Step.seqCons (Step.ifFalse (Val.isZero (Val.lt (localVar "shift" (i*56) rfl)
      (literal 256))) hz) Step.seqNil

theorem body_high (h : lowTest i = 0) :
    ExecStmt (Dialect c gas) f (shiftVars src i hi lo) s (.block shiftBody)
      (shiftVars src i (hi + (digitAt s src i <<< (i*56-256).toNat)) lo) s .normal := by
  apply unpack_digit
  let U := localDigits (c := c) (gas := gas) s src i
    (hi + (digitAt s src i <<< (i*56-256).toNat)) lo
  refine Step.seqCons (Step.ifFalse (Val.lt (localVar "shift" (i*56) rfl)
    (literal 256)) h) ?_
  have hz : b2w (lowTest i = 0) ≠ 0 := by rw [h]; decide
  refine Sequence.cons (Step.ifTrue (Val.isZero (Val.lt (localVar "shift" (i*56) rfl)
    (literal 256))) hz (Sequence.scope (W := U) ?_ rfl))
  exact Val.assign (Val.add (localVar "hi" hi rfl)
    (Val.shl (Val.sub (localVar "shift" (i*56) rfl) (literal 256))
      (localVar "limb" (digitAt s src i) rfl))) Step.seqNil

#assert_axioms body_low [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_cross [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_high [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

