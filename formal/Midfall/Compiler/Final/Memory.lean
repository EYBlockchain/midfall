import Midfall.Compiler.Final.Input
import Midfall.Compiler.Final.Program
import Midfall.LoweringV3.FpBody

/-!
Model the concrete memory moves and the externally supplied pairing word.
The output deliberately aliases the input. The call consumes the complete
input before copying back the output.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Final

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open Midfall.LoweringV2.Blocks

def move (s : EvmState) (dst src n : Nat) : EvmState :=
  {touchMemory2 s dst n src n with memory := copyWithin s.memory dst src n}

def prepared (l : Layout) (s : EvmState) : EvmState :=
  let s₁ := move s l.scratch l.rhs 128
  let s₂ := move s₁ (l.scratch+128) l.base 256
  let s₃ := move s₂ (l.scratch+384) l.lhs 128
  move s₃ (l.scratch+512) l.neg 256

def answered (l : Layout) (s : EvmState) (bit : Bool) :=
  Opening.returned s l.scratch 768 l.scratch 32 (pairingOutputWord bit)

def readBack (l : Layout) (s : EvmState) (bit : Bool) :=
  touchMemory (answered l (prepared l s) bit) l.scratch 32

def result (l : Layout) (s : EvmState) (bit : Bool) :=
  let t := readBack l s bit
  if bit then t else Solidity.reject t proofError

variable {l : Layout} {s : EvmState} {product : PairingProduct} {gas : ExternalGas}

private theorem read_transfer {s t : EvmState} {p n : Nat} {b : Bytes}
    (h : bytesAt t p n = b) (hm : s.memory = t.memory) :
    bytesAt s p n = b := by
  rw [bytesAt, hm]; exact h

theorem prepared_input (h : l.Fits) (s : EvmState) :
    bytesAt (prepared l s) l.scratch 768 = input l s := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  have frame := EcPairing.bytesAt_four_copyWithin s _ _ _ _ _ h₁ h₂ h₃ h₄
  have translated := read_transfer (s := prepared l s) frame (by kernel_rfl)
  rw [translated]
  rw [input,EcPairing.pairingFrame_two,← EcPairing.bytesAppend_four_left]
  simp only [bytesAppend_eq_append]

theorem prepared_frame (l : Layout) (s : EvmState) : Opening.Frame s (prepared l s) :=
  ⟨WorldEq.refl s,rfl,rfl⟩

theorem answered_len (l : Layout) (s : EvmState) (bit : Bool) :
    (answered l s bit).returndata.length = 32 := by
  rw [answered,Opening.returned_buffer,Array.length_toList,ByteArray.size_data]
  exact bytesNatBE_size _ _

theorem answered_word (l : Layout) (s : EvmState) (bit : Bool) :
    loadWord (answered l s bit).memory l.scratch = b2w bit := by
  cases bit with
  | false => exact EcPairing.loadWord_copyReturn_bytesNatBE_zero s.memory l.scratch
  | true => exact EcPairing.loadWord_copyReturn_bytesNatBE_one s.memory l.scratch

theorem readBack_frame (l : Layout) (s : EvmState) (bit : Bool) :
    Opening.Frame s (readBack l s bit) := by
  have fr := (prepared_frame l s).trans (Opening.returned_frame _ l.scratch 768 l.scratch 32
    (pairingOutputWord bit))
  exact ⟨fr.world,fr.env,fr.halted⟩

theorem result_world (l : Layout) (s : EvmState) (bit : Bool) :
    WorldEq s (result l s bit) := by
  have h := (readBack_frame l s bit).world
  cases bit <;> exact h

theorem result_revert (l : Layout) (s : EvmState) :
    ∃ bytes, (result l s false).halted = some (.revert,bytes) := ⟨_,rfl⟩

theorem picks (product : PairingProduct) :
    Opening.Picks product (Yul.pairingRelation product) :=
  EcPairing.find_pairing product

theorem word_nat {n : Nat} (h : n < 2^256) : (word n).toNat = n := Nat.mod_eq_of_lt h

theorem honest (h : l.Fits) (hv : pairingValidInput (bytesAt s l.scratch 768) = true) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [word Yul.pairingTwoPairGasScheduled,15,word l.scratch,768,word l.scratch,32] s
      (.ok [1] (answered l s (product (bytesAt s l.scratch 768)))) := by
  have hs : (word l.scratch).toNat = l.scratch := word_nat (by have := h.1; omega)
  have vw : (768 : U256).toNat = 768 := rfl
  have valid : (Yul.pairingRelation product).validInput
      (bytesAt s (word l.scratch).toNat (768 : U256).toNat) = true := by
    rw [show (Yul.pairingRelation product).validInput = pairingValidInput by rfl,hs,vw,hv]
  have output : (Yul.pairingRelation product).output
      (bytesAt s (word l.scratch).toNat (768 : U256).toNat) =
      some (pairingOutputWord (product (bytesAt s l.scratch 768))) := by
    rw [show (Yul.pairingRelation product).output = Yul.pairingOutput product by rfl,
      hs,vw,Yul.pairingOutput,ite_eq_left hv]
  have call := Opening.staticcall (gas := gas) (picks product) (word Yul.pairingTwoPairGasScheduled)
    (word l.scratch) 768 (word l.scratch) 32 valid output
  rw [hs,vw] at call
  exact call

#assert_axioms prepared_input [propext, Quot.sound] native []
#assert_axioms answered_word [propext, Quot.sound] native []
#assert_axioms result_world [propext] native []
#assert_axioms honest [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Final
