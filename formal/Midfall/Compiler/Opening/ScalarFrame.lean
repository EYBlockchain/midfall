import Midfall.Compiler.Opening.External
import Midfall.Compiler.DirectYul

/-!
Construct the EIP-198 inversion frame and execute its honest call. Both the
literal scalar helper and the parameterised batch helper use these six
stores. All address arithmetic is bounded at the actual scratch pointer.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


open Midfall.LoweringV3
open Direct (word num number_eval)
open YulSemantics (lookupFun hoist)

variable {c : ExternalCalls} {gas : ExternalGas} {V : VEnv (Dialect c gas)}
  {f : FunEnv (Dialect c gas)} {s : EvmState} {p : Nat}


theorem word_val {n : Nat} (h : n < 2^256) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem frame_store {ptr : String} (k : Nat) {e : Expr} {w : U256}
    (hp : VEnv.get V ptr = some (word p)) (hb : p + k < 2^256)
    (hv : EvalExpr (Dialect c gas) f V s e (.vals [w] s)) :
    ExecStmt (Dialect c gas) f V s
      (.exprStmt (.builtin .mstore [.builtin .add [.var ptr, num k],e])) V
      (store s (p+k) w) .normal := by
  have hadd : EvalExpr (Dialect c gas) f V s (.builtin .add [.var ptr, num k])
      (.vals [word p + word k] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ _))
      (Step.var hp)) rfl
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hv) hadd) ?_)
  have he := LoweringV2.pfxOkMstore (c := c) (g := gas) (st := s) (word p + word k) w
  rw [BitVec.toNat_add,word_val (n := p) (by omega), word_val (n := k) (by omega),
    Nat.mod_eq_of_lt hb] at he
  exact he

def frameState (s : EvmState) (p : Nat) (x : U256) : EvmState :=
  store (store (store (store (store (store s p 32)
    (p+32) 32) (p+64) 32) (p+96) x) (p+128) (word (r-2))) (p+160) (word r)

theorem frame_stores {ptr : String} {x : U256} {base fr : Expr}
    (hp : VEnv.get V ptr = some (word p)) (hb : p + 192 < 2^256)
    (hx : ∀ s, EvalExpr (Dialect c gas) f V s base (.vals [x] s))
    (hr : ∀ s, EvalExpr (Dialect c gas) f V s fr (.vals [word r] s)) :
    ExecStmts (Dialect c gas) f V s
      (GenAst.modexpFrameStores ptr base fr Generator.templateConstantsDefault) V
      (frameState s p x) .normal := by
  have sub (u : EvmState) : EvalExpr (Dialect c gas) f V u (.builtin .sub [fr,num 2])
      (.vals [word (r-2)] u) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ _))
      (hr _)) rfl
  exact Step.seqCons (frame_store 0 hp (by omega) (number_eval _ _ _ 32))
    (Step.seqCons (frame_store 32 hp (by omega) (number_eval _ _ _ 32))
    (Step.seqCons (frame_store 64 hp (by omega) (number_eval _ _ _ 32))
    (Step.seqCons (frame_store 96 hp (by omega) (hx _))
    (Step.seqCons (frame_store 128 hp (by omega) (sub _))
    (Step.seqCons (frame_store 160 hp (by omega) (hr _)) Step.seqNil)))))

theorem frameState_memory (s : EvmState) (p : Nat) (x : U256) :
    (frameState s p x).memory = ScalarInv.mxMem s.memory p x := rfl

theorem frameState_frame (s : EvmState) (p : Nat) (x : U256) :
    Frame s (frameState s p x) := ⟨(Frame.refl s).world, rfl, rfl⟩

theorem frameState_outside (s : EvmState) (p : Nat) (x : U256) :
    Outside s (frameState s p x) p 192 := ModexpGeneral.mxMem_outside s.memory p x


open Vm.Execution (r_bound)

def inverseBytes (x : Fr r) : Bytes := Yul.bytesNatBE (x⁻¹).val 32

theorem inverse_output (s : EvmState) (p : Nat) (x : Fr r) (hx : x ≠ 0) :
    Yul.modexpOutput (bytesAt (frameState s p (frWord x)) p 192) = some (inverseBytes x) := by
  have hx0 : 0 < (frWord x).toNat := by
    rw [frWord_toNat r_bound]
    exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).mpr hx)
  have h := ModexpGeneral.mxMem_modexpOutput s.memory p (frWord x) hx0
    (frWord_toNat_lt r_bound x)
  change Yul.modexpOutput (bytesAt (frameState s p (frWord x)) p 192) =
    some (inverseBytes ((frWord x).toNat : Fr r)) at h
  rwa [natCast_frWord_toNat r_bound] at h

def inverseState (s : EvmState) (p : Nat) (x : Fr r) : EvmState :=
  returned (frameState s p (frWord x)) p 192 p 32 (inverseBytes x)

theorem inverseState_frame (s : EvmState) (p : Nat) (x : Fr r) :
    Frame s (inverseState s p x) :=
  (frameState_frame s p _).trans (returned_frame ..)

theorem inverseState_outside (s : EvmState) (p : Nat) (x : Fr r) :
    Outside s (inverseState s p x) p 192 := by
  intro a ha
  exact (returned_outside (frameState s p (frWord x)) p 192 p 32 (inverseBytes x) a
    (by omega)).trans (frameState_outside s p _ a ha)

theorem inverseState_word (s : EvmState) (p : Nat) (x : Fr r) :
    loadWord (inverseState s p x).memory p = frWord x⁻¹ :=
  ModexpGeneral.loadWord_copyReturn_bytesNatBE (frameState s p (frWord x)).memory p
    (x⁻¹).val (Nat.lt_trans (ZMod.val_lt _) r_bound)

theorem inverseState_size (s : EvmState) (p : Nat) (x : Fr r) :
    (inverseState s p x).returndata.length = 32 := by
  rw [inverseState, returned_buffer, Array.length_toList, ByteArray.size_data]
  exact bytesNatBE_size _ _

theorem staticcall_nat {product : PairingProduct} {rel : Yul.ExternalCallRelation} {b : Bytes}
    (hp : Picks product rel) (gasN : Nat) {i n o k : Nat}
    (hi : i < 2^256) (hn : n < 2^256) (ho : o < 2^256) (hk : k < 2^256)
    (hv : rel.validInput (bytesAt s i n) = true) (hout : rel.output (bytesAt s i n) = some b) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [word gasN,rel.address,word i,word n,word o,word k] s (.ok [1] (returned s i n o k b)) := by
  have h := staticcall (gas := gas) (s := s) (b := b) hp
    (word gasN) (word i) (word n) (word o) (word k)
  rw [word_val hi,word_val hn,word_val ho,word_val hk] at h
  exact h hv hout

theorem accepted_modexp {i o : Bytes} (h : Yul.modexpOutput i = some o) :
    Yul.modexpRelation.validInput i = true ∧ Yul.modexpRelation.output i = some o :=
  ⟨ModexpGeneral.modexpValidInput_of_output_some h,h⟩

theorem inverse_staticcall {product : PairingProduct} {x : Fr r}
    {V : VEnv (Dialect (callsOf product) gas)} {f : FunEnv (Dialect (callsOf product) gas)}
    {ptr : String} (gasN : Nat) (hp : VEnv.get V ptr = some (word p))
    (hb : p+192 < 2^256) (hx : x ≠ 0) :
    EvalExpr (Dialect (callsOf product) gas) f V (frameState s p (frWord x))
      (.builtin .staticcall [num gasN, num 5, .var ptr, num 192, .var ptr, num 32])
      (.vals [1] (inverseState s p x)) := by
  have ho := inverse_output s p x hx
  have hv := accepted_modexp ho
  have hs := staticcall_nat (gas := gas) (s := frameState s p (frWord x)) (b := inverseBytes x)
    (i := p) (n := 192) (o := p) (k := 32) (picks_modexp product) gasN
    (by omega) (by decide) (by omega) (by decide) hv.1 hv.2
  exact Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 32)) (Step.var hp))
      (number_eval _ _ _ 192)) (Step.var hp)) (number_eval _ _ _ 5)) (number_eval _ _ _ gasN)) hs

#assert_axioms frame_stores [propext, Quot.sound] native []
#assert_axioms inverse_staticcall [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
