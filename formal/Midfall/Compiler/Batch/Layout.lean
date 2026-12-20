import Midfall.Compiler.Final.Certificate
import Midfall.Compiler.Opening.GroupExec
import Midfall.Compiler.Decider.Native

/-! Memory bounds and exact byte effects for accumulator batching. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}


/-- The digest and both pairs come from the same plan as the terminal
pairing helper. The batch scratch region is live only before that helper. -/
structure Layout where
  result : Final.Layout
  ptr : Nat
  digest : Nat
  left : Nat
  right : Nat

def layout (l : Vm.Plan) : Layout :=
  ⟨Final.layout l,l.memory.accumulatorPairingBatchMptr,
   pn l.memory.vkMptr + 32 * VkHeaderSlot.vkDigest.word,
   pn l.memory.accLhsMptr,pn l.memory.accRhsMptr⟩

abbrev Apart (p n q m : Nat) := p+n ≤ q ∨ q+m ≤ p

def Safe (l : Layout) (q n : Nat) : Prop :=
  q+n ≤ 2^256 ∧ Apart q n l.ptr 576

instance (l : Layout) (q n : Nat) : Decidable (Safe l q n) := by
  unfold Safe Apart
  infer_instance

def Fits (l : Layout) : Prop :=
  l.ptr + 576 ≤ 2^256 ∧ Safe l l.digest 32 ∧
  Safe l l.result.lhs 128 ∧ Safe l l.result.rhs 128 ∧
  Safe l l.left 128 ∧ Safe l l.right 128 ∧
  Safe l l.result.base 256 ∧ Safe l l.result.neg 256 ∧
  Apart l.result.lhs 128 l.result.rhs 128 ∧
  Apart l.left 128 l.result.rhs 128 ∧
  Apart l.result.base 256 l.result.rhs 128 ∧
  Apart l.result.base 256 l.result.lhs 128 ∧
  Apart l.result.neg 256 l.result.rhs 128 ∧
  Apart l.result.neg 256 l.result.lhs 128

instance (l : Layout) : Decidable (Fits l) := by
  unfold Fits Apart
  infer_instance


variable {l : Layout} {V : VEnv (Dialect c gas)} {f : FunEnv (Dialect c gas)}

/-- Values at the boundary between KZG opening and batching. -/
structure Live (codec : G1Codec G) (l : Layout) (s : EvmState) (digest : Word256)
    (x y left right : G) : Prop where
  key : loadWord s.memory l.digest = digest
  lhs : bytesAt s l.result.lhs 128 = codec.toEip x
  rhs : bytesAt s l.result.rhs 128 = codec.toEip y
  accLhs : bytesAt s l.left 128 = codec.toEip left
  accRhs : bytesAt s l.right 128 = codec.toEip right

theorem store_out (s : EvmState) (p : Nat) (w : U256) : Outside s (store s p w) p 32 := by
  intro i hi
  exact ite_eq_right (show ¬(p ≤ i ∧ i < p+32) by omega)

theorem copy_out (s : EvmState) (p q : Nat) : Outside s (copy s p q) p 128 := by
  intro i hi
  exact ite_eq_right (show ¬(p ≤ i ∧ i < p+128) by omega)

theorem store_read (s : EvmState) (p : Nat) (w : U256) :
    bytesAt (store s p w) p 32 = wordToBytesBE w := by
  change ByteArray.mk (readBytes (storeWord s.memory p w) p 32).toArray = _
  rw [LoweringV3.PcsRows.readBytes_storeWord_32,Array.toArray_toList, bytesNatBE_eq_natToBytesBE]
  rfl

theorem outside_append (h : Outside s t p n) (k : Outside t u (p+n) m) :
    Outside s u p (n+m) :=
  fun i hi => (k i (by omega)).trans (h i (by omega))

theorem append_copy {xs ys : Bytes} (h : bytesAt s p n = xs) (k : bytesAt s q 128 = ys) :
    bytesAt (copy s (p+n) q) p (n+128) = xs ++ ys := by
  rw [bytesAt_add,copy_read,(copy_out s (p+n) q).bytes (Or.inl (le_refl _)),h,k]


#assert_axioms store_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms append_copy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
