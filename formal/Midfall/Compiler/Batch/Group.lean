import Midfall.Compiler.Batch.Hash
import Midfall.Compiler.Constructor.Groups
import Midfall.Compiler.Transcript.Buffer

/-! The one-term G1MSM and G1ADD calls for a single side of the batch. -/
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

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}

variable [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {x y : G} {src dst : Nat}

def record (s : EvmState) (p src : Nat) (a : Fr r) :=
  store (copy s p src) (p+128) (frWord a)

def scaled (codec : G1Codec G) (s : EvmState) (p src : Nat) (a : Fr r) (x : G) :=
  returned (record s p src a) p 160 p 128 (codec.toEip (gsmul a x))

def addition (codec : G1Codec G) (s : EvmState) (p src dst : Nat) (a : Fr r) (x : G) :=
  copy (scaled codec s p src a x) (p+128) dst

def mixed (codec : G1Codec G) (s : EvmState) (p src dst : Nat) (a : Fr r) (x y : G) :=
  returned (addition codec s p src dst a x) p 256 dst 128 (codec.toEip (y * gsmul a x))

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem record_read (hx : bytesAt s src 128 = codec.toEip x) :
    bytesAt (record s p src a) p 160 = g1MsmFrame [(codec.toEip x,frToInputBE a)] := by
  rw [show (160 : Nat) = 128+32 from rfl,bytesAt_add,record,store_read,
    (store_out _ (p+128) _).bytes (Or.inl (le_refl _)),copy_read,hx,Parser.fr_input]
  simp only [g1MsmFrame,List.foldl_cons,List.foldl_nil,bytesAppend_eq_append]
  exact ByteArray.empty_append.symm

theorem scale_call (hc : Curve codec) (hp : p < 2^256) (hx : bytesAt s src 128 = codec.toEip x) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [word 12000,word 12,word p,word 160,word p,word 128] (record s p src a)
      (.ok [1] (scaled codec s p src a x)) := by
  have hm := Constructor.accepted_msm (hc.mul x a)
  rw [← record_read (p := p) hx] at hm
  exact Opening.staticcall_nat (Opening.picks_msm product) 12000 hp (by decide) hp (by decide)
    hm.1 hm.2

theorem scale_frame (codec : G1Codec G) (s : EvmState) (p src : Nat) (a : Fr r) (x : G) :
    Outside s (scaled codec s p src a x) p 160 := by
  have hf := outside_append (copy_out s p src) (store_out _ _ (frWord a))
  intro i hi
  exact (returned_outside _ p 160 p 128 _ i (by omega)).trans (hf i hi)

theorem add_read (hc : Curve codec) (hy : bytesAt s dst 128 = codec.toEip y)
    (sep : Apart dst 128 p 160) :
    bytesAt (addition codec s p src dst a x) p 256 =
      g1AddFrame (codec.toEip (gsmul a x)) (codec.toEip y) := by
  have hm : bytesAt (scaled codec s p src a x) p 128 = codec.toEip (gsmul a x) :=
    returned_bytes _ _ _ _ _ (hc.width _)
  rw [g1AddFrame,bytesAppend_eq_append]
  exact append_copy hm (((scale_frame codec s p src a x).bytes sep).trans hy)

omit [Module (ZMod r) (Additive G)] in
theorem swap (x y : G) : x * y = y * x := by
  exact congrArg Additive.toMul (add_comm (Additive.ofMul x) (Additive.ofMul y))

theorem add_call (hc : Curve codec) (hp : p < 2^256) (hd : dst < 2^256)
    (hy : bytesAt s dst 128 = codec.toEip y) (sep : Apart dst 128 p 160) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [word 375,word 11,word p,word 256,word dst,word 128] (addition codec s p src dst a x)
      (.ok [1] (mixed codec s p src dst a x y)) := by
  have ha := Opening.accepted_add (hc.add (gsmul a x) y)
  rw [← add_read (src := src) hc hy sep, swap (gsmul a x) y] at ha
  exact Opening.staticcall_nat (Opening.picks_add product) 375 hp (by decide) hd (by decide)
    ha.1 ha.2

theorem mix_frame (codec : G1Codec G) (s : EvmState) (p src dst : Nat) (a : Fr r) (x y : G) :
    Frame s (mixed codec s p src dst a x y) := by
  have hm : Frame s (scaled codec s p src a x) :=
    Frame.trans (t := record s p src a) ⟨WorldEq.refl s,rfl,rfl⟩ (returned_frame ..)
  exact hm.trans (Frame.trans (t := addition codec s p src dst a x)
    ⟨WorldEq.refl _,rfl,rfl⟩ (returned_frame ..))

theorem mix_other (codec : G1Codec G) (s : EvmState) (p src dst : Nat) (a : Fr r) (x y : G)
    (hs : Apart q n p 256) (hd : Apart q n dst 128) :
    bytesAt (mixed codec s p src dst a x y) q n = bytesAt s q n := by
  unfold Apart at hs
  exact ((returned_outside _ p 256 dst 128 _).bytes hd).trans
    (((copy_out (scaled codec s p src a x) (p+128) dst).bytes (by omega)).trans
      ((scale_frame codec s p src a x).bytes (by omega)))


#assert_axioms record_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms scale_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms swap [propext, Classical.choice, Quot.sound] native []
#assert_axioms add_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms mix_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms mix_other [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
