import Midfall.Compiler.Opening.External

/-!
A one-pair EIP-2537 G1MSM checks its point even with scalar zero. Prove
this on the byte-level precompile definitions. The scalar argument of the
singleton parsing lemma may be any 32-byte string.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)

def Valid (b : Bytes) : Prop :=
  ∃ pt, g1Of? b = some pt ∧ g1PointMsmValid pt = true

theorem append_eq (a b : Bytes) : bytesAppend a b = a ++ b := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  rfl

theorem singleton_pairs (pb sb : Bytes) (hp : pb.size = 128) (hs : sb.size = 32) :
    g1MsmPairs? (bytesAppend pb sb) =
      (g1Of? pb).map fun p => [(p, bytesToNatBE sb)] := by
  have hsize : (pb ++ sb).size = 160 := by rw [ByteArray.size_append, hp, hs]
  have left : bytesTake (pb ++ sb) 0 Yul.g1Bytes = some pb := by
    rw [Midfall.Lowering.bytesTake_append_left (by rw [hp]; decide)]
    exact bytesTake_whole_of_size hp
  have right : bytesTake (pb ++ sb) (0 + Yul.g1Bytes) Yul.frBytes = some sb := by
    rw [Midfall.Lowering.bytesTake_append_right (by rw [hp]; decide), hp]
    exact bytesTake_whole_of_size hs
  rw [append_eq, g1MsmPairs?, hsize,
    ite_eq_right (by decide : ¬ (160 == 0 || 160 % Yul.g1MsmPairBytes != 0) = true)]
  rw [show 160 / Yul.g1MsmPairBytes = 0+1 by decide, g1MsmPairs?.go, left, right]
  dsimp only
  cases g1Of? pb <;> rfl

theorem singleton_valid (pb sb : Bytes) (hp : pb.size = 128) (hs : sb.size = 32) :
    g1MsmValidInput (bytesAppend pb sb) = true ↔
      ∃ pt, g1Of? pb = some pt ∧ g1PointMsmValid pt = true := by
  rw [g1MsmValidInput, singleton_pairs pb sb hp hs]
  cases h : g1Of? pb <;> simp

theorem valid_output {b : Bytes} (h : g1MsmValidInput b = true) :
    ∃ result, g1MsmOutput b = some result := by
  unfold g1MsmValidInput at h
  unfold g1MsmOutput
  split at h
  · contradiction
  · rename_i ps he
    rw [he]
    exact ⟨_,ite_eq_left h⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {codec : G1Codec G₁} {c₂ : G2Enc G₂} {product : PairingProduct}

theorem valid_iff_decode (holds : Eip2537.Holds (P := P) codec c₂ product)
    {b : Bytes} (hb : b.size = 128) :
    Valid b ↔ ∃ Q, codec.ofEip? b = some Q ∧ codec.toEip Q = b := by
  constructor
  · exact holds.g1Decodes b (by rw [hb]; decide)
  · rintro ⟨Q,_,rfl⟩
    exact holds.g1Valid Q

#assert_axioms singleton_pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms singleton_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms valid_output [propext] native []
#assert_axioms valid_iff_decode [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
