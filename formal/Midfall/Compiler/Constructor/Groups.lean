import Midfall.Compiler.Constructor.Relations

/-!
Derive the G1 addition and scalar-multiplication answers from the
public byte-level agreement. Both routes to the doubled generator
must return the very same canonical encoded point.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {product : PairingProduct}


abbrev Honest (gi : GenInput r G₁ G₂ Gₜ) (product : PairingProduct) :=
  Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product

theorem gsmul_two (x : G₁) : gsmul (2:Fr r) x = x*x := by
  rw [gsmul,two_smul]
  rfl

theorem accepted_msm {b out : Bytes} (h : Yul.g1MsmOutput b = some out) :
    Yul.g1MsmRelation.validInput b = true ∧ Yul.g1MsmRelation.output b = some out := by
  refine ⟨?_,h⟩
  change Yul.g1MsmValidInput b = true
  unfold Yul.g1MsmOutput at h
  split at h
  · rename_i ps he
    split at h
    · rwa [Yul.g1MsmValidInput,he]
    · cases h
  · cases h

theorem singleton_scalar_frame (pt : Bytes) :
    Yul.g1MsmFrame [(pt,frToInputBE (2:Fr r))] = pt ++ bytesNatBE 2 32 := by
  simp only [Yul.g1MsmFrame,List.foldl_cons,List.foldl_nil,
    bytesAppend_eq_append,frToInputBE,two_val,bytesNatBE_eq_natToBytesBE]
  exact ByteArray.empty_append

namespace Probe

variable (l : Layout) (ha : Aligned gi) (hc : Honest gi product)
include ha hc

theorem addZero_answered : addZero.Answered l product := by
  have hh := hc.g1Add 1 1
  rw [one_mul,ha.1,Yul.g1AddFrame,bytesAppend_eq_append,← zeros_add] at hh
  exact Accepted.answered (show addZero.Accepted l Yul.g1AddRelation from Opening.accepted_add hh)
    rfl (Opening.picks_add product) rfl

theorem addGen_answered : addGen.Answered l product := by
  have hh := hc.g1Add P.g₁ P.g₁
  rw [ha.2.2.2.1,ha.2.1,Yul.g1AddFrame,bytesAppend_eq_append,← words_append] at hh
  exact Accepted.answered (show addGen.Accepted l Yul.g1AddRelation from Opening.accepted_add hh)
    rfl (Opening.picks_add product) rfl

theorem scaleGen_answered : scaleGen.Answered l product := by
  have hh := hc.g1Msm1 P.g₁ (2:Fr r)
  rw [gsmul_two,ha.2.2.2.1,ha.2.1,singleton_scalar_frame,← words_snoc] at hh
  exact Accepted.answered (show scaleGen.Accepted l Yul.g1MsmRelation from accepted_msm hh)
    rfl (Opening.picks_msm product) rfl

#assert_axioms addZero_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms addGen_answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms scaleGen_answered [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
