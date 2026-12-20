import Midfall.Compiler.At
import Midfall.Compiler.NativeSchedule.Bridge

/-! The native input and transport results at the successful Solidity
compiler boundary. In particular coverage of accepted proofs is a
conclusion, including for keys emitted in Direct mode. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}

theorem Certified.accepted (h : Certified gi m art)
    (hc : gi.E.g1.compressedRoundtrip) : AcceptedWire (renderOf gi art.output) :=
  NativeSchedule.accepted_wire _ h.schedule h.common.shape.wf hc

theorem Certified.transport (h : Certified gi m art)
    (hc : G1CodecLaws gi.E.g1) : Transport (renderOf gi art.output) :=
  NativeSchedule.transport _ h.schedule h.common.shape.wf h.common.wire hc

theorem Certified.preimage (h : Certified gi m art)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (cd : Bytes) :
    let R := renderOf gi art.output
    LeanAccepts R keccak256 cd ↔ ∃ π u, u.size = gi.cfg.numInstances ∧
      LoweringV3.calldataOfV3 R π u = .ok cd ∧ nativeOK R π u :=
  raw_iff_exists_native _ h.common.wire hc cd

theorem pair_wire {fuel : Nat} {x y : Artifact}
    (h : pair fuel gi = some (x,y)) (hc : G1CodecLaws gi.E.g1)
    (π : Bytes) (u : Array (Fr r)) (hn : u.size = gi.cfg.numInstances) :
    let X := renderOf gi x.output
    let Y := renderOf gi y.output
    nativeOK X π u ↔ ∃ cd, LoweringV3.calldataOfV3 X π u = .ok cd ∧
      LoweringV3.calldataOfV3 Y π u = .ok cd ∧
      LeanAccepts X keccak256 cd ∧ LeanAccepts Y keccak256 cd := by
  obtain ⟨hx, _, enc, ha⟩ := pair_ok h
  dsimp only
  rw [hx.transport hc π u hn]
  constructor
  · rintro ⟨cd, he, hcd⟩
    exact ⟨cd, he, (enc π u).symm.trans he, hcd, (ha cd).mp hcd⟩
  · rintro ⟨cd, he, _, hcd, _⟩
    exact ⟨cd, he, hcd⟩

#assert_axioms Certified.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_wire [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
