import Midfall.Compiler.Coverage.Vm.WideWorld

/-! Recover the challenge from the opening transcript seen by every successful snapshot. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

abbrev Tune := VerifierEnv r G₁z G2fold G₁z
abbrev Key := VerifyingKey (Fr r) G₁z
abbrev Message := Msg (Fr r) G₁z
abbrev Snap := Snapshot r G₁z G2fold G₁z
variable {E : Tune} {vk : Key} {ms : List Message} {inst : Array (Fr r)} {S : Snap}

def readPoint (E : Tune) (vk : Key) (inst : Array (Fr r)) (tr : Transcript) :
    Except Fault (Fr r) := do
  let (v,t) ← (parseTrace E.g1 Features.solidity vk #[#[1]] #[#[inst]]).run tr
  let (w,_) ← (Verifier.readAlgebra E.g1 Features.solidity vk
    v.permutations v.lookups v.trashcans 1 1 #[#[inst]]).run t
  return w.x

theorem projection (h : snapshotOf E keccak256 vk inst ms none = .ok S) :
    ∃ tr, snapshotAlgebraRun E keccak256 vk inst ms = .ok (S.toSnapAlgebra,tr) := by
  unfold snapshotOf at h
  obtain ⟨⟨s,t⟩,hp,h⟩ := Midfall.Generator.Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Midfall.Generator.Certified.cert_except_bind_ok h
  cases h
  obtain ⟨s4,t2,hq,hp⟩ := snapshotPcsRun_queries _ _ _ _ _ _ _ hp
  obtain ⟨s3,hl,hq⟩ := snapshotQueriesRun_lagrange _ _ _ _ _ _ _ hq
  obtain ⟨s2,ha,hl⟩ := snapshotLagrangeRun_algebra _ _ _ _ _ _ _ hl
  obtain ⟨_,_,hl⟩ := Midfall.Generator.Certified.cert_except_bind_ok hl
  cases hl
  obtain ⟨_,_,hq⟩ := Midfall.Generator.Certified.cert_except_bind_ok hq
  cases hq
  obtain ⟨⟨_,_⟩,_,hp⟩ := Midfall.Generator.Certified.cert_except_bind_ok hp
  obtain ⟨⟨_,_⟩,_,hp⟩ := Midfall.Generator.Certified.cert_except_bind_ok hp
  obtain ⟨⟨_,_⟩,_,hp⟩ := Midfall.Generator.Certified.cert_except_bind_ok hp
  cases hp
  exact ⟨t2,ha⟩

theorem opening (h : snapshotOf E keccak256 vk inst ms none = .ok S) :
    readPoint E vk inst (transcriptOf E keccak256 ms) = .ok S.alg.x := by
  obtain ⟨tr,htr⟩ := projection h
  obtain ⟨t1,ht,hr⟩ := snapshotAlgebraRun_readAlgebra _ _ _ _ _ _ _ htr
  have hp := snapshotTraceRun_parseTrace _ _ _ _ _ _ _ ht
  change (parseTrace E.g1 Features.solidity vk #[#[1]] #[#[inst]]).run
    (transcriptOf E keccak256 ms) = .ok (S.trace,t1) at hp
  change (Verifier.readAlgebra E.g1 Features.solidity vk S.trace.permutations S.trace.lookups
    S.trace.trashcans 1 1 #[#[inst]]).run t1 = .ok (S.alg,tr) at hr
  rw [readPoint,hp]
  simp only [bind,Except.bind,hr]
  rfl

#assert_axioms projection [propext, Classical.choice, Quot.sound] native []
#assert_axioms opening [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
