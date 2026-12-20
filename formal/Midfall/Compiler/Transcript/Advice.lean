import Midfall.Compiler.Transcript.Pass

/-! Recover the actual phase-ordered commitments from the native scatter.
WellFormed contains exactly the order and challenge conditions used here. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}

variable {E : VerifierEnv r G₁ G₂ Gₜ} {vk : VerifyingKey FrR G₁}
  {t u v : Transcript} {tr : VerifierTrace FrR G₁}

abbrev Advice (G : Type) := List (List (Nat × G)) × List (Nat × FrR)


theorem phase_reads (hc : vk.cs.numChallenges = 0)
    {phs : List Phase} {row : List (Nat × G₁)} {out : Advice G₁}
    (he : (phs.foldlM (parseTraceAdvicePhase E vk) ([row], [])).run t = .ok (out,u)) :
    ∃ xs, out = ([row ++ List.zip (phs.flatMap (phaseCols vk.cs)) xs], []) ∧
      xs.length = (phs.flatMap (phaseCols vk.cs)).length ∧ Pass (hashableG1 E.g1) t xs u := by
  induction phs generalizing row t with
  | nil =>
    rw [List.foldlM_nil] at he
    cases he
    exact ⟨[], by simp, rfl, .nil _⟩
  | cons ph phs ih =>
    rw [List.foldlM_cons, parseTraceAdvicePhase_zero_eq E vk hc] at he
    obtain ⟨_, _, hstep, htail⟩ := run_bind_ok he
    obtain ⟨ys, _, hyr, rr⟩ := run_bind_ok hstep
    cases rr
    obtain ⟨xs,hout,hlen,hpass⟩ := ih htail
    have hyl : ys.toList.length = (phaseCols vk.cs ph).length :=
      Array.length_toList.trans (TranscriptRows.tmReadN_size _ _ hyr)
    refine ⟨ys.toList ++ xs, ?_, ?_, (Pass.many hyr).append hpass⟩
    · rw [hout, List.flatMap_cons, List.zip_append hyl.symm, List.append_assoc]
    · rw [List.flatMap_cons, List.length_append, List.length_append, hyl, hlen]

theorem read_advice {out : Advice G₁}
    (wf : vk.WellFormed Features.solidity)
    (he : (parseTraceAdvicePhases E vk).run t = .ok (out,u)) :
    ∃ xs, out = ([List.zip (List.range vk.cs.numAdviceColumns) xs], []) ∧
      xs.length = vk.cs.numAdviceColumns ∧ Pass (hashableG1 E.g1) t xs u := by
  obtain ⟨xs,ho,hn,hp⟩ := phase_reads (E := E) (row := []) (phs := vk.cs.phases)
    wf.singlePhase he
  have hf := advicePhaseColumnOrder_of_wellFormed wf
  unfold AdvicePhasesColumnOrder at hf
  rw [hf, List.nil_append] at ho
  rw [hf, List.length_range] at hn
  exact ⟨xs,ho,hn,hp⟩

def scatterAdvice (vk : VerifyingKey FrR G₁) (pairs : List (List (Nat × G₁))) :
    TranscriptM (Array (Array G₁)) :=
  pairs.foldlM (init := #[]) fun acc row => do
    let reads ← StateT.lift (scatterIndexed vk.cs.numAdviceColumns row
      "proofs/src/plonk/verifier.rs:118")
    pure (acc.push reads)

theorem scatter_advice {out : Advice G₁} {a : Array (Array G₁)}
    (wf : vk.WellFormed Features.solidity)
    (he : (parseTraceAdvicePhases E vk).run t = .ok (out,u))
    (ha : (scatterAdvice vk out.1).run u = .ok (a,v)) :
    Pass (hashableG1 E.g1) t (a.getD 0 #[]).toList v ∧
      (a.getD 0 #[]).size = vk.cs.numAdviceColumns ∧ out.2 = [] := by
  obtain ⟨xs, rfl, hn, hp⟩ := read_advice wf he
  simp only [scatterAdvice, List.foldlM_cons, List.foldlM_nil, scatterIndexed_zip_range _ _ hn,
    bind_pure] at ha
  cases ha
  change Pass _ t xs.toArray.toList u ∧ xs.toArray.size = _ ∧ _ = _
  exact ⟨by simpa using hp, by simpa using hn, rfl⟩

#assert_axioms phase_reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms scatter_advice [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
