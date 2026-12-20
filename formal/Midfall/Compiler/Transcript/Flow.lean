import Midfall.Compiler.Transcript.Events

/-! Native sequential semantics of the entire parser run, including the
relative order of beta, gamma and each interleaved helper/accumulator. -/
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



set_option maxHeartbeats 1400000 in
theorem trace_flow (E : VerifierEnv r G₁ G₂ Gₜ)
    (hf : vk.WellFormed Features.solidity) (hnc : 2 = vk.cs.numInstanceColumns)
    (he : (parseTrace E.g1 Features.solidity vk (committedShape (G₁ := G₁))
      (instanceShape inst)).run t = .ok (tr,u)) :
    Flow E.g1 (boot E.g1 vk inst t) (traceEvents tr) u ∧
      (advice tr).length = vk.cs.numAdviceColumns := by
  unfold parseTrace at he
  simp only [Features.solidity, ite_true] at he
  rw [ite_eq_right (by simp [committedShape]), ite_eq_right (by simp [committedShape]),
    ite_eq_right (by simp [committedShape, instanceShape, hnc])] at he
  change (parseTraceWireBody E vk inst).run t = .ok (tr,u) at he
  unfold parseTraceWireBody at he
  obtain ⟨_, _, h₀, h₁⟩ := run_bind_ok he
  obtain ⟨_, _, hc, h₂⟩ := run_bind_ok h₁
  obtain ⟨_, _, hp, h₃⟩ := run_bind_ok h₂
  have hb := boot_eq (inst := inst) (g1 := E.g1) (vk := vk) h₀ hc hp
  obtain ⟨ps, _, hph, h₄⟩ := run_bind_ok h₃
  obtain ⟨as, _, hsc, h₅⟩ := run_bind_ok h₄
  obtain ⟨ch, _, hch, h₆⟩ := run_bind_ok h₅
  obtain ⟨_, rfl⟩ := lift_run_ok_iff.mp hch
  obtain ⟨θ, _, hθ, h₇⟩ := run_bind_ok h₆
  obtain ⟨multiples, _, hm, h₈⟩ := run_bind_ok h₇
  obtain ⟨β, _, hβ, h₉⟩ := run_bind_ok h₈
  obtain ⟨γ, _, hγ, h₁₀⟩ := run_bind_ok h₉
  obtain ⟨perms, _, hperm, h₁₁⟩ := run_bind_ok h₁₀
  obtain ⟨lookups, _, hl, h₁₂⟩ := run_bind_ok h₁₁
  obtain ⟨trashChallenge, _, htc, h₁₃⟩ := run_bind_ok h₁₂
  obtain ⟨trash, _, ht, h₁₄⟩ := run_bind_ok h₁₃
  obtain ⟨y, _, hy, h₁₅⟩ := run_bind_ok h₁₄
  cases h₁₅
  obtain ⟨adv, length, _⟩ := scatter_advice (E := E) hf hph hsc
  obtain ⟨row,rfl,mult⟩ := multiplicities_pass (E := E) (vk := vk) hm
  obtain ⟨groups, retained⟩ := lookup_pass (E := E) (row := row) hl
  have perms' := products_pass (E := E) hf.chunkLenPositive hperm
  have trash' := trash_pass (E := E) (vk := vk) ht
  rw [← retained] at mult
  rw [hb] at adv
  refine ⟨?_, Array.length_toList.trans length⟩
  exact adv.points.append (.squeeze hθ (mult.points.append (.squeeze hβ (.squeeze hγ
    (perms'.points.append (groups.points.append (.squeeze htc
      (trash'.points.append (.squeeze hy (.nil _))))))))))

variable {x : SnapXcript r G₁} {t₁ t₂ t₃ : Transcript}

theorem Reads.flow (hr : Reads R inst ms x t₁ t₂ t₃)
    (hf : R.vk.WellFormed Features.solidity) (hnc : R.vk.cs.numInstanceColumns = 2)
    (hcs : Weights.Readable R.vk.cs) :
    Flow R.E.g1 (boot R.E.g1 R.vk inst (transcriptOf R.E keccak256 ms))
      (events R.vk x) t₃ ∧
    (advice x.trace).length = R.vk.cs.numAdviceColumns ∧
      x.r.x3 = truncate R.E.field.numBits x.r.x3raw ∧ x.r.qEvalsOnX3.length = R.nSets := by
  obtain ⟨hp,hn⟩ := trace_flow R.E hf hnc.symm (inst := inst) hr.parse
  obtain ⟨u,v,hl,hs,he⟩ := Weights.evaluations_pass hcs hr.parse hr.algebra
  obtain ⟨ht,h3,hq⟩ := tail_events hr.openings
  have ha : Flow R.E.g1 t₁ (algebraEvents R.vk x.alg) t₂ :=
    hl.points.append (.squeeze hs he.scalars)
  exact ⟨hp.append (ha.append ht), hn, h3, hq⟩

#assert_axioms trace_flow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reads.flow [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
