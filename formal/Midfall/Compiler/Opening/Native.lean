import Midfall.Compiler.Opening.Replay

/-!
The complete native multipoint opening for the checked program. The
only success hypotheses concern the earlier transcript reads. Native
grouping, fEval and final MSM preparation are consequences.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

open NativeSchedule (entry scale count Ordered mapPoint key)
open Midfall.Lowering.Stage (PcsReads pcsReads)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {ι : Inputs G} {u : Rename G} {vk : VerifyingKey FrR G}
    {codec : G1Codec G} {generator : G} {k : Tail G} {o : CertOut}
    {p : Program} {b : Bindings} {body : Source.Body} {fc : FieldConsts FrR}
    {raw : PcsReads FrR G} {t₂ t₃ : Transcript} {runtime : Bool}

def Chain (codec : G1Codec G) (fc : FieldConsts FrR) (n : Nat) (raw : PcsReads FrR G)
    (t₂ t₃ : Transcript) : Prop :=
  ∃ ta tb tc td te tf,
    (tmSqueezeChallenge (p := r)).run t₂ = .ok (raw.x1,ta) ∧
    (tmSqueezeChallenge (p := r)).run ta = .ok (raw.x2,tb) ∧
    (tmRead (hashableG1 codec)).run tb = .ok (raw.fCom,tc) ∧
    (tmSqueezeChallenge (p := r)).run tc = .ok (raw.x3raw,td) ∧
    raw.x3 = truncate fc.numBits raw.x3raw ∧
    ((List.range n).mapM (fun _ => tmRead (hashableFr (p := r)))).run td =
      .ok (raw.qEvalsOnX3,te) ∧
    (tmSqueezeChallenge (p := r)).run te = .ok (raw.x4,tf) ∧
    (tmRead (hashableG1 codec)).run tf = .ok (raw.pi,t₃)

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem chain {n : Nat} (h : (pcsReads codec fc Features.solidity n).run t₂ = .ok (raw,t₃)) :
    Chain codec fc n raw t₂ t₃ := by
  unfold pcsReads at h
  obtain ⟨_,ta,h₁,h⟩ := run_bind_ok h
  obtain ⟨_,tb,h₂,h⟩ := run_bind_ok h
  obtain ⟨_,tc,h₃,h⟩ := run_bind_ok h
  obtain ⟨_,td,h₄,h⟩ := run_bind_ok h
  obtain ⟨_,te,h₅,h⟩ := run_bind_ok h
  obtain ⟨_,tf,h₆,h⟩ := run_bind_ok h
  obtain ⟨_,_,h₇,h⟩ := run_bind_ok h
  cases h
  exact ⟨ta,tb,tc,td,te,tf,h₁,h₂,h₃,h₄,rfl,h₅,h₆,h₇⟩

def Program.v (p : Program) (vk : VerifyingKey FrR G) (o : CertOut) :=
  vTerm (nSets o.out.plan) (p.f vk o.out.plan)

def Correct (ι : Inputs G) (p : Program) (vk : VerifyingKey FrR G) (o : CertOut)
    (k : Tail G) (d : DualMSM FrR G G₂ Gₜ) : Prop :=
  d.left.eval = k.pi ∧ d.right.eval = sumPoint ι (p.rhs vk o.out.plan)

def Conforms (ι : Inputs G) (p : Program) (vk : VerifyingKey FrR G) (o : CertOut)
    (k : Tail G) (t₃ : Transcript) (e : Except Fault (DualMSM FrR G G₂ Gₜ × Transcript)) : Prop :=
  (Clean ι.scalar (p.gs vk o) ∧ ∃ d, e = .ok (d,t₃) ∧ Correct ι p vk o k d) ∨
  (¬Clean ι.scalar (p.gs vk o) ∧ ∃ err, e = .error err)

theorem Interprets.final (h : Interprets ι u vk o p P.g₁ k)
    {ms : Array (Msm G)} (hr : Relates ι ms p.joint.commitments) (hfc : fc.numBits = 255) :
    ∃ c v, MultiPrepare.finalCom Features.solidity fc ms k.fCom k.x4 = .ok c ∧
      MultiPrepare.vCalc Features.solidity fc k.qEvals ((p.f vk o.out.plan).eval ι.scalar) k.x4 =
        .ok v ∧ Correct ι p vk o k (dual (P := P) k.pi k.x3 v c) := by
  let l := o.out.plan
  obtain ⟨c,hc,hd⟩ := hr.finalCom hfc h.x4 (pn l.memory.fComMptr)
  rw [h.fCom] at hc
  have hv := vCalc hfc h.q h.n h.x4 (p.f vk l)
  refine ⟨c,_,hc,hv, (Denotes.base k.pi (.custom "π")).value,?_⟩
  have hp := correct_point (header l .g1Base) (pn l.memory.piMptr) (x3At l) (p.v vk o) hd
  rw [h.pi,h.base,h.x3] at hp
  exact hp.value

theorem Interprets.native (h : Interprets ι u vk o p P.g₁ (tailOf raw))
    (hc : Certificate vk o b body p) (hfc : fc.numBits = 255)
    (hr : (pcsReads codec fc Features.solidity (nSets o.out.plan)).run t₂ = .ok (raw,t₃))
    (runtime : Bool) :
    Conforms ι p vk o (tailOf raw) t₃
      ((multiPrepare (P := P) codec fc Features.solidity runtime (p.qs.map u.query)).run t₂) := by
  obtain ⟨ta,tb,tc,td,te,tf,h₁,h₂,h₃,h₄,hx₃,h₅,h₆,h₇⟩ := chain hr
  unfold multiPrepare
  by_cases hx : u.x = 0
  · obtain ⟨hd,e,hg⟩ := h.at_zero (P := P) hc hx
    exact .inr ⟨hd,e,failed (first_error (P := P) t₂ codec fc runtime h₁ h₂ hg)⟩
  obtain ⟨cm,ps,ms,hg,hb,hm⟩ := h.nonzero (P := P) hc hfc hx
  let aa : MultiPrepare.PhaseA FrR G := ⟨raw.x1,raw.x2,ms,p.fields ι,p.points u⟩
  have ha : (phaseA (P := P) codec fc Features.solidity runtime (p.qs.map u.query)).run t₂ =
      .ok (aa,tb) := first_ok (P := P) t₂ codec runtime h₁ h₂ hg hb
  have hs : nSets o.out.plan = aa.qEvalSets.size := by
    simp only [aa,Program.fields,Array.size_map,hc.shape.nevals]
  rw [hs] at h₅
  rw [through ha]
  have hev := h.fEval hc hx
  change Reflects _ _ _ (MultiPrepare.fEval aa.pointSets aa.qEvalSets raw.qEvalsOnX3
    aa.x2 raw.x3) at hev
  rw [hx₃] at hev
  rcases hev with ⟨hclean,hf⟩ | ⟨hbad,hf⟩
  · let bb : MultiPrepare.PhaseB FrR G :=
      ⟨raw.fCom,raw.x3raw,raw.x3,raw.qEvalsOnX3,(p.f vk o.out.plan).eval ι.scalar⟩
    have hB : (phaseB codec fc Features.solidity aa).run tb = .ok (bb,te) := by
      unfold bb
      rw [hx₃]
      exact second_ok (aa := aa) (fc := fc) h₃ h₄ h₅ hf
    obtain ⟨c,v,hc',hv,hcor⟩ := h.final (P := P) hm hfc
    have hC := third_ok (P := P) (aa := aa) (bb := bb) h₆ h₇ hc' hv
    rw [through hB,through hC]
    exact .inl ⟨hclean,_,rfl,hcor⟩
  · exact .inr ⟨hbad,_,failed (second_error (aa := aa) (fc := fc) h₃ h₄ h₅ hf)⟩

#assert_axioms Interprets.native [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
