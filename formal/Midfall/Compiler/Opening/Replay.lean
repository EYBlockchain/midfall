import Midfall.Compiler.Opening.GroupPhase

/-!
Reconnect the staged reads to the unmodified native phases. The two
fallible algebraic boundaries are kept in order. A grouping error
occurs before the F commitment is read. An interpolation error occurs
before the x4 squeeze. In either case there is no native success.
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

theorem through {A B : Type} {f : TranscriptM A} {g : A → TranscriptM B}
    {t t' : Transcript} {a : A} (h : f.run t = .ok (a,t')) :
    (f >>= g).run t = (g a).run t' := by
  rw [StateT.run_bind,h]
  rfl

theorem failed {A B : Type} {f : TranscriptM A} {g : A → TranscriptM B}
    {t : Transcript} {e : Fault} (h : f.run t = .error e) :
    (f >>= g).run t = .error e := by
  rw [StateT.run_bind,h]
  rfl

theorem through_lift {A B : Type} {v : Except Fault A} {g : A → TranscriptM B}
    {a : A} (h : v = .ok a) (t : Transcript) :
    (StateT.lift v >>= g).run t = (g a).run t :=
  through (LoweringV3.lift_run_ok_iff.mpr ⟨h,rfl⟩)

theorem failed_lift {A B : Type} {v : Except Fault A} {g : A → TranscriptM B}
    {e : Fault} (h : v = .error e) (t : Transcript) :
    (StateT.lift v >>= g).run t = .error e := by
  rw [h]
  rfl

variable {qs : Array (Query G)} {x1 x2 x3raw x4 : FrR}
    {ta tb tc td te tf tg : Transcript} {e : Fault}
    {cm : Array (Data G)} {ps ps' ys : Sets} {ms : Array (Msm G)}

theorem first_error (t : Transcript) (codec : G1Codec G) (fc : FieldConsts FrR)
    (runtime : Bool) (h1 : (tmSqueezeChallenge (p := r)).run t = .ok (x1,ta))
    (h2 : (tmSqueezeChallenge (p := r)).run ta = .ok (x2,tb))
    (hg : constructIntermediateSets (kzgCommitBeq (P := P)) qs = .error e) :
    (phaseA (P := P) codec fc Features.solidity runtime qs).run t = .error e := by
  unfold phaseA
  simp only [show Features.solidity.outerFewerPointSets = false from rfl,
    Bool.false_and,Bool.false_eq_true,ite_false,pure_bind]
  rw [through h1,through h2,failed_lift hg]

theorem first_ok (t : Transcript) (codec : G1Codec G) (runtime : Bool)
    (h1 : (tmSqueezeChallenge (p := r)).run t = .ok (x1,ta))
    (h2 : (tmSqueezeChallenge (p := r)).run ta = .ok (x2,tb))
    (hg : constructIntermediateSets (kzgCommitBeq (P := P)) qs = .ok (cm,ps))
    (hb : MultiPrepare.buildQ (P := P) Features.solidity fc x1 cm ps = .ok (ms,ys,ps')) :
    (phaseA (P := P) codec fc Features.solidity runtime qs).run t =
      .ok (⟨x1,x2,ms,ys,ps'⟩,tb) := by
  unfold phaseA
  simp only [show Features.solidity.outerFewerPointSets = false from rfl,
    Bool.false_and,Bool.false_eq_true,ite_false,pure_bind]
  rw [through h1,through h2,through_lift hg,through_lift hb]
  rfl

variable {fCom pi : G} {qvals : List FrR} {fval v : FrR} {final : Msm G}
    {aa : MultiPrepare.PhaseA FrR G} {bb : MultiPrepare.PhaseB FrR G}

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem second_error (h1 : (tmRead (hashableG1 codec)).run tb = .ok (fCom,tc))
    (h2 : (tmSqueezeChallenge (p := r)).run tc = .ok (x3raw,td))
    (h3 : ((List.range aa.qEvalSets.size).mapM (fun _ => tmRead (hashableFr (p := r)))).run td =
      .ok (qvals,te))
    (he : MultiPrepare.fEval aa.pointSets aa.qEvalSets qvals aa.x2
      (truncate fc.numBits x3raw) = .error e) :
    (phaseB codec fc Features.solidity aa).run tb = .error e := by
  unfold phaseB
  rw [through h1,through h2,through h3,
    ite_eq_left (show Features.solidity.truncatedChallenges = true from rfl),failed_lift he]

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem second_ok (h1 : (tmRead (hashableG1 codec)).run tb = .ok (fCom,tc))
    (h2 : (tmSqueezeChallenge (p := r)).run tc = .ok (x3raw,td))
    (h3 : ((List.range aa.qEvalSets.size).mapM (fun _ => tmRead (hashableFr (p := r)))).run td =
      .ok (qvals,te))
    (he : MultiPrepare.fEval aa.pointSets aa.qEvalSets qvals aa.x2
      (truncate fc.numBits x3raw) = .ok fval) :
    (phaseB codec fc Features.solidity aa).run tb =
      .ok (⟨fCom,x3raw,truncate fc.numBits x3raw,qvals,fval⟩,te) := by
  unfold phaseB
  rw [through h1,through h2,through h3,
    ite_eq_left (show Features.solidity.truncatedChallenges = true from rfl),through_lift he]
  rfl

def dual (pi : G) (x3 v : FrR) (c : Msm G) : DualMSM FrR G G₂ Gₜ :=
  ⟨MSMKZG.appendTerm MSMKZG.init 1 pi (.custom "π"),
   c.addMsm (correction x3 v pi P.g₁)⟩

theorem third_ok (h1 : (tmSqueezeChallenge (p := r)).run te = .ok (x4,tf))
    (h2 : (tmRead (hashableG1 codec)).run tf = .ok (pi,tg))
    (hc : MultiPrepare.finalCom Features.solidity fc aa.qComs bb.fCom x4 = .ok final)
    (hv : MultiPrepare.vCalc Features.solidity fc bb.qEvalsOnX3 bb.fEval x4 = .ok v) :
    (phaseC (P := P) codec fc Features.solidity aa bb).run te =
      .ok (⟨x4,final,v,pi,dual (P := P) pi bb.x3 v final⟩,tg) := by
  unfold phaseC
  rw [through h1,through_lift hc,through_lift hv,through h2]
  rfl

#assert_axioms first_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms second_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms third_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
