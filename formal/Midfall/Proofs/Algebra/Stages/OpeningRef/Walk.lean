import Midfall.Proofs.Algebra.Stages.OpeningGroups
import Midfall.Proofs.Algebra.Stages.Split
import Midfall.Proofs.Algebra.Stages.TranscriptStep
import Midfall.Spec.Input

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef.Walk: both openings read the same

## Purpose
The typed transcript reads all of the proof before anything is computed; `multi_prepare` reads and
computes in turns. This file puts the two next to each other from the first challenge of the opening
on, and gives the result of the opening from the results of its computations. Layer: algebra
(SPEC §10), part 2, group V6 of docs/STAGES.md.

## Main definitions
* `dualOf`: the pair of linear combinations that the opening returns.
* `Steps`: the transcripts between the reads of the opening, each with the run of the Reference that
  leads to it.

## Main statements
* `OpenWalk.steps`: **the first half of the proof leaves a transcript from which the opening reads
  what the typed transcript has read.**
* `walk_ok`: **if the five computations succeed, so does the opening**, with `dualOf` as result and
  no byte left.
* `walk_err`: **if the grouping or the quotient at `x3` fails, the opening fails.**

## Proof strategy
`steps` takes the typed run apart, read by read, and applies to each the rule of
`TranscriptStep.lean`. The runs of the three phases are then computed step by step with `run_ok` and
`lift_ok`; a computation that fails ends them (`run_err`, `lift_err`).

## Assumptions
`FirstHalf` (the first halves of the two runs agree), the laws of the encoding of points, the
constants of the Rust code, and no dummy queries.

## Not covered
The values of the five computations: `Found`, `BuildQ` and `OpeningMsm.lean`.

## References
Rust `proofs/src/poly/kzg/mod.rs:321-574` (`multi_prepare`);
`Midfall/Reference/Exec/Kzg/MultiOpen.lean`, `Midfall/Proofs/Algebra/Stages/Split.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Halo2.Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)} {rd : Reads (Fr r) G₁}
  {tr : VerifierTrace (Fr r) G₁} {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}
  {qs : Array (VerifierQuery (Fr r) G₁)}

/-- The `DualMSM` that `multiPrepare` returns, from its parts (`kzg/mod.rs:534-558`). -/
def dualOf (C : MSMKZG (Fr r) G₁) (x3 v : Fr r) (pi : G₁) : DualMSM (Fr r) G₁ G₂ Gₜ where
  left := MSMKZG.appendTerm MSMKZG.init 1 pi (.custom "π")
  right := C.addMsm { scalars := #[x3, v], bases := #[pi, P.g₁⁻¹],
                      labels := #[.custom "π", .custom "-G"] }

namespace OpenWalk

/-- **Reading `n` values one by one**, as `phaseB` does it (`kzg/mod.rs:461-467`). -/
theorem follows_mapM {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂]
    [Group Gₜ] [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
    [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
    [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
    {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash} {A B : Type} {m : TranscriptM A}
    {m' : SpongeM (Fr q) G₁ A} (h : Follows E H (· = ·) m m') : ∀ l : List B,
    Follows E H (· = ·) (l.mapM fun _ => m) (timesT m' l.length)
  | [] => .pure rfl
  | b :: l => by
    rw [List.mapM_cons]
    exact .bind h fun a _ e => .bind (follows_mapM h l) fun c _ e' => .pure (e ▸ e' ▸ rfl)

/-- **The steps of the opening argument from the state `t₁`**: what the Reference squeezes and reads
    after the first half, one state after each step. -/
structure Steps (E : VerifierEnv r G₁ G₂ Gₜ) (F : Features) (p : Plan) (rd : Reads (Fr r) G₁)
    (t₁ : Transcript) where
  /-- After `x1`. -/
  a1 : Transcript
  /-- After `x2`. -/
  a2 : Transcript
  /-- After `f_com`. -/
  a3 : Transcript
  /-- After `x3`. -/
  a4 : Transcript
  /-- After the evaluations at `x3`. -/
  a5 : Transcript
  /-- After `x4`. -/
  a6 : Transcript
  /-- At the end. -/
  a7 : Transcript
  /-- `x3` before the cut. -/
  x3raw : Fr r
  /-- `x1`. -/
  x1 : (tmSqueezeChallenge (p := r)).run t₁ = .ok (rd.x1, a1)
  /-- `x2`. -/
  x2 : (tmSqueezeChallenge (p := r)).run a1 = .ok (rd.x2, a2)
  /-- `f_com`. -/
  fCom : (tmRead (hashableG1 E.g1)).run a2 = .ok (rd.ptNamed p.protocol .fCom, a3)
  /-- The challenge `x3`. -/
  x3 : (tmSqueezeChallenge (p := r)).run a3 = .ok (x3raw, a4)
  /-- Its cut. -/
  cut : (if F.truncatedChallenges then truncate frFc.numBits x3raw else x3raw) = rd.x3
  /-- The evaluations at `x3`. -/
  qEvals : ((List.range p.sets.length).mapM fun _ => tmRead (hashableFr (p := r))).run a4 =
    .ok (rd.qEvals, a5)
  /-- `x4`. -/
  x4 : (tmSqueezeChallenge (p := r)).run a5 = .ok (rd.x4, a6)
  /-- `π`. -/
  pi : (tmRead (hashableG1 E.g1)).run a6 = .ok (rd.ptNamed p.protocol .pi, a7)
  /-- No byte is left. -/
  empty : a7.assertEmpty = .ok ()

/-- A successful step of the typed walk, taken apart. -/
theorem bind_some {A B S : Type} {m : StateT S Option A} {f : A → StateT S Option B} {s s' : S}
    {b : B} (h : (m >>= f).run s = some (b, s')) :
    ∃ a s₁, m.run s = some (a, s₁) ∧ (f a).run s₁ = some (b, s') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, s₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s₁, h1, h2⟩

/-- **The Reference makes these steps** after a first half with `FirstHalf`. -/
theorem steps (hf : FirstHalf E H F p vk inst rd tr alg t₁) (hc : G1CodecLaws E.g1) :
    Nonempty (Steps E F p rd t₁) := by
  obtain ⟨s, s', h0, hrun, hrest⟩ := hf.resume
  have hr : r ≤ 2 ^ 256 := by decide
  unfold openT at hrun
  obtain ⟨x1, s1, r1, hrun⟩ := bind_some hrun
  obtain ⟨x2, s2, r2, hrun⟩ := bind_some hrun
  obtain ⟨fc, s3, r3, hrun⟩ := bind_some hrun
  obtain ⟨x3, s4, r4, hrun⟩ := bind_some hrun
  obtain ⟨qe, s5, r5, hrun⟩ := bind_some hrun
  obtain ⟨x4, s6, r6, hrun⟩ := bind_some hrun
  obtain ⟨pi, s7, r7, hrun⟩ := bind_some hrun
  obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
  unfold Reads.opening at e
  obtain ⟨rfl, rfl, rfl, e3, rfl, rfl, rfl⟩ := OpenReads.mk.inj e
  obtain ⟨_, t0, k0, rfl, h0⟩ := Follows.squeeze _ _ _ _ h0 r1
  obtain ⟨_, t1, k1, rfl, h0⟩ := Follows.squeeze _ _ _ _ h0 r2
  obtain ⟨_, t2, k2, rfl, h0⟩ := Follows.point hc _ _ _ _ h0 r3
  obtain ⟨_, t3, k3, rfl, h0⟩ := Follows.squeeze _ _ _ _ h0 r4
  rw [← List.length_range (n := p.sets.length)] at r5
  obtain ⟨_, t4, k4, rfl, h0⟩ := follows_mapM (.scalar hr) (List.range p.sets.length) _ _ _ _ h0 r5
  obtain ⟨_, t5, k5, rfl, h0⟩ := Follows.squeeze _ _ _ _ h0 r6
  obtain ⟨_, t6, k6, rfl, h0⟩ := Follows.point hc _ _ _ _ h0 r7
  refine ⟨⟨t0, t1, t2, t3, t4, t5, t6, _, k0, k1, k2, k3, ?_, k4, k5, k6, ?_⟩⟩
  · rw [← e3]
    by_cases h : F.truncatedChallenges = true
    · rw [ite_eq_left h, h]
      exact truncate_eq_cutX3 _
    · rw [ite_eq_right h, cutX3, ite_eq_right h]
  · obtain ⟨d, hd, hpos⟩ := h0.unread
    refine (assertEmpty_ok_iff _).mpr ?_
    rw [hd, hpos, hrest, ByteArray.size_append]
    rfl

/-- One step of a run that succeeds. -/
theorem run_ok {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B} {t t' : Transcript} {a : A}
    (h : m.run t = .ok (a, t')) : (m >>= f).run t = (f a).run t' := by
  rw [StateT.run_bind, h]
  rfl

/-- One step of a run that fails. -/
theorem run_err {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B} {t : Transcript}
    {e : Fault} (h : m.run t = .error e) : (m >>= f).run t = .error e := by
  rw [StateT.run_bind, h]
  rfl

/-- A computation outside the transcript that succeeds. -/
theorem lift_ok {A B : Type} {m : Except Fault A} {f : A → TranscriptM B} {t : Transcript} {a : A}
    (h : m = .ok a) : (StateT.lift m >>= f).run t = (f a).run t := by
  rw [h]
  rfl

/-- A computation outside the transcript that fails. -/
theorem lift_err {A B : Type} {m : Except Fault A} {f : A → TranscriptM B} {t : Transcript}
    {e : Fault} (h : m = .error e) : (StateT.lift m >>= f).run t = .error e := by
  rw [h]
  rfl

variable {cm : Array (CD (Fr r) G₁)} {ps : Array (Array (Fr r))} {qc : Array (MSMKZG (Fr r) G₁)}
  {qe pts : Array (Array (Fr r))} {fe v : Fr r} {C : MSMKZG (Fr r) G₁}

/-- **The first phase** (`kzg/mod.rs:331-424`): `x1`, `x2`, the grouping, `buildQ`. -/
theorem Steps.phaseA_ok (S : Steps E F p rd t₁)
    (h1 : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps))
    (h2 : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F frFc rd.x1 cm ps = .ok (qc, qe, pts)) :
    (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 frFc F false qs).run t₁ =
      .ok ({ x1 := rd.x1, x2 := rd.x2, qComs := qc, qEvalSets := qe, pointSets := pts }, S.a2) := by
  unfold phaseA
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  rw [run_ok S.x1, run_ok S.x2, lift_ok h1]
  dsimp only
  rw [lift_ok h2]
  rfl

/-- The first phase fails with the grouping. -/
theorem Steps.phaseA_err (S : Steps E F p rd t₁) {e : Fault}
    (h1 : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .error e) :
    (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 frFc F false qs).run t₁ = .error e := by
  unfold phaseA
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  rw [run_ok S.x1, run_ok S.x2, lift_err h1]

/-- The result of the second phase, for the value `fe` of `f_eval`. -/
def Steps.resultB (S : Steps E F p rd t₁) (fe : Fr r) : MultiPrepare.PhaseB (Fr r) G₁ where
  fCom := rd.ptNamed p.protocol .fCom
  x3raw := S.x3raw
  x3 := rd.x3
  qEvalsOnX3 := rd.qEvals
  fEval := fe

/-- **The second phase** (`kzg/mod.rs:447-482`) up to `f_eval`. -/
theorem Steps.phaseB_run (S : Steps E F p rd t₁) (hn : qe.size = p.sets.length) :
    (phaseB E.g1 frFc F
      { x1 := rd.x1, x2 := rd.x2, qComs := qc, qEvalSets := qe, pointSets := pts }).run S.a2 =
    (StateT.lift (MultiPrepare.fEval pts qe rd.qEvals rd.x2 rd.x3) >>= fun fe =>
      (pure (S.resultB fe) : TranscriptM (MultiPrepare.PhaseB (Fr r) G₁))).run S.a5 := by
  unfold phaseB
  rw [run_ok S.fCom, run_ok S.x3]
  dsimp only
  rw [hn, run_ok S.qEvals, S.cut]
  rfl

/-- **The third phase** (`kzg/mod.rs:484-558`): `x4`, the final commitment, `v`, `π`. -/
theorem Steps.phaseC_ok (S : Steps E F p rd t₁) {a : MultiPrepare.PhaseA (Fr r) G₁}
    {b : MultiPrepare.PhaseB (Fr r) G₁}
    (h4 : MultiPrepare.finalCom F frFc a.qComs b.fCom rd.x4 = .ok C)
    (h5 : MultiPrepare.vCalc F frFc b.qEvalsOnX3 b.fEval rd.x4 = .ok v) :
    (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 frFc F a b).run S.a5 = .ok (
      { x4 := rd.x4
        finalCom := C
        v := v
        pi := rd.ptNamed p.protocol .pi
        dual := dualOf C b.x3 v (rd.ptNamed p.protocol .pi) }, S.a7) := by
  unfold phaseC
  rw [run_ok S.x4, lift_ok h4, lift_ok h5, run_ok S.pi]
  rfl

end OpenWalk

open OpenWalk

/-- The run of the opening argument, with Rust's constants and no dummy queries. -/
theorem OpenWalk.openRun_eq (hR : RustConstants E) (hd : E.dummyQueries = false) :
    openRun E F qs t₁ = (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 frFc F false qs >>= fun a =>
      phaseB E.g1 frFc F a >>= fun b => phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 frFc F a b >>= fun c =>
        pure c.dual).run t₁ := by
  unfold openRun
  rw [hR.field, hd]
  rfl

end

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

open OpenWalk

/-- **The run of the opening argument, when nothing fails.**

    In words: from the state `t₁` after the first half, the run squeezes and reads exactly the
    values of `rd` that the typed walk reads: `x1`, `x2`, `f_com`, `x3` (cut), one evaluation for
    each point set, `x4`, `π`. If the grouping, `buildQ`, `f_eval`, the final commitment and `v`
    succeed on these values, the run succeeds with the `DualMSM` made from them, and no byte is
    left.

    Hypothesis `hd`: no dummy queries (`VerifierEnv.dummyQueries`; that pass reads more scalars). -/
theorem walk_ok {E : VerifierEnv r G₁ G₂ Gₜ} {H : Halo2.Hash} {F : Features} {p : Plan}
    {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)} {rd : Reads (Fr r) G₁}
    {tr : VerifierTrace (Fr r) G₁} {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}
    (hf : FirstHalf E H F p vk inst rd tr alg t₁) (hR : RustConstants E)
    (hc : G1CodecLaws E.g1) (hd : E.dummyQueries = false) {qs : Array (VerifierQuery (Fr r) G₁)}
    {cm : Array (CD (Fr r) G₁)} {ps : Array (Array (Fr r))} {qc : Array (MSMKZG (Fr r) G₁)}
    {qe pts : Array (Array (Fr r))} {fe v : Fr r} {C : MSMKZG (Fr r) G₁}
    (h1 : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps))
    (h2 : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F frFc rd.x1 cm ps = .ok (qc, qe, pts))
    (hn : qe.size = p.sets.length)
    (h3 : MultiPrepare.fEval pts qe rd.qEvals rd.x2 rd.x3 = .ok fe)
    (h4 : MultiPrepare.finalCom F frFc qc (rd.ptNamed p.protocol .fCom) rd.x4 = .ok C)
    (h5 : MultiPrepare.vCalc F frFc rd.qEvals fe rd.x4 = .ok v) :
    ∃ t₂, openRun E F qs t₁ = .ok (dualOf C rd.x3 v (rd.ptNamed p.protocol .pi), t₂) ∧
      t₂.assertEmpty = .ok () := by
  obtain ⟨S⟩ := steps hf hc
  refine ⟨S.a7, ?_, S.empty⟩
  rw [openRun_eq hR hd, run_ok (S.phaseA_ok h1 h2)]
  have hB := (S.phaseB_run (qc := qc) (pts := pts) hn).trans (lift_ok h3)
  rw [run_ok (hB.trans rfl), run_ok (S.phaseC_ok h4 h5)]
  rfl

/-- **The run fails when the grouping or `f_eval` does.**

    In words: the same walk as in `walk_ok`, stopped at the computation that fails. A failed
    inversion in `f_eval` is a panic in Rust and a fault here; `openRun` is `.error` in either
    case. -/
theorem walk_err {E : VerifierEnv r G₁ G₂ Gₜ} {H : Halo2.Hash} {F : Features} {p : Plan}
    {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)} {rd : Reads (Fr r) G₁}
    {tr : VerifierTrace (Fr r) G₁} {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}
    (hf : FirstHalf E H F p vk inst rd tr alg t₁) (hR : RustConstants E)
    (hc : G1CodecLaws E.g1) (hd : E.dummyQueries = false) {qs : Array (VerifierQuery (Fr r) G₁)}
    (h : (∃ e, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .error e) ∨
      ∃ cm ps qc qe pts e,
        constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps) ∧
        MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F frFc rd.x1 cm ps = .ok (qc, qe, pts) ∧
        qe.size = p.sets.length ∧
        MultiPrepare.fEval pts qe rd.qEvals rd.x2 rd.x3 = .error e) :
    ∃ e, openRun E F qs t₁ = .error e := by
  obtain ⟨S⟩ := steps hf hc
  rw [openRun_eq hR hd]
  rcases h with ⟨e, h1⟩ | ⟨cm, ps, qc, qe, pts, e, h1, h2, hn, h3⟩
  · exact ⟨e, run_err (S.phaseA_err h1)⟩
  · refine ⟨e, ?_⟩
    rw [run_ok (S.phaseA_ok h1 h2)]
    exact run_err ((S.phaseB_run hn).trans (lift_err h3))

end

end Midfall.Proofs.Algebra.Stages
