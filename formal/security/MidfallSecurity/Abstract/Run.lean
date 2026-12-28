import MidfallSecurity.Abstract.Accepts
import Midfall.Spec.Exclusions

/-!
# A successful run of the Reference verifier, cut into its records (layer A, for T1)

* What this file is: the records a successful run of `verifyMsgs` passes from stage to stage
  (`Abs.RunOk`: the trace and the `AlgebraRead` of the first half, the queries of `linearize`,
  the three phase records of `multi_prepare`), the values `Abs.Values` built from them, and the
  first cut of T1: an accepted message list has such a run (`runOk_of_verifyMsgs`).
* What it is for: the proof of `verify_refines_abs` (`Abstract/Refinement.lean`). Each row lemma
  (`Abstract/Row*.lean`) proves one group of fields of `Abs.Accepts` for these values, from the
  records alone; the assembly joins them.
* Where it sits: imports `Abstract/Accepts` and `Spec/Exclusions` (`runUpToAlgebra`,
  `linearizeAt`); imported by the row files and `Abstract/RunChain`.
* Main declarations: `Abs.comValue`, `Abs.claimsOf`, `Abs.linEvalOf`, `Abs.linComOf`,
  `permSetsOf`, `Abs.RunOk`, `runOk_of_verifyMsgs`, `ids_of_linearize`.
* How to read it: `linEvalOf` and `linComOf` are the right-hand sides of the fields `linEval` and
  `linCom` of `Abs.AcceptsZS`, word for word, so those fields hold by `rfl` for values built
  with them.
* What it does not do: say anything about the challenges or the parse (`Abstract/RunChain`).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The group element a query's commitment stands for: the point of a one-piece commitment, the
    multi-scalar product `Σ s_i · Q_i` of a linear one. -/
def Abs.comValue : CommitmentReference (Fr p) G₁ → G₁
  | .onePiece _ c => c
  | .linear pts scs _ => msm scs.toList pts.toList

/-- The opening claims of a query vector: (point, commitment, evaluation), in order. -/
def Abs.claimsOf (qs : Array (VerifierQuery (Fr p) G₁)) : List (Fr p × G₁ × Fr p) :=
  qs.toList.map fun q => (q.point, Abs.comValue q.commitment, q.eval)

/-- The claimed value of the linearisation at `x` (the right side of `AcceptsZS.linEval`):
    `− Σ_j y^(m−1−j)·e_j` over the untagged identity values. -/
def Abs.linEvalOf (y : Fr p) (ids : Array (Option Nat × Fr p)) : Fr p :=
  - ((List.range ids.size).map fun j =>
      match ids[j]? with
      | some (none, e) => y ^ (ids.size - 1 - j) * e
      | _ => 0).sum

/-- The linearisation commitment (the right side of `AcceptsZS.linCom`): the limbs weighted by
    `(1 − x^n)·(x^(n−1))^i`, then each fixed commitment `c` weighted by the sum of
    `y^(m−1−j)·e_j` over the identity values tagged `c`. -/
def Abs.linComOf (vk : VerifyingKey (Fr p) G₁) (x y : Fr p) (limbs : List G₁)
    (ids : Array (Option Nat × Fr p)) : G₁ :=
  msm ((List.range limbs.length).map fun i => (1 - x ^ vk.n) * (x ^ (vk.n - 1)) ^ i) limbs *
  msm ((List.range vk.fixedCommitments.size).map fun c =>
      ((List.range ids.size).map fun j =>
        match ids[j]? with
        | some (some c', e) => if c' = c then y ^ (ids.size - 1 - j) * e else 0
        | _ => 0).sum)
    vk.fixedCommitments.toList

/-- The permutation records of `k` product polynomials laid out as the verifier reads them
    (`Permutation.Committed.evaluate`): set `i` starts at position `3i` with `z_i(x)`,
    `z_i(ωx)`, and, except for the last set, `z_i(ω^{−(b+1)}x)`. -/
def permSetsOf (pe : List (Fr p)) (k : ℕ) : List (Permutation.SetEvaluated (Fr p)) :=
  (List.range k).map fun i =>
    { permutationProductEval := pe.getD (3 * i) 0
      permutationProductNextEval := pe.getD (3 * i + 1) 0
      permutationProductLastEval := if i + 1 < k then some (pe.getD (3 * i + 2) 0) else none }

/-- **The records of a successful run** of `verifyMsgs` on `ms`: the first half returns the
    trace `tr` and the record `alg`, `linearize` the queries `qs`, the three phases of
    `multi_prepare` the records `a`, `b`, `c`, no byte is left, and the pairing check of
    `c.dual` passes. -/
structure Abs.RunOk (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) : Prop where
  /-- The transcript walk: first half, then the three phases, then no byte left. -/
  runs : ∃ t₁, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) ∧
    ∃ t₂ t₃ t₄,
      (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ = .ok (a, t₂) ∧
      (phaseB E.g1 E.field F a).run t₂ = .ok (b, t₃) ∧
      (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run t₃ = .ok (c, t₄) ∧
      t₄.buffer.size = t₄.pos
  /-- `linearize` (it reads nothing) returns the queries. -/
  lin : linearizeAt E F vk inst tr alg = .ok qs
  /-- The final pairing check passes. -/
  check : DualMSM.check c.dual params = true

/-- **In words.** An accepted message list has a successful run, cut into its records.
    **Hypotheses.** None. **Does not say** what the records hold (the row lemmas).
    **Proof.** `prepareMsgs_of_verifyMsgs_ok`, `prepareMsgs_eq_run`, `prepare_split`, the
    definitions of `prepareFromAlgebra` and `multiPrepare`; each bind that does not fail gives
    its record. -/
theorem runOk_of_verifyMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (h : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()) :
    ∃ tr alg qs a b c, Abs.RunOk E H F params vk inst ms tr alg qs a b c := by
  -- 1. `prepareMsgs_of_verifyMsgs_ok`: the run returns `g` and the pairing check of `g` passes.
  -- 2. `prepareMsgs_eq_run`, `prepare_split`: the run is the first half, then
  --    `prepareFromAlgebra`, then `assertEmpty`. Case on each bind; an error contradicts `hg`.
  -- 3. Inside `prepareFromAlgebra`: `linearize` (= `linearizeAt`), then `multiPrepare`, whose
  --    error branches rethrow and so also contradict `hg`.
  -- 4. `multiPrepare` is `phaseA`, `phaseB`, `phaseC`, then `pure c.dual`: so `g = c.dual`.
  -- 5. `assertEmpty` passing is `buffer.size = pos`.
  -- Step 1.
  obtain ⟨g, hg, hc⟩ := prepareMsgs_of_verifyMsgs_ok (Gₜ := Gₜ) E H F params vk inst ms h
  -- Step 2.
  rw [prepareMsgs_eq_run, prepare_split] at hg
  simp only [StateT.run_bind] at hg
  cases hr : (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) with
  | error e => simp [hr, bind, Except.bind] at hg
  | ok v =>
    obtain ⟨⟨tr, alg⟩, t₁⟩ := v
    rw [hr] at hg
    -- Step 3.
    unfold prepareFromAlgebra at hg
    obtain ⟨L, hL⟩ : ∃ L, linearizeAt E F vk inst tr alg = L := ⟨_, rfl⟩
    unfold linearizeAt at hL
    simp only [bind, Except.bind, StateT.run, hL] at hg
    cases L with
    | error e => simp [StateT.bind, StateT.lift, bind, Except.bind] at hg
    | ok qs =>
      cases hm : (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries).multiPrepare
          qs t₁ with
      | error e =>
        cases e <;> simp [StateT.bind, StateT.lift, StateT.get, bind, Except.bind, pure,
          Except.pure, hm, throw, throwThe, MonadExceptOf.throw] at hg
      | ok v =>
        obtain ⟨g', t₄⟩ := v
        simp only [StateT.bind, StateT.lift, StateT.get, StateT.set, bind, Except.bind, pure,
          Except.pure, StateT.pure, hm] at hg
        cases ha : t₄.assertEmpty with
        | error e => simp [ha] at hg
        | ok u =>
          simp only [ha, Except.ok.injEq] at hg
          subst hg
          -- Step 4.
          unfold Pcs.kzg multiPrepare at hm
          change (StateT.run (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs >>=
            fun a => _) t₁) = _ at hm
          simp only [StateT.run_bind] at hm
          cases hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ with
          | error e => simp [hA, bind, Except.bind] at hm
          | ok va =>
            obtain ⟨a, t₂⟩ := va
            simp only [hA, bind, Except.bind] at hm
            cases hB : (phaseB E.g1 E.field F a).run t₂ with
            | error e => simp [hB] at hm
            | ok vb =>
              obtain ⟨b, t₃⟩ := vb
              simp only [hB] at hm
              cases hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run t₃ with
              | error e => simp [hC] at hm
              | ok vc =>
                obtain ⟨c, t₄'⟩ := vc
                simp only [hC] at hm
                obtain ⟨rfl, rfl⟩ : c.dual = g' ∧ t₄' = t₄ := by
                  simpa [StateT.run, StateT.pure, pure, Except.pure] using hm
                -- Step 5.
                have hbuf : t₄'.buffer.size = t₄'.pos := by
                  unfold Transcript.assertEmpty at ha
                  split at ha
                  · exact beq_iff_eq.mp ‹_›
                  · cases ha
                exact ⟨tr, alg, qs, a, b, c, ⟨t₁, hr, t₂, t₃, t₄', hA, hB, hC, hbuf⟩, hL, hc⟩

/-- **In words.** A successful `linearize` computed the identity values: the call of
    `partiallyEvaluateIdentities` at its head succeeded. **Proof.** The first bind of
    `linearize`. -/
theorem ids_of_linearize (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAt E F vk inst tr alg = .ok qs) :
    ∃ ids, partiallyEvaluateIdentities E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids := by
  -- Case on the call: an error would make `linearize` fail, against `h`.
  unfold linearizeAt Verifier.linearize at h
  cases hp : partiallyEvaluateIdentities E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges with
  | error e =>
    simp only [hp, bind, Except.bind] at h
    cases h
  | ok ids => exact ⟨ids, rfl⟩

end Midfall.Security.Abstract
