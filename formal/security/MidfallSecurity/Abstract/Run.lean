import MidfallSecurity.Abstract.Accepts
import Midfall.Spec.Exclusions
import Midfall.Proofs.Algebra.Stages.Split
import Midfall.Proofs.Algebra.Stages.ZeroSafe
import Midfall.Proofs.ZeroSafe.Ties

/-!
# A successful run of the Reference verifier, cut into its records (layer A, for T1)

* What this file is: the records a successful run of `verifyMsgs` passes from stage to stage
  (`Abs.RunOk`: the trace and the `AlgebraRead` of the first half, the queries of `linearize`,
  the three phase records of `multi_prepare`), the values `Abs.Values` built from them, and the
  first cut of T1: an accepted message list has such a run (`runOk_of_verifyMsgs`). The same cut
  is stated for the verifier with arbitrary partial products (`verifyVia`, `Abs.RunOkVia`), with
  `runOk_of_verifyMsgs` and the zero-safe instance as corollaries.
* What it is for: the proof of `verify_refines_abs` (`Abstract/Refinement.lean`). Each row lemma
  (`Abstract/Row*.lean`) proves one group of fields of `Abs.Accepts` for these values, from the
  records alone; the assembly joins them.
* Where it sits: imports `Abstract/Accepts` and `Spec/Exclusions` (`runUpToAlgebra`,
  `linearizeAt`), and the main package's split and zero-safe ties; imported by the row files and
  `Abstract/RunChain`.
* Main declarations: `Abs.comValue`, `Abs.claimsOf`, `Abs.linEvalOf`, `Abs.linComOf`,
  `permSetsOf`, `Abs.RunOk`, `Abs.RunOkVia`, `runOk_of_verifyVia`, `runOk_of_verifyMsgs`,
  `ids_of_linearizeVia`, `ids_of_linearize`.
* How to read it: `linEvalOf` and `linComOf` are the right-hand sides of the fields `linEval` and
  `linCom` of `Abs.AcceptsZS`, word for word, so those fields hold by `rfl` for values built
  with them.
* What it does not do: say anything about the challenges or the parse (`Abstract/RunChain`).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.ZeroSafe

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

/-- **The records of a successful run**, for any way `cp` to compute the partial products of a
    lookup (`Midfall/Reference/ZeroSafe.lean`): the fields of `Abs.RunOk`, with `linearizeVia cp`
    (`linearizeAtVia cp`) in place of the Reference's `linearizeAt`. At Rust's line
    (`rustPartials`) it is `Abs.RunOk`. -/
structure Abs.RunOkVia (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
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
  /-- `linearizeVia cp` (it reads nothing) returns the queries. -/
  lin : Midfall.Proofs.ZeroSafe.linearizeAtVia cp E F vk inst tr alg = .ok qs
  /-- The final pairing check passes. -/
  check : DualMSM.check c.dual params = true

/-- **In words.** An accepted wire proof on scheduled messages gives a run cut into its records,
    for any way `cp` to compute the partial products of a lookup. **Hypotheses.** The verdict on
    `msgsWire E ms` is `ok`. **Does not say** what the records hold (the row lemmas).
    **Proof.** `verifyVia_msgsWire_ok_iff` gives a successful message run and its pairing check;
    `prepareMsgsVia_ok_iff` cuts the message run at the first half, the linearization and the
    opening; the multi-open is `phaseA`, `phaseB`, `phaseC`, so each bind that does not fail
    gives its record. -/
theorem runOk_of_verifyVia (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (h : verifyVia (Gₜ := Gₜ) cp E H F params vk inst (msgsWire E ms) = .ok ()) :
    ∃ tr alg qs a b c, Abs.RunOkVia cp E H F params vk inst ms tr alg qs a b c := by
  -- Step 1. The verdict gives a message run and the pairing check (`verifyVia_msgsWire_ok_iff`).
  obtain ⟨g, hprep, hpair⟩ := (verifyVia_msgsWire_ok_iff cp E H F params vk inst ms).mp h
  -- Step 2. The message run splits at the first half, linearization and opening.
  obtain ⟨tr, alg, t₁, qs, t₂, hrun, hlin, hopen, hempty⟩ :=
    (prepareMsgsVia_ok_iff cp E H F vk inst ms g).mp hprep
  have hbuf : t₂.buffer.size = t₂.pos := (assertEmpty_ok_iff t₂).mp hempty
  have hcheck : DualMSM.check g params = true := (dualMSM_check_iff g params).mpr hpair
  -- Step 3. Cut `multiPrepare` into the three phases; its result `c.dual` is `g`.
  unfold openRun Pcs.kzg Midfall.Halo2.multiPrepare at hopen
  simp only [StateT.run_bind] at hopen
  cases hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ with
  | error e => simp [hA, bind, Except.bind] at hopen
  | ok va =>
    obtain ⟨a, s₂⟩ := va
    simp only [hA, bind, Except.bind] at hopen
    cases hB : (phaseB E.g1 E.field F a).run s₂ with
    | error e => simp [hB] at hopen
    | ok vb =>
      obtain ⟨b, s₃⟩ := vb
      simp only [hB] at hopen
      cases hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run s₃ with
      | error e => simp [hC] at hopen
      | ok vc =>
        obtain ⟨c, s₄⟩ := vc
        simp only [hC] at hopen
        obtain ⟨rfl, rfl⟩ : c.dual = g ∧ s₄ = t₂ := by
          simpa [StateT.run, StateT.pure, pure, Except.pure] using hopen
        exact ⟨tr, alg, qs, a, b, c, ⟨t₁, hrun, s₂, s₃, s₄, hA, hB, hC, hbuf⟩, hlin, hcheck⟩

/-- `prepare` on the Solidity shape `[[1]]`, `[[inst.toList]]` is `Verifier.prepare` on
    `solCommitted` and `solInstances inst`. -/
theorem prepare_eq_sol (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) :
    Midfall.Halo2.prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]] =
      Verifier.prepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst) := by
  unfold Midfall.Halo2.prepare Midfall.Halo2.prepareWith solCommitted solInstances
  rfl

/-- **In words.** The message-level verifier on `ms` is `verifyVia` with Rust's partial products
    on the wire bytes of `ms`. **Proof.** Both run `prepare` on the same bytes, assert the end of
    the buffer and check the two points; `prepareMsgs_eq_run`, `prepareVia_rust` and
    `prepare_eq_sol` identify the runs. -/
theorem verifyMsgs_eq_verifyVia_rust (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) :
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms =
      verifyVia (Gₜ := Gₜ) (rustPartials (p := p)) E H F params vk inst (msgsWire E ms) := by
  -- Unfold both definitions, identify `prepareVia rustPartials` with Rust's `prepare`, and
  -- `prepareMsgs` with its run on the wire bytes (`prepareMsgs_eq_run`).
  unfold verifyMsgs verifyVia
  rw [prepareMsgs_eq_run, prepareVia_rust, prepare_eq_sol]
  cases hrun : (Verifier.prepare E.g1 E.delta F
      (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
      solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms)) with
  | error e => rfl
  | ok v =>
    obtain ⟨g, t⟩ := v
    simp only [StateT.run, bind, Except.bind, pure, Except.pure]
    cases t.assertEmpty with
    | error e => rfl
    | ok u => rfl

/-- **In words.** An accepted message list has a successful run, cut into its records.
    **Hypotheses.** None. **Does not say** what the records hold (the row lemmas).
    **Proof.** `verifyMsgs_eq_verifyVia_rust` and `runOk_of_verifyVia` at `rustPartials`; at
    Rust's line `linearizeAtVia` is `linearizeAt`. -/
theorem runOk_of_verifyMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (h : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()) :
    ∃ tr alg qs a b c, Abs.RunOk E H F params vk inst ms tr alg qs a b c := by
  -- Generic cut at Rust's partial products; `linearizeAtVia rustPartials` is `linearizeAt`.
  rw [verifyMsgs_eq_verifyVia_rust] at h
  obtain ⟨tr, alg, qs, a, b, c, hR⟩ := runOk_of_verifyVia rustPartials E H F params vk inst ms h
  exact ⟨tr, alg, qs, a, b, c, ⟨hR.runs, hR.lin, hR.check⟩⟩

/-- **In words.** The zero-safe verifier accepts a wire proof on scheduled messages iff its run
    gives the records `Abs.RunOkVia zeroSafePartials`. **Hypotheses.** The verdict is `ok`.
    **Proof.** `runOk_of_verifyVia` at `zeroSafePartials`. -/
theorem runOk_of_verifyZS (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (h : verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst (msgsWire E ms) = .ok ()) :
    ∃ tr alg qs a b c,
      Abs.RunOkVia zeroSafePartials E H F params vk inst ms tr alg qs a b c :=
  runOk_of_verifyVia zeroSafePartials E H F params vk inst ms h

/-- **In words.** An accepted wire proof gives a run cut into its records, for Rust's verifier.
    **Hypotheses.** The verdict on the bytes is `ok`. **Proof.** `verifyVia_rust` and
    `runOk_of_verifyVia` at `rustPartials`. -/
theorem runOk_of_verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (h : verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok ()) :
    ∃ tr alg qs a b c, Abs.RunOkVia (rustPartials (p := p)) E H F params vk inst ms
      tr alg qs a b c := by
  rw [← verifyVia_rust] at h
  exact runOk_of_verifyVia rustPartials E H F params vk inst ms h

/-- **In words.** A successful `linearizeVia cp` computed the identity values: the call of
    `partiallyEvaluateIdentitiesVia cp` at its head succeeded, for any way `cp` to compute the
    partial products. **Hypotheses.** `linearizeAtVia cp = ok qs`. **Proof.** The first bind of
    `linearizeVia`; an error would make the call fail. -/
theorem ids_of_linearizeVia (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (h : Midfall.Proofs.ZeroSafe.linearizeAtVia cp E F vk inst tr alg = .ok qs) :
    ∃ ids, partiallyEvaluateIdentitiesVia cp E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids := by
  -- Unfold the first bind of `linearizeVia`; an error branch contradicts success of `h`.
  unfold Midfall.Proofs.ZeroSafe.linearizeAtVia Midfall.Reference.linearizeVia at h
  cases hp : partiallyEvaluateIdentitiesVia cp E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges with
  | error e =>
    simp only [hp, bind, Except.bind] at h
    cases h
  | ok ids => exact ⟨ids, rfl⟩

/-- **In words.** A successful `linearize` computed the identity values: the call of
    `partiallyEvaluateIdentities` at its head succeeded. **Proof.** `ids_of_linearizeVia` at
    `rustPartials`, whose `linearizeAtVia` is `linearizeAt` and whose identities are the
    Reference's. -/
theorem ids_of_linearize (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAt E F vk inst tr alg = .ok qs) :
    ∃ ids, partiallyEvaluateIdentities E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids := by
  -- Specialize the generic lemma to `rustPartials` and rewrite the two ties.
  obtain ⟨ids, hids⟩ := ids_of_linearizeVia rustPartials E F vk inst tr alg qs h
  rw [Midfall.Proofs.ZeroSafe.partiallyEvaluateIdentitiesVia_rust] at hids
  exact ⟨ids, hids⟩

end Midfall.Security.Abstract
