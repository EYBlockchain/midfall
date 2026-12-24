import Midfall.Reference.Verdict
import Midfall.Reference.ZeroSafe
import Midfall.Reference.AccumulatorVerdict
import Midfall.Proofs.ZeroSafe.Bridges
import MidfallSecurity.Core.Count
import MidfallSecurity.Core.Key
import MidfallSecurity.Core.Challenges
import Mathlib.Data.ENNReal.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The headline statements T1 to T8 (crude skeleton)

## What this file is
The eight claims of `docs/SECURITY-SPEC.md` §1 and §7, written as Lean propositions about the
real Reference verifier (`Midfall.Reference.verify`, the zero-safe `verifyVia zeroSafePartials`,
`ZeroSafe.Accepts`, `KzgAcc.accumulate`, `KzgAcc.check`). No proof is in this file: each
headline is a `def … : Prop`, and the theorems that prove them belong to the assembly phase.

## How the layers plug in
The notions that the layers define (the circuit, its relation, `KeyOf`, the coefficients, the
extractor, the abstract verifier, the bad sets, the games) are fields of the record `Layers`.
Each headline takes a `Layers` and reads only its fields. When the files of Core and of the
layers compile, `Layers.ofCore` (to be written) fills the record with the real definitions; the
headlines' text does not change. This is a crude form: a record field can be instantiated by
anything of its type, so until `Layers.ofCore` exists the statements below say nothing about
the real definitions. The review (SPEC §12) checks that every field is instantiated.

## What is concrete already
T1, T3 and T7 name the Reference's own functions on bytes. T5 is fully concrete: it uses
`KzgAcc.accumulate` and `KzgAcc.check` of the Reference and the count `AtMost` of
`Core/Count.lean`, with no `Layers` field but the bound `batchErr`.

## Trust
No `sorry`, no axiom: there is nothing to prove here.
-/

set_option autoImplicit false

namespace Midfall.Security

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The notions the layers above Core define**, as one record so that the headlines can be
    stated now. Core's notions (`Circuit`, `Assignment`, `Circuit.n`, `Circuit.Satisfied`,
    `Circuit.ChallengeFree`, `KeyOf`, `EnvOk`, `DeltaOf`, `SrsOf`, `Reps`, `extract`,
    `Challenges`) are used directly, not through this record. Each field names its layer.
    `Layers.ofLayers` (assembly phase) instantiates every field with the compiled definition. -/
structure Layers (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] where
  /-- A (`Abstract/Chain.lean`): the challenges the hash chain derives from the inputs and the
      messages. -/
  challenges : Hash → VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ →
    Array (Fr p) → List (Msg (Fr p) G₁) → Challenges (Fr p)
  /-- A §7.1: the slot (point or scalar) of a message. -/
  slot : Msg (Fr p) G₁ → Bool
  /-- A §7.1: the slots the key prescribes. -/
  schedule : VerifyingKey (Fr p) G₁ → Features → Array (Fr p) → List Bool
  /-- A (`Abstract/Accepts.lean`): the abstract verifier, a structure of equations on field and
      group elements (never defined by calling the Reference, rule V4). -/
  AbsAccepts : VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ → Fr p →
    Challenges (Fr p) → Array (Fr p) → List (Msg (Fr p) G₁) → Prop
  /-- §7.3 and §6.3 (B, C, D, E): some challenge lies in the bad set its earlier rounds fix. -/
  BadChallenge : Circuit (Fr p) → Features → (τ : Fr p) → (N : ℕ) → Array (Fr p) →
    (ms : List (Msg (Fr p) G₁)) → Reps (P := P) τ N ms → Challenges (Fr p) → Prop
  /-- §7.3 (E): the explicit error polynomial built from the coefficients. -/
  errPoly : Circuit (Fr p) → Features → VerifyingKey (Fr p) G₁ → Array (Fr p) →
    (τ : Fr p) → (N : ℕ) → (ms : List (Msg (Fr p) G₁)) → Reps (P := P) τ N ms →
    Challenges (Fr p) → Polynomial (Fr p)
  /-- T2 (F): honest polynomials for a circuit. -/
  Honest : Circuit (Fr p) → ℕ → Type
  /-- T2: the messages honest polynomials give at `τ`. -/
  honestMsgs : {C : Circuit (Fr p)} → {N : ℕ} → Honest C N → Fr p → List (Msg (Fr p) G₁)
  /-- T2: every identity of the protocol holds as a polynomial identity at the challenges. -/
  IdentitiesHold : {C : Circuit (Fr p)} → {N : ℕ} → Honest C N → Challenges (Fr p) →
    Array (Fr p) → Prop
  /-- T2: `x^n ≠ 1`, no zero lookup denominator, `x3` outside the opening points. -/
  NoFailurePoint : {C : Circuit (Fr p)} → {N : ℕ} → Honest C N → Challenges (Fr p) → Prop
  /-- G: an algebraic prover making at most `Q` oracle queries. -/
  Prover : Circuit (Fr p) → ℕ → ℕ → Type
  /-- G: the probability that the prover outputs an accepted proof whose extracted table does
      not satisfy the circuit, over a uniform `τ` and a random oracle. -/
  ksExperiment : {C : Circuit (Fr p)} → {N Q : ℕ} → (Fr p → VerifyingKey (Fr p) G₁) →
    VerifierEnv p G₁ G₂ Gₜ → Features → Prover C N Q → ENNReal
  /-- G: the success probability of the named reduction to the root game. -/
  rootAdvantage : {C : Circuit (Fr p)} → {N Q : ℕ} → Prover C N Q → ENNReal
  /-- G: the number of rounds. -/
  rounds : Circuit (Fr p) → ℕ
  /-- G: the per-query error, `digestMult p · (largest bad-set count) / 2^256`. -/
  roundError : Circuit (Fr p) → Features → ℕ → ENNReal
  /-- G: the error from collisions among chain digests. -/
  chainError : ℕ → ℕ → ENNReal

variable (L : Layers p G₁ G₂ Gₜ)

/-- **The three outcomes of T3**: the extracted table satisfies the circuit at the user
    challenges, or a challenge is in its bad set, or `τ` is a root of the non-zero `errPoly`. -/
def Outcome (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (ch : Challenges (Fr p)) : Prop :=
  C.Satisfied ch.user inst (extract (P := P) C τ N ms ρ)
  ∨ L.BadChallenge C F τ N inst ms ρ ch
  ∨ (L.errPoly C F vk inst τ N ms ρ ch ≠ 0 ∧ (L.errPoly C F vk inst τ N ms ρ ch).eval τ = 0)

/-- **T1, refinement.**
    * In words: the Reference verifier accepts the bytes `π` exactly when `π` is the wire form of
      messages with the slots the key prescribes, which the abstract verifier accepts under the
      challenges the chain derives.
    * Hypotheses: the environment's conditions, the setup, the key of some circuit.
    * Does not say: that the abstract verifier is sound (T3).
    * Proof sketch: unfold `verify` into `prepare`; one lemma per round turns a transcript read
      into the next message and a squeeze into `L.challenges`; the final `DualMSM.check` is the
      last conjunct of `AbsAccepts`. Layer A. -/
def Statements.Refinement : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (C : Circuit (Fr p)) (N : ℕ),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    ∀ (inst : Array (Fr p)) (π : Bytes),
      (verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
        ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map L.slot = L.schedule vk F inst ∧
          L.AbsAccepts E F vk τ (L.challenges H E F vk inst ms) inst ms)

/-- **T2, verifier-side completeness.**
    * In words: messages built from honest polynomials whose identities hold at the derived
      challenges are accepted by the Reference verifier, when the challenges avoid the
      verifier's own failure points.
    * Does not say: that a satisfying assignment gives such polynomials (prover, out of scope).
    * Proof sketch: T1 from right to left; each conjunct of `AbsAccepts` is an identity of
      `IdentitiesHold` evaluated at the challenge, and the pairing step holds because every
      commitment is `[f(τ)]₁`. Layer F. -/
def Statements.VerifierComplete : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)) (inst : Array (Fr p))
    (h : L.Honest C N),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    L.IdentitiesHold h (L.challenges H E F vk inst (L.honestMsgs h τ)) inst →
    L.NoFailurePoint h (L.challenges H E F vk inst (L.honestMsgs h τ)) →
      verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E (L.honestMsgs h τ)) = .ok ()

/-- **T3, the deterministic soundness core**, on the zero-safe verifier and on bytes.
    * In words: if the zero-safe verifier accepts messages whose `G₁` elements come with
      coefficients, then the extracted table satisfies the circuit at the derived challenges, or
      a challenge is in its bad set, or `τ` is a root of the non-zero `errPoly`.
    * Hypotheses: environment, setup, key; at most `n` public inputs (SPEC §10.7).
    * Does not say: how likely the last two cases are (T4).
    * Proof sketch: T1 for the zero-safe verifier gives `AbsAccepts`; the pairing step (E) gives
      the polynomial identity or the root; the opening layer (E) turns it into true evaluations
      unless `x1..x4` are bad; the quotient layer (B) gives vanishing on the domain unless `x, y`
      are bad; the arguments (B, C, D) give the relation unless `θ, β, γ`, trash are bad. -/
def Statements.SoundCore : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms),
      inst.size ≤ C.n →
      verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst (msgsWire E ms) = .ok () →
        Outcome L C F vk τ N inst ms ρ (L.challenges H E F vk inst ms)

/-- **T3 for `Reference.verify`**: the same conclusion from the deployed verifier, through
    `zeroSafe_accepts_of_accepts`. -/
def Statements.SoundCoreReference : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms),
      inst.size ≤ C.n →
      verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok () →
        Outcome L C F vk τ N inst ms ρ (L.challenges H E F vk inst ms)

/-- **T4, knowledge soundness** in the algebraic group model with a random oracle.
    * In words: an algebraic prover with `Q` oracle queries makes the verifier accept while the
      extracted table fails the relation with probability at most
      `(Q + rounds)·roundError + chainError + Adv_root(reduce A)`.
    * Does not say: anything about non-algebraic provers, nor that the root game is hard.
    * Proof sketch: T3 inside the experiment; a union bound over the rounds, each charging the
      bad-set count over `2^256` times `digestMult p`; chain collisions; the third disjunct is the
      reduction's success. Layer G. -/
def Statements.KnowledgeSound : Prop :=
  ∀ (C : Circuit (Fr p)) (N Q : ℕ) (vkOf : Fr p → VerifyingKey (Fr p) G₁)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features),
    EnvOk E F → DeltaOf E C → (∀ τ, KeyOf (P := P) C F τ N (vkOf τ)) →
    ∀ A : L.Prover C N Q,
      L.ksExperiment vkOf E F A ≤
        (Q + L.rounds C) * L.roundError C F N + L.chainError Q (L.rounds C) + L.rootAdvantage A

/-- **T4′, the plain NP corollary**: T4 for a circuit with no user challenge. Same text; the
    relation then does not read the challenges (Core §5.4). -/
def Statements.KnowledgeSoundPlain : Prop :=
  ∀ (C : Circuit (Fr p)), C.ChallengeFree →
  ∀ (N Q : ℕ) (vkOf : Fr p → VerifyingKey (Fr p) G₁) (E : VerifierEnv p G₁ G₂ Gₜ)
    (F : Features),
    EnvOk E F → DeltaOf E C → (∀ τ, KeyOf (P := P) C F τ N (vkOf τ)) →
    ∀ A : L.Prover C N Q,
      L.ksExperiment vkOf E F A ≤
        (Q + L.rounds C) * L.roundError C F N + L.chainError Q (L.rounds C) + L.rootAdvantage A

/-- **T5, deferred-check soundness of the accumulator.** Fully concrete.
    * In words: for any accumulators, there is a set of at most `batchErr k` scalars, fixed by
      the accumulators and the setup, outside of which: if the fold with weights from `r`
      passes the pairing check, each accumulator passes it.
    * No algebraic model, no hardness.
    * Proof sketch: the pairing is non-degenerate, so a check is `L_i = s·R_i` in `G₁ ≅ ZMod p`;
      the fold's check is `Σ w_i(r)·d_i = 0` with `d_i = L_i - s·R_i`; without truncation the
      weights are the powers of `r`, a polynomial of degree `k - 1` with `k - 1` roots at most;
      with truncation `batchErr` is the defined count (Core/Batch). Layer H. -/
def Statements.DeferredCheckSound (batchErr : ℕ → ℕ) : Prop :=
  ∀ (F : Features) (numBits : ℕ) (params : ParamsVerifierKZG G₁ G₂)
    (fixedBases : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)),
    ∃ bad : Set (Fr p), AtMost bad (batchErr accs.size) ∧
      ∀ r : Fr p, r ∉ bad → ∀ a : KzgAcc (Fr p) G₁ G₂ Gₜ,
        KzgAcc.accumulate F numBits r accs = .ok a →
        KzgAcc.check (P := P) a params fixedBases = .ok true →
          ∀ b ∈ accs, KzgAcc.check (P := P) b params fixedBases = .ok true

/-- **T6, depth-bounded recursion.** Stated over a chain of levels: the level relation, the
    hypothesis that each level's circuit enforces "my accumulator is the fold of what I
    verified" (named, decision U5), and each level's knowledge error `ε i`.
    * In words: if the final proof and accumulator are accepted, a chain of `d` valid steps
      exists, except with probability `Σ ε_i + Σ fold errors`.
    * Does not say: that the hypotheses hold for the deployed circuits, nor that `ε i` follows
      from T4 below the top (decision S10).
    * Proof sketch: induction on `d`, T5 at each fold, T4 at each level; the random oracle
      inside the circuit is the named heuristic. Layer H. -/
def Statements.IvcDepthBounded
    (d : ℕ) (Pr_accept_without_chain : ENNReal) (ε foldErr : ℕ → ENNReal)
    (EnforcesFold : ℕ → Prop) (LevelSound : ℕ → Prop) : Prop :=
  (∀ i < d, EnforcesFold i) → (∀ i < d, LevelSound i) →
    Pr_accept_without_chain ≤ (Finset.range d).sum ε + (Finset.range d).sum foldErr

/-- **T7, the contract corollary**: what the contract accepts despite failures, the zero-safe
    verdict accepts (`SoundDespiteFailuresZeroSafe`, proved in the main package), and then T3.
    Stated here on `ZeroSafe.Accepts`, the verdict the main package's bridge delivers.
    * Proof sketch: `ZeroSafe.Accepts` gives bytes and inputs accepted by the zero-safe
      verifier; T1's wire lemma reads the messages; T3 applies. -/
def Statements.ContractSoundCore : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (ni : ℕ) (acc : Option AccumulatorEncoding) (cd : Bytes)
    (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk → ni ≤ C.n →
    ZeroSafe.Accepts E H F params vk ni acc cd →
      ∃ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)), inst.size = ni ∧
        verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst (msgsWire E ms) = .ok () ∧
        ∀ ρ : Reps (P := P) τ N ms,
          Outcome L C F vk τ N inst ms ρ (L.challenges H E F vk inst ms)

/-- **T8, non-vacuity**: one instance on which all hypotheses of T1 to T3 hold together and the
    Reference verifier accepts (rule V1). The witness is the toy circuit of layer I.
    * Proof sketch: `KeyOf`, `EnvOk`, `SrsOf` by computation on the toy instance; acceptance by
      `decide +kernel` (the gate-only run is already checked in
      `security-prototypes/toy-accept`). -/
def Statements.JointWitness : Prop :=
  ∃ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p))
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    EnvOk E F ∧ DeltaOf E C ∧ SrsOf (P := P) τ params ∧ KeyOf (P := P) C F τ N vk ∧ inst.size ≤ C.n ∧
    verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok ()

/-- **T8, the forgery with a known secret** (rule V7): with `τ` known, an accepted proof of a
    false statement exists, so T3's third disjunct is needed. -/
def Statements.KnownSecretForgery : Prop :=
  ∃ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p))
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    EnvOk E F ∧ DeltaOf E C ∧ SrsOf (P := P) τ params ∧ KeyOf (P := P) C F τ N vk ∧
    verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok () ∧
    ∀ w : Assignment (Fr p), ¬ C.Satisfied (L.challenges H E F vk inst ms).user inst w

/-- **All headlines together**, the target of the assembly phase. -/
def Statements.All (batchErr : ℕ → ℕ) : Prop :=
  Statements.Refinement L ∧ Statements.VerifierComplete L ∧ Statements.SoundCore L ∧
  Statements.SoundCoreReference L ∧ Statements.KnowledgeSound L ∧
  Statements.KnowledgeSoundPlain L ∧
  Statements.DeferredCheckSound (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) batchErr ∧
  Statements.ContractSoundCore L ∧ Statements.JointWitness (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) ∧ Statements.KnownSecretForgery L

end Midfall.Security
