import Midfall.Reference.Verdict
import Midfall.Reference.ZeroSafe
import Midfall.Reference.AccumulatorVerdict
import Midfall.Proofs.ZeroSafe.Bridges
import MidfallSecurity.Core.Count
import MidfallSecurity.Core.Key
import MidfallSecurity.Core.Challenges
import MidfallSecurity.Accumulator.Fold
import MidfallSecurity.Accumulator.Ivc
import MidfallSecurity.Abstract.Chain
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


/-- The challenges of a run in squeeze order, as the chain lists them: the user challenges in
    phase order (holes filled from `user` at their indices, as `Abstract.Abs.challenges` does),
    then `θ, β, γ, trash, y, x, x1, x2, x3, x4`. Used by `Layers.BadChallenge` to index a round. -/
def challengeList (vk : VerifyingKey (Fr p) G₁) (ch : Challenges (Fr p)) : List (Fr p) :=
  let cs := vk.cs
  let userIdx : List ℕ := cs.phases.flatMap fun ph =>
    (List.range cs.numChallenges).filter fun i =>
      (cs.challengePhase[i]?.map (·.val)) == some ph.val
  userIdx.map (fun i => ch.user.getD i 0) ++
    [ch.θ, ch.β, ch.γ, ch.trash, ch.y, ch.x, ch.x1, ch.x2, ch.x3, ch.x4]

/-- The number of messages absorbed before the squeeze with global index `j`, from the key's
    rounds (`Abstract.rounds`): the messages of all rounds up to and including the round that
    squeezes challenge `j`. Used by `Layers.BadChallenge` for the message prefix. -/
def squeezeMsgPrefixLen (vk : VerifyingKey (Fr p) G₁) (F : Features) : ℕ → ℕ
  | j =>
    let rec go : List (Nat × Nat) → ℕ → ℕ → ℕ
      | [], _, acc => acc
      | (k, s) :: rest, j, acc =>
          if j < s then acc + k else go rest (j - s) (acc + k)
    go (Abstract.rounds vk F) j 0

/-- The messages absorbed before squeeze `j`. -/
def squeezeMsgPrefix (vk : VerifyingKey (Fr p) G₁) (F : Features) (j : ℕ)
    (ms : List (Msg (Fr p) G₁)) : List (Msg (Fr p) G₁) :=
  ms.take (squeezeMsgPrefixLen vk F j)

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
  /-- §7.3 and §6.3 (B, C, D, E), proposal C19: the bad set of challenge round `j`, a function
      of the environment (the cut `E.field.numBits`, proposal C14), the circuit, the profile, the
      key, `N`, the public inputs, the messages before the round, the coefficient polynomials
      (no `τ`, rule V13), the challenges before the round and the round index `j`. Its count is
      bounded by `roundDegree`. -/
  badSet : VerifierEnv p G₁ G₂ Gₜ → Circuit (Fr p) → Features → VerifyingKey (Fr p) G₁ →
    (N : ℕ) → Array (Fr p) → ℕ → List (Msg (Fr p) G₁) → (ℕ → Polynomial (Fr p)) →
    List (Fr p) → Set (Fr p)
  /-- The degree bound of the bad set of round `j` (SPEC §6.3), proposal C19. -/
  roundDegree : VerifierEnv p G₁ G₂ Gₜ → Circuit (Fr p) → Features → (N : ℕ) → ℕ → ℕ
  /-- §7.3 (E): the explicit error polynomial built from the coefficients. It takes the
      polynomials behind the proof's points (`Reps.poly`), never `τ` itself (proposal C2, rule
      V13): a polynomial that may depend on `τ` can be `X - C τ`, which makes T3's third
      disjunct true for every run. The type cannot stop a definition from recovering `τ` from
      the group elements it is given (noncomputably); `Layers.ofLayers` must build it from the
      run's residual, and the vacuity review checks that it does. It takes the environment `E`
      (proposal C14): the opening's weights read `E.field.numBits`. -/
  errPoly : VerifierEnv p G₁ G₂ Gₜ → Circuit (Fr p) → Features → VerifyingKey (Fr p) G₁ →
    Array (Fr p) → (N : ℕ) → (ms : List (Msg (Fr p) G₁)) → (ℕ → Polynomial (Fr p)) →
    Challenges (Fr p) → Polynomial (Fr p)
  /-- T2 (F): honest polynomials for a circuit. -/
  Honest : Circuit (Fr p) → ℕ → Type
  /-- T2: the messages honest polynomials give at `τ`. -/
  honestMsgs : {C : Circuit (Fr p)} → {N : ℕ} → Honest C N → Fr p → List (Msg (Fr p) G₁)
  /-- T2: every identity of the protocol holds as a polynomial identity at the challenges. It
      takes the environment, the profile and the key (proposal C16): the schedule and the
      opening's weights depend on them. -/
  IdentitiesHold : {C : Circuit (Fr p)} → {N : ℕ} → VerifierEnv p G₁ G₂ Gₜ → Features →
    VerifyingKey (Fr p) G₁ → Honest C N → Challenges (Fr p) → Array (Fr p) → Prop
  /-- T2: `x^n ≠ 1`, no zero lookup denominator, `x3` outside the opening points. It takes the
      environment, the profile, the key and the public inputs (proposal C16; the LogUp
      denominators read instance values). -/
  NoFailurePoint : {C : Circuit (Fr p)} → {N : ℕ} → VerifierEnv p G₁ G₂ Gₜ → Features →
    VerifyingKey (Fr p) G₁ → Honest C N → Challenges (Fr p) → Array (Fr p) → Prop
  /-- G: an algebraic prover making at most `Q` oracle queries. -/
  Prover : Circuit (Fr p) → ℕ → ℕ → Type
  /-- G: the probability that the prover outputs an accepted proof whose extracted table does
      not satisfy the circuit, over a uniform `τ` and a random oracle. -/
  ksExperiment : {C : Circuit (Fr p)} → {N Q : ℕ} → (Fr p → VerifyingKey (Fr p) G₁) →
    VerifierEnv p G₁ G₂ Gₜ → Features → Prover C N Q → ENNReal
  /-- G: the success probability of the named reduction to the root game. It takes the key
      family, the environment and the profile of the experiment (proposal C13): the reduction
      plays against the protocol they fix. -/
  rootAdvantage : {C : Circuit (Fr p)} → {N Q : ℕ} → (Fr p → VerifyingKey (Fr p) G₁) →
    VerifierEnv p G₁ G₂ Gₜ → Features → Prover C N Q → ENNReal
  /-- G: the number of rounds. -/
  rounds : Circuit (Fr p) → ℕ
  /-- G: the per-query error, `digestMult p · (largest bad-set count) / 2^256`. -/
  roundError : Circuit (Fr p) → Features → ℕ → ENNReal
  /-- G: the error from collisions among chain digests. -/
  chainError : ℕ → ℕ → ENNReal

variable (L : Layers p G₁ G₂ Gₜ)

/-- **The bad challenge of a run** (proposal C19): some round `j` (below the record's `rounds`)
    has its challenge value `ch[j]` in the bad set of that round, evaluated on the prefix fixed
    before it (the messages absorbed before the round and the challenges before it) and the
    coefficient polynomials. No `τ` enters: the polynomial environment is read through `ρ.poly`. -/
def Layers.BadChallenge (L : Layers p G₁ G₂ Gₜ) (E : VerifierEnv p G₁ G₂ Gₜ)
    (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (ch : Challenges (Fr p)) : Prop :=
  let chs := challengeList vk ch
  ∃ j, j < L.rounds C ∧ ∃ v, chs[j]? = some v ∧
    v ∈ L.badSet E C F vk N inst j (squeezeMsgPrefix vk F j ms) ρ.poly (chs.take j)


/-- **The three outcomes of T3**: the extracted table satisfies the circuit at the user
    challenges, or a challenge is in its bad set, or `τ` is a root of the non-zero `errPoly`.
    It takes the environment `E` and passes it to the last two (proposal C14). -/
def Outcome (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (ch : Challenges (Fr p)) : Prop :=
  C.Satisfied ch.user inst (extract (P := P) C τ N ms ρ)
  ∨ L.BadChallenge E C F vk τ N inst ms ρ ch
  ∨ (L.errPoly E C F vk inst N ms ρ.poly ch ≠ 0 ∧
      (L.errPoly E C F vk inst N ms ρ.poly ch).eval τ = 0)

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
    ∀ (inst : Array (Fr p)) (π : Bytes), inst.size < 2 ^ 31 →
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
      commitment is `[f(τ)]₁`. Layer F.
    * Proposal C16: the two predicates read `E`, `F`, `vk` (and `NoFailurePoint` the inputs),
      since the schedule depends on the profile; and `inst.size < 2^31` (the `i32` window, D9).
      Without them T2 is false for every record (chapter T2-completeness §1). -/
def Statements.VerifierComplete : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)) (inst : Array (Fr p))
    (h : L.Honest C N),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    inst.size < 2 ^ 31 →
    L.IdentitiesHold E F vk h (L.challenges H E F vk inst (L.honestMsgs h τ)) inst →
    L.NoFailurePoint E F vk h (L.challenges H E F vk inst (L.honestMsgs h τ)) inst →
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
      inst.size ≤ C.n → inst.size < 2 ^ 31 →
      ms.map Msg.slot = schedule vk F →
      verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst (msgsWire E ms) = .ok () →
        Outcome L E C F vk τ N inst ms ρ (L.challenges H E F vk inst ms)

/-- **T3 for `Reference.verify`**: the same conclusion from the deployed verifier, through
    `zeroSafe_accepts_of_accepts`. -/
def Statements.SoundCoreReference : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms),
      inst.size ≤ C.n → inst.size < 2 ^ 31 →
      ms.map Msg.slot = schedule vk F →
      verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok () →
        Outcome L E C F vk τ N inst ms ρ (L.challenges H E F vk inst ms)

/-- **T4, knowledge soundness** in the algebraic group model with a random oracle.
    * In words: an algebraic prover with `Q` oracle queries makes the verifier accept while the
      extracted table fails the relation with probability at most
      `(Q + rounds)·roundError + chainError + Adv_root(reduce A)`.
    * Does not say: anything about non-algebraic provers, nor that the root game is hard.
    * The reduction's advantage is taken against the same key family, environment and profile
      as the experiment (proposal C13).
    * Proof sketch: T3 inside the experiment; a union bound over the rounds, each charging the
      bad-set count over `2^256` times `digestMult p`; chain collisions; the third disjunct is the
      reduction's success. Layer G. -/
def Statements.KnowledgeSound : Prop :=
  ∀ (C : Circuit (Fr p)) (N Q : ℕ) (vkOf : Fr p → VerifyingKey (Fr p) G₁)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features),
    EnvOk E F → DeltaOf E C → (∀ τ, KeyOf (P := P) C F τ N (vkOf τ)) →
    ∀ A : L.Prover C N Q,
      L.ksExperiment vkOf E F A ≤
        (Q + L.rounds C) * L.roundError C F N + L.chainError Q (L.rounds C) +
          L.rootAdvantage vkOf E F A

/-- **T4′, the plain NP corollary**: T4 for a circuit with no user challenge. Same text; the
    relation then does not read the challenges (Core §5.4). -/
def Statements.KnowledgeSoundPlain : Prop :=
  ∀ (C : Circuit (Fr p)), C.ChallengeFree →
  ∀ (N Q : ℕ) (vkOf : Fr p → VerifyingKey (Fr p) G₁) (E : VerifierEnv p G₁ G₂ Gₜ)
    (F : Features),
    EnvOk E F → DeltaOf E C → (∀ τ, KeyOf (P := P) C F τ N (vkOf τ)) →
    ∀ A : L.Prover C N Q,
      L.ksExperiment vkOf E F A ≤
        (Q + L.rounds C) * L.roundError C F N + L.chainError Q (L.rounds C) +
          L.rootAdvantage vkOf E F A

/-- **T5, deferred-check soundness of the accumulator.** Fully concrete.
    * In words: for well-sized accumulators whose fixed-base names are all known, if not every
      accumulator passes the pairing check, then at most `batchErr F fc k` scalars `r` make the
      fold with weights from `r` pass it (`k` the number of accumulators).
    * Hypotheses (proposal C5): each accumulator is well sized (on both sides, as many bases as
      scalars) and names only fixed bases that `fixedBases` provides; the cut keeps `1`
      (`truncate fc.numBits 1 = 1`, weight `0` of the fold). Without the first, two ill-sized
      accumulators whose own checks panic can fold into one that passes for every `r` (layer
      H's counterexample). In the deployed recursion the accumulators come from verified proofs
      whose shape the circuit fixes, so they hold there; T6 carries them through the levels.
    * The bound depends on the profile and the cut (`fc.numBits`), not only on `k`.
    * No algebraic model, no hardness.
    * Proof sketch: the pairing is non-degenerate, so a check is `L_i = s·R_i` in `G₁ ≅ ZMod p`;
      the fold's check is `Σ w_i(r)·d_i = 0` with `d_i = L_i - s·R_i`; without truncation the
      weights are the powers of `r`, a polynomial of degree `k - 1` with `k - 1` roots at most;
      with truncation `batchErr` is the defined count (Core/Batch). Proved by layer H as
      `Accumulator.deferredCheckSound`. -/
def Statements.DeferredCheckSound : Prop :=
  ∀ (F : Features) (fc : FieldConsts (Fr p)) (params : ParamsVerifierKZG G₁ G₂)
    (fixedBases : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)),
    (∀ a ∈ accs.toList, Accumulator.WellSized a) →
    (∀ a ∈ accs.toList, Accumulator.NamesIn fixedBases a) →
    truncate (p := p) fc.numBits 1 = 1 →
    ¬ (∀ a ∈ accs.toList, KzgAcc.check (P := P) a params fixedBases = .ok true) →
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      KzgAcc.check (P := P) out params fixedBases = .ok true} (batchErr F fc accs.size)

/-- **T6, depth-bounded recursion.** Stated over a chain of levels: the level relation, the
    hypothesis that each level's circuit enforces "my accumulator is the fold of what I
    verified" (named, decision U5), and each level's knowledge error `ε i`.
    * In words: if the final proof and accumulator are accepted, a chain of `d` valid steps
      exists, except with probability `Σ ε_i + Σ fold errors`.
    * Does not say: that the hypotheses hold for the deployed circuits, nor that `ε i` follows
      from T4 below the top (decision S10).
    * Proof sketch: induction on `d`, T5 at each fold, T4 at each level; the random oracle
      inside the circuit is the named heuristic. Layer H. -/
def Statements.IvcDepthBounded : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (app : Accumulator.IvcApp p) (V : Accumulator.InnerVerifier p G₁)
    (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : ℕ)
    (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    {Sat : Array (Fr p) → W → Prop}
    (S : Accumulator.IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat),
    Accumulator.IvcEncodingOk app enc → Midfall.Assumptions.G1CodecLaws E.g1 →
    2 ^ 224 ≤ p → p < 2 ^ 256 →
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → W)
      (εKS εFold : ℕ → ENNReal),
    (∀ j ω,
      instAt (j + 1) ω = Accumulator.ivcInst app enc E.g1 (S.decode (witAt j ω)).vkRepr
        (S.decode (witAt j ω)).prevState (S.decode (witAt j ω)).prevAcc ∧
      proofAt (j + 1) ω = (S.decode (witAt j ω)).prevProof) →
    (∀ i < d, μ {ω | Accumulator.BadFold params vk (S.decode (witAt i ω))} ≤ εFold i) →
    (∀ i < d,
      (i = 0 → μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
          ¬ Sat (instAt 0 ω) (witAt 0 ω)} ≤ εKS 0) ∧
      (∀ k, i = k + 1 → μ {ω | V.AcceptsProof (Gₜ := Gₜ) params vk (instAt i ω) (proofAt i ω) ∧
          ¬ Sat (instAt i ω) (witAt i ω)} ≤ εKS i)) →
      μ (Accumulator.IvcFails app V E Hout F params vk enc d instAt proofAt) ≤
        (Finset.range d).sum εKS + (Finset.range d).sum εFold

/-- **T7, the contract corollary**: what the contract accepts despite failures, the zero-safe
    verdict accepts (`SoundDespiteFailuresZeroSafe`, proved in the main package), and then T3.
    Stated here on `ZeroSafe.Accepts`, the verdict the main package's bridge delivers.
    * Proof sketch: `ZeroSafe.Accepts` gives bytes and inputs accepted by the zero-safe
      verifier; T1's wire lemma reads the messages; T3 applies. -/
def Statements.ContractSoundCore : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (ni : ℕ) (acc : Option AccumulatorEncoding) (cd : Bytes)
    (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk → ni ≤ C.n → ni < 2 ^ 31 →
    ZeroSafe.Accepts E H F params vk ni acc cd →
      ∃ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)), inst.size = ni ∧
        verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst (msgsWire E ms) = .ok () ∧
        ms.map Msg.slot = schedule vk F ∧
        ∀ ρ : Reps (P := P) τ N ms,
          Outcome L E C F vk τ N inst ms ρ (L.challenges H E F vk inst ms)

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
    0 < C.cs.permutation.columns.size ∧ 0 < C.cs.lookups.size ∧ 0 < C.cs.trashcans.size ∧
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

/-! ## Four properties of the code, added on 2026-12-27 (T9 to T12)

Requested after the first review of the findings (SPEC §7.8). They are about the verifier's code
and the deployed key, not about the argument. `Statements.All` is unchanged; `Statements.Code`
collects these four. -/

/-- **T9, the key conditions are decided by a checker** (soundness half).
    * In words: a Boolean checker that answers `true` on a circuit guarantees the four conditions
      of `KeyOf` that are about the circuit alone: gates attached to their selector the way the
      verifier evaluates them, queries consistent, lookup selectors 0 or 1 on every row, the
      permutation well formed.
    * Why: soundness of the deployed circuits is conditional on these (SPEC §10.2, §10.4); they
      are not checked anywhere today.
    * Does not say: that the checker answers `true` on the deployed circuit. That is the second
      half, `Statements.KeyCheckAccepts`, established by running the checker on the deployed
      circuit's data (a program like `test/corpus/DeployedKey.lean`, or by the kernel on a
      literal). A checker that always answers `false` satisfies this half: the second half is
      what rules it out.
    * Proof sketch: the checker evaluates `SelectorsLinear` and `QueriesConsistent` syntactically
      on `C.cs`; for the selectors it checks that each lookup selector reads only fixed columns
      and that its value is 0 or 1 on the `n` rows; for the permutation it checks that `σ`
      permutes the usable cells and that the labels `δ^j·ω^i` are distinct. -/
def Statements.KeyCheckSound (check : Circuit (Fr p) → Bool) : Prop :=
  ∀ C : Circuit (Fr p), check C = true →
    SelectorsLinear C ∧ QueriesConsistent C.cs ∧ LookupSelectorsBoolean C ∧ PermutationOk C

/-- **T9, second half**: the checker accepts the given circuit (the deployed one). -/
def Statements.KeyCheckAccepts (check : Circuit (Fr p) → Bool) (C : Circuit (Fr p)) : Prop :=
  check C = true

/-- **T10, which panics remain on adversarial input.**
    * In words: for a well-formed key and environment and fewer than `2^31` public inputs, the
      Reference verifier stops at a branch that is a panic in the Rust code at only two sites:
      the lookup denominator at `plonk/logup.rs:460`, and the inversion of `x3 - point` at
      `poly/kzg/mod.rs:479`. Every other rejection is an ordinary error.
    * Why this form (proposal C7): the first site is reachable by any prover, who writes a
      lookup input evaluation as `−β` (event A1; SPEC §10.7a): a denial of service on Rust
      callers. The second fires when `x3` is one of the opening points, a hash event counted with
      the bad challenges. A hypothesis that excluded them would hide the first; the statement
      instead proves that no other site of the 78 on the call graph is reachable.
    * Hypotheses: `EnvOk`; the key is the key of some circuit (`KeyOf`, stronger than needed:
      research 15 §5.1 lists the narrower conditions, `KeyShape`, `QueriesConsistent`, the
      fixed-commitment and query bounds, `permQueried`; narrowing it is a later strengthening);
      `inst.size < 2^31`, below which Rust's `max_instance_len as i32` does not wrap
      (`plonk/verifier.rs:370`).
    * Does not say: anything about time or memory; when the two sites fire (see
      `Proofs/Algebra/Stages/QuotientV/Linearize.lean`, `linearize_panics_iff`, for the first).
    * Proof sketch: walk `prepare` stage by stage (research 15 §5.2): `parseTrace` and
      `readAlgebra` raise no panic under the key's shape and the input bound; `linearize`'s only
      panic is A1; `collectQueries`, the point sets, `buildQ` and the MSMs raise none; `fEval`'s
      only panic is `x3` on a point. -/
def Statements.NoPanic : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (τ : Fr p) (N : ℕ),
    EnvOk E F → KeyOf (P := P) C F τ N vk →
    ∀ (inst : Array (Fr p)) (π : Bytes) (site : String), inst.size < 2 ^ 31 →
      verify (Gₜ := Gₜ) E H F params vk inst π = .error (Fault.panic site) →
        site = "proofs/src/plonk/logup.rs:460" ∨ site = "proofs/src/poly/kzg/mod.rs:479"

/-- **T11, one accepted encoding per proof.**
    * In words: an accepted proof has exactly the length the key fixes (48 bytes per point, 32
      per scalar, in the key's schedule), and two accepted proofs that carry the same messages
      are the same bytes.
    * Why: rules out malleability at the byte level, which matters where proofs serve as
      identifiers.
    * Does not say: that a different accepted proof of the same statement cannot be made from
      this one by changing the messages (that would be simulation extractability, out of scope).
    * Proof sketch: `verify_iff_scheduled` (layer A) gives `π = msgsWire E ms` with the key's
      slots; the codec laws of `EnvOk` make the point and scalar encodings canonical, so
      `msgsWire` is injective on lists with a fixed slot pattern. -/
def Statements.CanonicalProof : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁), EnvOk E F → KeyShape vk F →
    ∀ (inst : Array (Fr p)) (π π' : Bytes),
      verify (Gₜ := Gₜ) E H F params vk inst π = .ok () →
        π.size = ((L.schedule vk F inst).map (fun isPoint => if isPoint then 48 else 32)).sum ∧
        (verify (Gₜ := Gₜ) E H F params vk inst π' = .ok () →
          readMsgs (Gₜ := Gₜ) E H F vk inst π = readMsgs (Gₜ := Gₜ) E H F vk inst π' → π = π')

/-- **T12, the public inputs are bound by the hash chain** (proposal C17).
    * In words: if two runs with the same key, schedule and hash give the same chain digests,
      then they have the same public inputs and the same messages except the last (which enters
      no hash input), or two of the runs' own hash inputs collide. The second conjunct is the
      inputs-only form: for any message lists and inputs shorter than `p`, equal digests give
      equal inputs or a collision among the runs' own hash inputs.
    * `digests` is the list of chain digests of a run (`runDigests`, layer A's
      `chainDigests`), `queries` the list of hash inputs (`queriesOf`).
    * Does not say: anything about unequal-size runs with `p` or more inputs (chapter L §3-§4). -/
def Statements.InputsBound
    (digests : Hash → VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ →
      Array (Fr p) → List (Msg (Fr p) G₁) → List H256)
    (queries : Hash → VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ →
      Array (Fr p) → List (Msg (Fr p) G₁) → List Bytes) : Prop :=
  (∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (vk : VerifyingKey (Fr p) G₁),
    EnvOk E F → KeyShape vk F →
    ∀ (inst inst' : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁)),
      ms.map Msg.slot = schedule vk F → ms'.map Msg.slot = schedule vk F →
      digests H E F vk inst ms = digests H E F vk inst' ms' →
        (inst = inst' ∧ ms.dropLast = ms'.dropLast) ∨
          ∃ a ∈ queries H E F vk inst ms, ∃ b ∈ queries H E F vk inst' ms',
            a ≠ b ∧ H a = H b) ∧
  (∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (vk : VerifyingKey (Fr p) G₁),
    EnvOk E F → KeyShape vk F →
    ∀ (inst inst' : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁)),
      inst.size < p → inst'.size < p →
      digests H E F vk inst ms = digests H E F vk inst' ms' →
        inst = inst' ∨
          ∃ a ∈ queries H E F vk inst ms, ∃ b ∈ queries H E F vk inst' ms',
            a ≠ b ∧ H a = H b)

/-- **The four code properties together** (T9's first half, T10, T11, T12). -/
def Statements.Code (check : Circuit (Fr p) → Bool)
    (digests : Hash → VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ →
      Array (Fr p) → List (Msg (Fr p) G₁) → List H256)
    (queries : Hash → VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ →
      Array (Fr p) → List (Msg (Fr p) G₁) → List Bytes) : Prop :=
  Statements.KeyCheckSound (p := p) check ∧
  Statements.NoPanic (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) ∧
  Statements.CanonicalProof L ∧ Statements.InputsBound (P := P) digests queries

/-- **The bad sets are small** (T3's counts, SPEC §6.3; proposal C19): for every round `j` and
    every prefix fixed before it, the bad set of the round has at most `roundDegree` elements. -/
def Statements.BadSetsSmall (L : Layers p G₁ G₂ Gₜ) : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (j : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)),
    j < L.rounds C →
    AtMost (L.badSet E C F vk N inst j ms polys chPrefix) (L.roundDegree E C F N j)
