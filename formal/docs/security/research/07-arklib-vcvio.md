# 07 — ArkLib, VCVio and CompPoly at the pinned revisions: what they offer, what they do not

Status of this file: complete (sections 0 to 6). Sections 0 to 5 describe the **pinned** revisions and were read from source; section 6 describes upstream `main` and was read second-hand through a web fetch tool.

## Key findings (read this first)

1. **"No sorry" excludes nothing relevant at the pin; absence does.** Two `sorry`s in ArkLib (coding theory), none in VCVio, CompPoly, PolyFun. What is missing at the pin: any Fiat-Shamir soundness theorem, chained-hash or duplex-sponge Fiat-Shamir, an IOP + commitment compiler, KZG extractability and any algebraic-group-model use in ArkLib, batched KZG opening, LogUp, halo2-style gates/trash/multi-phase (2.20).
2. **Proved and reusable at the pin.** The legacy-layer vocabulary (`rbrKnowledgeSoundnessWith`, named extractors, guarded bridge with error `∑ i, ε i`, guarded n-ary sequential composition, `liftContext`), with vanilla Plonk and Spartan as worked templates (2.5, 2.6, 2.13, 2.15); VCVio's probability toolkit, lazy random oracle, bad-query bounds on infinite key domains, query bounds (3.3–3.7); VCVio's generic group model with pairings, Fuchsbauer–Kiltz–Loss algebraic adversaries, and unconditional generic bounds for (q₁,q₂)-DLog, t-SDH, ARSDH (3.9).
3. **Vacuity traps proved inside the libraries.** Existential-extractor knowledge soundness is plain soundness (`knowledgeSoundness_iff_relationSoundness`); `∀ adversary` assumptions are false (`not_tSdhAssumption_univ`). Name the extractor and the reduction (5.7).
4. **Where to state things (at the pin).** IT layer: ArkLib legacy `OracleVerifier.rbrKnowledgeSoundnessWith` per argument, composed (5.2). Top-level theorem for `Reference.verify`: a local game over VCVio (lazy oracle `Bytes →ₒ H256`, `IsTotalQueryBound`, `GroupModel.Interaction.Adversary`, named extractor, named PairingDLog reduction), because ArkLib's `knowledgeSoundnessWith` has a fixed statement, no query bound and an unrestricted prover (5.4, 5.6).
5. **Bridging the pure verifier.** `Reference.verify … H …` equals `evalWithAnswerFn (QueryImpl.ofFn H) (verifyM …)` for a small oracle twin obtained by factoring the verifier through its hash chain; `Bytes` is infinite, so use the lazy oracle, never a uniform function (5.3 (a), (b)). The transcript is a single-hash chain with non-uniform challenges (`frOfDigest`): a local chained-hash Fiat-Shamir theorem is needed (5.3 (c), (d)).
6. **Open modelling risks.** In an AGM proof hash queries must carry representations, but `Reference` hashes bytes (5.4 point 2); the SRS must be sampled inside the game, so the key is a function of the SRS (5.4 point 1).
7. **Upstream has moved a lot in five weeks, on the same toolchain and the same mathlib revision** (6.1): adaptive, query-bounded NARG notions with named extractors; Fiat-Shamir knowledge soundness from round-by-round knowledge soundness (`(q + k)·e`); duplex-sponge Fiat-Shamir knowledge soundness; KZG extraction in the AGM reduced to PairingDLog; the LogUp algebra core. But the legacy Plonk and Spartan templates were deleted, the IT layer's home upstream is the interaction layer, and `ArkLib/Data/GroupTheory/PrimeOrder.lean` (imported by `Reference`) returns HTTP 404 on `main` (6.2–6.4). **Decide the pin before writing the skeleton.**

Conventions used below.

- `W` = `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`
- `L` = `W/formal/.lake/packages`
- `A` = `L/ArkLib/ArkLib`, `V` = `L/VCVio/VCVio`, `C` = `L/CompPoly/CompPoly`
- "sorry-free (grep)" means: `grep -w sorry` on the file returns nothing, or only comment text. "closure checked" means that in addition I read the proof and the named lemmas it uses and found no `sorry`. I did not run `#print axioms` (no builds allowed), so every "closure" claim is by source reading plus the libraries' own axiom gates, described in section 0.

## 0. Pins and global facts

| Package | Revision | Commit date and subject | Toolchain |
|---|---|---|---|
| ArkLib | `608f550b89b881cc1c9c6c32825fcc61b53c96ab` | 2026-11-18, "chore(deps): update ArkLib to Lean v4.36.0 (#1527)" | `leanprover/lean4:v4.36.0` |
| VCVio | `f1e63c780de398fb62206dd5890f27e1ad64e0e6` | 2026-11-18, "feat(Rewinding): charge reruns by their query cost (#1166)" | `leanprover/lean4:v4.36.0` |
| CompPoly | `afb9b1363984a70f10e24bd597f6ff40ebc8afbb` | 2026-11-18, "chore: bump Lean and Mathlib to v4.36.0 (#417)" | `leanprover/lean4:v4.36.0` |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | (pinned last in `W/formal/lakefile.toml`) | — |
| PolyFun (transitive, via VCVio) | `528b3b1fda285487e55704409bd1b058dc18fcad` | — | — |

Sources: `W/formal/lakefile.toml` lines 16-19 and 29-32, `W/formal/lake-manifest.json`, `W/formal/lean-toolchain` (`leanprover/lean4:v4.36.0`), and `git log -1` in each package directory.

Sizes (all `.lean` files in the package checkout, tests and scripts included): ArkLib 1530 files / 404,384 lines (library proper `A`: 1213 files / 350,131 lines); VCVio 1767 files / 461,532 lines; CompPoly 560 files / 144,798 lines.

**Sorry status, whole libraries.**

- ArkLib: exactly two real `sorry` terms in `A`, both in coding theory and irrelevant here:
  `A/Data/CodingTheory/ProximityGap/CapacityBounds.lean:341` and `A/Data/CodingTheory/ListDecodability/Bounds/ReedSolomon.lean:729`. Every other occurrence of the word is inside a comment or docstring. `L/ArkLib/scripts/axiom_baseline.json` has `"sorry": []`, `"nonstandard": []`, and a `"solicited"` list with the two declarations `CodingTheory.exists_rs_epsCa_large_near_capacity` and `CodingTheory.rs_random_domain_lambda_le`. `L/ArkLib/README.md:163-168` and `L/ArkLib/AGENTS.md` state the policy: no admitted proof merges into `main`; new declarations may depend only on `propext`, `Classical.choice`, `Quot.sound`; nothing outside the solicited list may depend on the two solicited proofs. There are no `axiom` declarations under `A`.
- VCVio: zero `sorry` terms under `V` (the word occurs only in `lakefile.lean`, one docstring, and the axiom-sweep script and its fixtures). The only `axiom` declarations are test fixtures under `L/VCVio/scripts/VCVioAxiomSweepTestFixtures/`.
- CompPoly: zero real `sorry` terms (all occurrences are commented-out lines in `C/Fields/PrattCertificate.lean` or the sweep script).

Consequence for decision 7 ("no theorem with `sorry` in its proof closure may be used"): at these pins the constraint excludes nothing that is relevant to this task. What limits reuse is not `sorry` but **absence**: several theorems the spec needs do not exist at all (section 2.20 lists them).

**ArkLib has two layers.** (`L/ArkLib/README.md:58-88`.) The *legacy layer* `A/OracleReduction/` (fixed-shape `ProtocolSpec n`, `OracleReduction`, `Verifier`, security notions) is what every finished protocol uses, including Plonk and KZG. The *interaction layer* `A/Interaction/` (interaction trees over PolyFun) is the announced replacement; it has generic theory (including state-restoration knowledge soundness) and one protocol (Sum-check). "A theorem in one layer does not by itself prove a theorem about the other." The project states it gives no backward-compatibility guarantee until the port is complete.

## 1. Directory maps

File and line counts are of `.lean` files at the pin (`find … | wc`). "Relevant" = relevant to this project.

### 1.1 ArkLib (`A`, 1,213 files / 350,131 lines)

| Module group | Files / lines | One line |
|---|---|---|
| `AGM/Basic.lean` | 1 / 52 | `GroupRepresentation` (a group element with a coefficient vector over a basis); imported by nothing but the umbrella and its test. Not an AGM. |
| `Commitments/Functional/Basic.lean` | 1 / 385 | Oracle ("functional") commitment schemes: `Commitment.Scheme`, `perfectCorrectness`, `binding`, `extractability`, `functionBinding` (definitions only). Relevant. |
| `Commitments/Functional/KZG/` | part of 70 / 22,423 | Single-polynomial single-point KZG: definitions, correctness, evaluation binding ⇒ t-SDH, function binding ⇒ ARSDH. Relevant. |
| `Commitments/Functional/{BitZ,Hachi}/` | rest of the 70 files | Lattice and hash-based polynomial commitments. Not relevant. |
| `Commitments/Ordinary/` | 6 / 353 | Plain commit-reveal schemes (`Basic`, `SimpleRO`, Ajtai). Not relevant. |
| `Data/CodingTheory/` | 416 / 142,125 | Reed-Solomon, proximity gaps, list decoding (holds the two `sorry`s). Not relevant. |
| `Data/Polynomial/` | 82 / 23,142 | Univariate helpers: `FiniteDomainQuotient` (zero on a domain ⇔ divisible by nodal), `PermutationFingerprint`, `AffineFactorBadChallenge`, splitting, interpolation. Relevant (counting lemmas). |
| `Data/MvPolynomial/` | 22 / 5,022 | Multilinear extensions, degree lemmas. Marginal. |
| `Data/Probability/` | 6 / 1,437 | `Instances.lean`: Schwartz–Zippel and uniform-sample counting in `Pr{…}` form; `Uniform.lean`: `SampleableType` on subtypes/finsets. Relevant. |
| `Data/GroupTheory/PrimeOrder.lean` | 1 / 51 | `PrimeOrderWith G p`. Already imported by `Reference` (`W/formal/Midfall/Reference/Common/Curve.lean`). |
| `Data/EllipticCurve/` | 1 / 184 | BN254 curve, marked experimental. Not relevant (the project is BLS12-381, abstract). |
| `Data/Hash/Poseidon2.lean` | 1 / 695 | Poseidon2 permutation as a function. Not the accumulator's Poseidon sponge. |
| `Data/{Domain,Fin,Finset,Lattices,Matrix,Classes,…}` | ~80 / ~18,000 | Support material. |
| `Interaction/Core/` | 20 / 7,148 | New layer: interaction trees, strategies (over PolyFun). |
| `Interaction/Oracle/` | 40 / 12,477 | New layer: oracle protocols, runtime, `Security/` (knowledge certificates, **state-restoration knowledge soundness**). Relevant as theorem or template. |
| `OracleReduction/` (root files) | 10 / 3,587 | Legacy layer: `Basic.lean` (provers, verifiers, reductions), `OracleInterface.lean`, `Execution.lean`, `ProtocolSpec.lean`. Relevant. |
| `OracleReduction/ProtocolSpec/` | 3 / 2,136 | `ProtocolSpec n`, transcripts, `seqCompose` of specs, challenge oracles. Relevant. |
| `OracleReduction/Security/` | 31 / 10,751 | Completeness, soundness, knowledge soundness, round-by-round notions, guarded verifiers, bridges. Relevant (the vocabulary). |
| `OracleReduction/Composition/` | 22 / 6,337 | Sequential composition (binary and n-ary) and its security theorems. Relevant. |
| `OracleReduction/LiftContext/` | 4 / 2,241 | Lifting a reduction to a larger statement/witness context through lenses, with theorems for every notion. Relevant (component reuse). |
| `OracleReduction/FiatShamir/` | 2 / 915 | Basic Fiat-Shamir transform and its completeness. No soundness. Relevant (as a gap). |
| `OracleReduction/BCS/` | 1 / 73 | Placeholder; the BCS/PIOP+PCS compiler is not formalized. |
| `ProofSystem/Component/` | 11 / 2,793 | Reusable one-step reductions: `QuotientZeroTest`, `GeneratorBatch`, `SendWitness`, `SendClaim`, `CheckClaim`, `RandomQuery`, `ReduceClaim`, `DoNothing`, … Relevant. |
| `ProofSystem/ConstraintSystem/` | 6 / 901 | Relations: `Plonk.lean`, `Lookup.lean` (32 lines), `R1CS`, `MemoryChecking`, Plonkish sketch. Marginal. |
| `ProofSystem/Plonk/` | 21 / 3,604 | Vanilla Plonk as an oracle reduction, with completeness and (rbr) knowledge soundness. Relevant as template; not halo2. |
| `ProofSystem/Spartan/` | 20 / 3,418 | Spartan as an oracle reduction, full error ledger. Best template. |
| `ProofSystem/Sumcheck/` | 40 / 9,075 | Sum-check in both layers. Template. |
| `ProofSystem/{Fri,BatchedFri,Stir,Binius,RingSwitching,ToyProblem}/` | 155 / 44,302 | Hash-based and other systems. Not relevant. |
| `Relation/Basic.lean` | 1 / 99 | Relations in the interaction layer. |
| `ToCompPoly/`, `ToMathlib/` | 138 / 26,317 | Upstreaming staging areas. |

### 1.2 VCVio (`V`, 694 files / 208,374 lines; plus peers in the same checkout)

| Module group | Files / lines | One line |
|---|---|---|
| `OracleComp/` (core) | part of 167 / 46,559 | `OracleSpec`, `OracleComp`, `ProbComp`, coercions (`SubSpec`), `EvalDist` bridge. Relevant. |
| `OracleComp/SimSemantics/` | 26 / 6,143 | `QueryImpl`, `simulateQ`, spec sums, `StateT` projections, identical-until-bad. Relevant. |
| `OracleComp/QueryTracking/` | 81 / 28,183 | Logging, caching, counting; `QueryBound/`; `RandomOracle/` (lazy oracle, eager tables, **bad-query bounds on infinite domains**, programming); collisions, birthday; cost models. Relevant. |
| `OracleComp/Constructions/` | 19 files | `SampleableType` (`$ᵗ`), counting lemma, Schwartz–Zippel, `BitVec`, without-replacement. Relevant. |
| `EvalDist/` | 43 / 5,055 | `Pr{…}[…]` notation, `ProbabilityBounds` (union bounds, bad-event lemmas), `=ᵈ`, independence. Relevant. |
| `ProgramLogic/` | 55 / 15,043 | Unary and relational Hoare logics, tactics. Optional. |
| `CryptoFoundations/HardnessAssumptions/` | 32 / 7,432 | DLog, CDH, DDH, `PairingDLog` ((q₁,q₂)-DLOG), `SDH` (t-SDH, ARSDH), co-CDH, XDH, SXDH, collision resistance. Relevant. |
| `CryptoFoundations/GroupModel/` | 30 / 7,692 | **Generic group model with pairings and FKL algebraic adversaries**; proved generic bounds for DLog, CDH, DDH, (q₁,q₂)-DLog, t-SDH, ARSDH. Relevant (the AGM base). |
| `CryptoFoundations/FiatShamir/` | 39 / 17,005 | Fiat-Shamir for Σ-protocols and signatures (with and without abort), forking-based. Not a multi-round compiler. |
| `CryptoFoundations/{SeededFork,ReplayFork}.lean`, `Rewinding/`, `Fischlin/` | 2 + 18 + 11 files | Forking lemmas, rewinding extractors, Fischlin transform. Not needed for a straight-line AGM proof. |
| `CryptoFoundations/{SigmaProtocol,CommitmentScheme,RoundByRound,HashCommitment}.lean` | 4 files | Σ-protocols; ordinary commitment schemes with hiding/binding games; extensional round-by-round game families. Marginal. |
| `CryptoFoundations/{MerkleTree,VectorCommitment}/` | 80 / ~18,500 | ROM vector commitments. Not relevant. |
| `CryptoFoundations/Asymptotics/` | 8 files | Negligible functions, PPT. Not needed (concrete bounds). |
| `Schemes/` | 32 / 13,258 | Schnorr, Pedersen (uses the group model), others. Template for group-model use. |
| `Algorithms/` | 9 files | SHA-2, SHA-3/Keccak, HMAC as pure functions. `Keccak.lean` is already imported by `Reference`. |
| `Quantum/`, `Interaction/UC/`, `StateSeparating/` | 89 / ~36,700 | Not relevant. |
| peers `ToMathlib/`, `Examples/`, `HashSig/`, `LatticeCrypto/`, `Interop/`, `Extern/` | 675 files | Not relevant, except `Examples/` as style reference. |
| dependency `L/PolyFun` | — | Free monads on polynomial functors, `prEvent`, `prFail`, interaction trees. |

### 1.3 CompPoly (`C`, 401 files / 124,523 lines)

| Module group | Files / lines | One line |
|---|---|---|
| `Univariate/` | 101 / 32,215 | `CPolynomial.Raw` (coefficient arrays), `CPolynomial` (canonical), `QuotientCPolynomial`; `ToPoly/` bridge to `Polynomial R`; division, Lagrange/barycentric interpolation, vanishing polynomials, NTT, batch evaluation, root finding, Reed-Solomon. |
| `Multilinear/` | 8 / 2,982 | `CMlPolynomial R n := Vector R (2^n)` (monomial basis), `CMlPolynomialEval` (Lagrange basis), equivalence with `MvPolynomial.restrictDegree … 1`. |
| `Multivariate/` | 17 / 4,416 | `CMvPolynomial n R` (sparse), `polyRingEquiv` with `MvPolynomial (Fin n) R`. |
| `Bivariate/` | 62 / 19,948 | `CBivariate`, Guruswami–Sudan. |
| `Fields/` | 123 / 35,817 | Concrete fields with primality proofs: BLS12-381 (`Fields/BLS12_381/`, 2 files; scalar and base field), BN254, Goldilocks, BabyBear, KoalaBear, Mersenne31, binary towers, Montgomery arithmetic, `PrattCertificate`. `Reference` already imports `Fields/BLS12_381/Basic` and `PrattCertificate`. |
| `LinearAlgebra/` | 50 / 19,871 | Dense matrices, polynomial matrices. |
| `Data/`, `ToMathlib/` | 40 / 9,274 | Support. |

## 2. Notion by notion (ArkLib)

Unless a line says otherwise, every file cited in this section is sorry-free (grep) and has no `axiom`.

### 2.1 Protocol specifications

`A/OracleReduction/ProtocolSpec/Basic.lean:31`

```lean
@[ext]
structure ProtocolSpec (n : ℕ) where
  dir : Fin n → Direction
  «Type» : Fin n → Type
deriving Inhabited
```

Derived types in the same file: `MessageIdx` (:52) `= {i : Fin n // pSpec.dir i = Direction.P_to_V}`, `ChallengeIdx` (:57), `Message` (:69), `Challenge` (:77), `Messages` (:85) `:= ∀ i, pSpec.Message i`, `Challenges` (:94), `FullTranscript` (:105) `:= (i : Fin n) → pSpec.«Type» i`, `Transcript (k : Fin (n + 1))` (:262), `MessagesUpTo`, `ChallengesUpTo`. Append `++ₚ` and n-ary `seqCompose` are in `ProtocolSpec/SeqCompose.lean`.

Challenge oracles (same file):

- default interface (:704) `challengeOracleInterface`: `Query := Unit`, i.e. "give me challenge `i`"; `getChallenge` (:725); implementation `challengeQueryImpl` (:734) `: QueryImpl ([pSpec.Challenge]ₒ'challengeOracleInterface) ProbComp := fun q => $ᵗ (pSpec.Challenge q.1)`.
- **Fiat-Shamir / state-restoration oracle** (:832, :851):

```lean
def challengeOracleInterfaceSR (StmtIn : Type) (pSpec : ProtocolSpec n) :
    ∀ i, OracleInterface (pSpec.Challenge i) := fun i =>
  { Query := StmtIn × pSpec.MessagesUpTo i.1.castSucc
    toOC.spec := fun _ => pSpec.Challenge i
    toOC.impl := fun _ => read }

def srChallengeOracle (Statement : Type) {n : ℕ} (pSpec : ProtocolSpec n) :
    OracleSpec ((i : pSpec.ChallengeIdx) × (challengeOracleInterfaceSR Statement pSpec i).Query) :=
  [pSpec.Challenge]ₒ'(challengeOracleInterfaceSR Statement pSpec)

alias fsChallengeOracle := srChallengeOracle
```

  So the Fiat-Shamir "hash" of ArkLib is a family of independent oracles, one per challenge index `i`, with domain `StmtIn × (all prover messages before round i)` and range `pSpec.Challenge i`. It is **not** a sponge and **not** one byte-string hash. `srChallengeQueryImpl` (:871) samples fresh each call; `srChallengeQueryImpl'` (:881) answers from a pre-sampled table `QueryImpl (srChallengeOracle Statement pSpec) Id` carried as state.
- `Messages.deriveTranscriptSR` / alias `deriveTranscriptFS` (:947): recompute the full transcript from the messages by querying the FS oracle.

### 2.2 Provers, verifiers, oracle verifiers, reductions

`A/OracleReduction/Basic.lean`.

```lean
-- :223
structure Prover {ι : Type} (oSpec : OracleSpec ι) (StmtIn WitIn StmtOut WitOut : Type)
    {n : ℕ} (pSpec : ProtocolSpec n) extends
      ProverState n, ProverInput StmtIn WitIn (PrvState 0), ProverRound oSpec pSpec,
      ProverOutput oSpec (StmtOut × WitOut) (PrvState (Fin.last n))

-- :248
structure Verifier {ι : Type} (oSpec : OracleSpec ι) (StmtIn StmtOut : Type)
    {n : ℕ} (pSpec : ProtocolSpec n) where
  verify : StmtIn → FullTranscript pSpec → OptionT (OracleComp oSpec) StmtOut

-- :323
structure OracleVerifier {ι : Type} (oSpec : OracleSpec ι)
    (StmtIn : Type) {ιₛᵢ : Type} (OStmtIn : ιₛᵢ → Type)
    (StmtOut : Type) {ιₛₒ : Type} (OStmtOut : ιₛₒ → Type)
    {n : ℕ} (pSpec : ProtocolSpec n)
    [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)] [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
    [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)] where
  verify : StmtIn → pSpec.Challenges →
    OptionT (OracleComp (oSpec + ([OStmtIn]ₒ + [pSpec.Message]ₒ))) StmtOut
  outputOracle :
    OracleOutputEmbedding OStmtIn pSpec.Message OStmtOut ⊕
      OracleOutputSimulation oSpec OStmtIn OStmtOut pSpec

-- :638 / :646
structure Reduction ... where
  prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec
  verifier : Verifier oSpec StmtIn StmtOut pSpec
structure OracleReduction ... where
  prover : OracleProver oSpec StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec
  verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec
```

- `OracleVerifier.toVerifier` (:484) turns an oracle verifier into a plain verifier on `StmtIn × ∀ i, OStmtIn i` by answering its queries from the messages in the clear (`OracleInterface.simOracle2`). **All oracle-level security notions are defined through `toVerifier`** (2.4), so the oracle statements are *arguments of the relation*, which is exactly the shape of a polynomial IOP.
- `Proof` (:672) `:= Reduction oSpec Statement Witness Bool Unit pSpec`; `OracleProof` (:682); `OracleProofVerifier` (:693).
- **Non-interactive**: `NonInteractiveProver` (:741), `NonInteractiveVerifier` (:747), `NonInteractiveReduction` (:753):

```lean
@[reducible] def NonInteractiveVerifier (Message : Type) {ι : Type} (oSpec : OracleSpec ι)
    (StmtIn StmtOut : Type) :=
  Verifier oSpec StmtIn StmtOut ⟨!v[.P_to_V], !v[Message]⟩
```

  i.e. a `Verifier` for the one-message protocol. A NARK verifier in the ROM is `NonInteractiveVerifier Proof (oSpec + hashSpec) Stmt Bool`.
- `Verifier.IsPure` (:1024), `Verifier.PureForm` (:1041); **guarded verifiers** in `A/OracleReduction/Security/Guarded.lean`: `Verifier.IsGuardedWith` (:55), `Verifier.GuardedForm` (:108)

```lean
def IsGuardedWith (V : Verifier oSpec StmtIn StmtOut pSpec)
    (check : StmtIn → FullTranscript pSpec → Bool)
    (out : StmtIn → FullTranscript pSpec → StmtOut) : Prop :=
  ∀ stmt tr, V.verify stmt tr = if check stmt tr then pure (out stmt tr) else failure
```

  and `isGuarded_iff_isTotalQueryBound_zero` (:82): a verifier is guarded exactly when its `verify` makes no query to the ambient oracle `oSpec`. Almost every finished composition and bridge theorem requires guardedness (2.6, 2.13). **Consequence for us**: a Fiat-Shamir verifier, which queries the hash, is *not* guarded with respect to the hash oracle; the guarded theorems apply to the interactive (public-coin) verifier only.
- Execution: `A/OracleReduction/Execution.lean`: `Prover.run` (:102), `Verifier.run` (:132), `Reduction.run` (:162) `: OptionT (OracleComp (oSpec + [pSpec.Challenge]ₒ)) ((FullTranscript pSpec × StmtOut × WitOut) × StmtOut)`, `Reduction.runWithLog` (:356).

### 2.3 Completeness

`A/OracleReduction/Security/Basic.lean:87`

```lean
def completeness (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (reduction : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (completenessError : ℝ≥0) : Prop :=
  ∀ stmtIn : StmtIn, ∀ witIn : WitIn, (stmtIn, witIn) ∈ relIn →
    let pImpl : QueryImpl (oSpec + [pSpec.Challenge]ₒ) (StateT σ ProbComp) :=
      QueryImpl.addLift impl challengeQueryImpl
    Pr{let ⟨⟨_, (prvStmtOut, witOut)⟩, stmtOut⟩ ← OptionT.mk do
      (simulateQ pImpl (reduction.run stmtIn witIn).run).run' (← init)}[
        (stmtOut, witOut) ∈ relOut ∧ prvStmtOut = stmtOut] ≥ 1 - completenessError
```

with ambient `(init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))` (:43). `perfectCompleteness` (:101), `perfectCompleteness_of_run_support` (:191, proved). `OracleReduction.completeness` (:448) is the same through `toReduction`.

This notion is about an honest **prover object**; it is not what decision 3 asks for (see section 5.3).

### 2.4 Soundness and knowledge soundness

Same file.

```lean
-- :242
def Extractor.Straightline :=
  StmtIn → WitOut → FullTranscript pSpec → QueryLog oSpec → QueryLog oSpec →
  OptionT (OracleComp oSpec) WitIn

-- :266
def soundness (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) (soundnessError : ℝ≥0) : Prop :=
  ∀ WitIn WitOut : Type, ∀ witIn : WitIn,
  ∀ prover : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec, ∀ stmtIn ∉ langIn,
    let pImpl : QueryImpl (oSpec + [pSpec.Challenge]ₒ) (StateT σ ProbComp) :=
      impl.addLift challengeQueryImpl
    letI reduction := Reduction.mk prover verifier
    Pr{let ⟨_, stmtOut⟩ ← OptionT.mk do
      (simulateQ pImpl (reduction.run stmtIn witIn).run).run' (← init)}[
        stmtOut ∈ langOut] ≤ soundnessError

-- :298
def knowledgeSoundnessWith
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (extractor : Extractor.Straightline oSpec StmtIn WitIn WitOut pSpec)
    (knowledgeError : ℝ≥0) : Prop :=
  ∀ Aux : Type, ∀ stmtIn : StmtIn, ∀ aux : Aux,
  ∀ prover : Prover oSpec StmtIn Aux StmtOut WitOut pSpec,
    let pImpl : QueryImpl (oSpec + [pSpec.Challenge]ₒ) (StateT σ ProbComp) :=
      impl.addLift challengeQueryImpl
    let exec := do
      let ⟨⟨⟨transcript, ⟨_, witOut⟩⟩, stmtOut⟩, proveQueryLog, verifyQueryLog⟩
        ← (Reduction.mk prover verifier).runWithLog stmtIn aux
      let extractedWitIn? ←
        liftM (extractor stmtIn witOut transcript proveQueryLog.fst verifyQueryLog).run
      return (stmtIn, extractedWitIn?, stmtOut, witOut)
    Pr{let ⟨stmtIn, extractedWitIn?, stmtOut, witOut⟩ ← OptionT.mk do
      (simulateQ pImpl exec.run).run' (← init)}[
        (∀ extractedWitIn ∈ extractedWitIn?, (stmtIn, extractedWitIn) ∉ relIn) ∧
          (stmtOut, witOut) ∈ relOut] ≤ knowledgeError

-- :353
def knowledgeSoundness (relIn) (relOut) (verifier) (knowledgeError : ℝ≥0) : Prop :=
  ∃ extractor : Extractor.Straightline oSpec StmtIn WitIn WitOut pSpec,
    verifier.knowledgeSoundnessWith init impl relIn relOut extractor knowledgeError
```

`OracleVerifier.soundness` (:469), `.knowledgeSoundnessWith` (:477), `.knowledgeSoundness` (:488) are the same notions on `verifier.toVerifier`.

Four facts about these definitions matter for a non-vacuous spec.

1. **The statement is fixed, not adaptive.** The game quantifies `∀ stmtIn` outside the probability. For a NARK in the ROM with an SRS the adversary must choose the statement after seeing the SRS and after hash queries; this notion does not say that. (The docstring at :215 notes the alternative "seed the definition with `chooseStmtIn : OracleComp oSpec StmtIn`", not implemented.)
2. **The existential form is equivalent to plain soundness.** `A/OracleReduction/Security/UnboundedExtraction.lean:194` `Verifier.knowledgeSoundness_iff_relationSoundness`: because the extractor is an arbitrary Lean function, `knowledgeSoundness` ⟺ `relationSoundness` (:126), via the classical selector `Extractor.Straightline.choose` (:113). ArkLib's own docstrings say advertised statements must use the *named* form `knowledgeSoundnessWith`. **Our spec must name its extractor**; an `∃ extractor` theorem would carry no knowledge content.
3. **The prover is an unrestricted Lean function.** For an information-theoretic IOP this is right. For a computational step (KZG) a statement of the form `∀ prover, Pr[...] ≤ ε` is *false* (a classical-choice prover reads the trapdoor from the SRS; ArkLib proves this: `Groups.not_tSdhAssumption_univ`, 2.12). Computational statements must be reductions or be restricted to an adversary class.
4. **No query bound appears.** The definitions never mention the number of oracle queries; a ROM bound `Q·ε` needs a query-bounded adversary class (VCVio `IsTotalQueryBound`, section 3) that these definitions do not take.

Zero knowledge: only a `Simulator` structure (:424) and the comment "Honest-verifier zero-knowledge is not yet formalized" (:429). (Out of scope for us anyway.)

### 2.5 Round-by-round soundness and knowledge soundness

`A/OracleReduction/Security/RoundByRound.lean`.

```lean
-- :77
structure Extractor.RoundByRound (oSpec : OracleSpec ι) (StmtIn WitIn WitOut : Type) {n : ℕ}
    (pSpec : ProtocolSpec n) (WitMid : Fin (n + 1) → Type) where
  extractIn : StmtIn → WitMid 0 → WitIn
  extractMid : (m : Fin n) → StmtIn → Transcript m.succ pSpec → WitMid m.succ → WitMid m.castSucc
  extractOut : StmtIn → FullTranscript pSpec → WitOut → WitMid (.last n)

-- :188
structure Verifier.StateFunction (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) where
  toFun : (m : Fin (n + 1)) → StmtIn → Transcript m pSpec → Prop
  toFun_empty : ∀ stmt, toFun 0 stmt default → stmt ∈ langIn
  toFun_next : ∀ m, pSpec.dir m = .P_to_V → ∀ stmt tr, ¬ toFun m.castSucc stmt tr →
    ∀ msg, ¬ toFun m.succ stmt (tr.concat msg)
  toFun_full : ∀ stmt tr, ¬ toFun (.last n) stmt tr →
    Pr{let stmtOut ← (OptionT.mk do
      (simulateQ impl (verifier.run stmt tr)).run' (← init))}[stmtOut ∈ langOut] = 0

-- :217
structure Verifier.KnowledgeStateFunction (relIn) (relOut) (verifier)
    {WitMid : Fin (n + 1) → Type}
    (extractor : Extractor.RoundByRound oSpec StmtIn WitIn WitOut pSpec WitMid) where
  toFun : (m : Fin (n + 1)) → StmtIn → Transcript m pSpec → WitMid m → Prop
  toFun_empty : ∀ stmtIn witMid,
    toFun 0 stmtIn default witMid → ⟨stmtIn, extractor.extractIn stmtIn witMid⟩ ∈ relIn
  toFun_next : ∀ m, pSpec.dir m = .P_to_V →
    ∀ stmtIn tr msg witMid, toFun m.succ stmtIn (tr.concat msg) witMid →
      toFun m.castSucc stmtIn tr (extractor.extractMid m stmtIn (tr.concat msg) witMid)
  toFun_full : ∀ stmtIn tr witOut,
    Pr{let stmtOut ← (OptionT.mk do
      (simulateQ impl (verifier.run stmtIn tr)).run' (← init))}[(stmtOut, witOut) ∈ relOut] > 0 →
    toFun (.last n) stmtIn tr (extractor.extractOut stmtIn tr witOut)

-- :464
def rbrSoundness (langIn : Set StmtIn) (langOut : Set StmtOut)
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (rbrSoundnessError : pSpec.ChallengeIdx → ℝ≥0) : Prop :=
  ∃ stateFunction : verifier.StateFunction init impl langIn langOut,
  ∀ stmtIn ∉ langIn, ∀ i : pSpec.ChallengeIdx, ∀ transcript : Transcript i.1.castSucc pSpec,
    Pr{let challenge ← $ᵗ (pSpec.Challenge i)}[
      ¬ stateFunction i.1.castSucc stmtIn transcript ∧
        stateFunction i.1.succ stmtIn (transcript.concat challenge)] ≤ rbrSoundnessError i

-- :509
def rbrKnowledgeSoundnessWith (relIn) (relOut) (verifier)
    (WitMid : Fin (n + 1) → Type)
    (extractor : Extractor.RoundByRound oSpec StmtIn WitIn WitOut pSpec WitMid)
    (kSF : verifier.KnowledgeStateFunction init impl relIn relOut extractor)
    (rbrKnowledgeError : pSpec.ChallengeIdx → ℝ≥0) : Prop :=
  ∀ stmtIn : StmtIn, ∀ i : pSpec.ChallengeIdx, ∀ transcript : Transcript i.1.castSucc pSpec,
    Pr{let challenge ← $ᵗ (pSpec.Challenge i)}[
      ∃ witMid,
        ¬ kSF i.1.castSucc stmtIn transcript
          (extractor.extractMid i.1 stmtIn (transcript.concat challenge) witMid) ∧
          kSF i.1.succ stmtIn (transcript.concat challenge) witMid] ≤ rbrKnowledgeError i
```

`rbrKnowledgeSoundness` (:487) is the existential closure; `OracleVerifier.rbrSoundness` (:596), `.rbrKnowledgeSoundness` (:605), `.rbrKnowledgeSoundnessWith` (:615) go through `toVerifier`.

This is the notion to state the information-theoretic layer in: **it is a statement over one fixed prefix and one fresh uniform challenge, with no prover and no oracle state**, so it is a pure counting statement ("at most d of |F| challenges are bad") and it is exactly what Fiat-Shamir consumes.

Proved bridges (all sorry-free; closure checked for the two I rely on below):

- `A/OracleReduction/Security/GuardedBridges.lean:93` `Verifier.GuardedForm.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith`:

```lean
theorem GuardedForm.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith
    (G : V.GuardedForm) (K : V.KnowledgeStateFunction init impl relIn relOut E)
    {ε : pSpec.ChallengeIdx → ℝ≥0}
    (h : V.rbrKnowledgeSoundnessWith init impl relIn relOut WitMid E K ε) :
    V.knowledgeSoundnessWith init impl relIn relOut E.foldExtractor (∑ i, ε i)
```

  where `Extractor.RoundByRound.foldExtractor` (:31) is the explicit backward fold of the rbr extractor over the actual transcript. Oracle form: `OracleVerifier.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith_of_guarded` (:151). Closure: the proof uses `GuardedForm.knowledgeSoundnessWith_of_output_transcript_event` (`Security/Acceptance.lean:167`), `prob_terminal_event_le_of_badEvents` (`Security/Accumulation.lean:180`), `badEventState` (`Security/BadEvents.lean:85`), all in sorry-free files. Confidence: high.
- `A/OracleReduction/Security/GuardedSoundness.lean:192` `Verifier.GuardedForm.soundness_of_rbrSoundness`, `:214` `OracleVerifier.soundness_of_rbrSoundness_of_guarded`, `:75` `rbrSoundness_of_rbrKnowledgeSoundnessWith`.
- `A/OracleReduction/Security/Implications.lean:76` `rbrSoundness_iff_rbrKnowledgeSoundness [Nonempty WitIn]`: the existential rbr knowledge notion collapses to rbr soundness for inhabited `WitIn` (same caveat as 2.4 item 2: use the `…With` form).
- Special soundness / transcript trees: `Security/SpecialSoundness.lean:78` `Verifier.specialSound`, `Security/TranscriptTree/`, `Security/CoordinateWiseSpecialSoundness/` (tree-based extractors, used by Hachi). Not needed for Plonk-style arguments, which are straightline.
- Rewinding: `Security/Rewinding.lean` (54 lines) only declares `Extractor.Rewinding` (:39) and says "their execution is not yet formalized".

### 2.6 Sequential composition and its security theorems

Definitions: `A/OracleReduction/Composition/Sequential/Append/Basic.lean` (`Prover.append`, `Verifier.append`, `Reduction.append`, `OracleVerifier.append`, `OracleReduction.append`), `Composition/Sequential/General.lean` (`Verifier.seqCompose`, `OracleVerifier.seqCompose`, `OracleReduction.seqCompose` for a finite chain `Fin m`). `Composition/Parallel/Basic.lean` is a 16-line stub.

Proved composition theorems (sorry-free files):

| Notion | Binary | n-ary | Hypotheses |
|---|---|---|---|
| Completeness | `Append/Completeness.lean:140` `append_completeness_of_pure_verifiers`, `:98` `append_completeness_of_prover_factorization`; `Sequential/GuardedCompleteness.lean:153` `append_completeness_of_guarded_verifiers` | `Sequential/Completeness.lean:30` `seqCompose_completeness_of_pure`; `Sequential/GuardedNary.lean` | pure or guarded verifiers; state-uniform suffix |
| Soundness | `Append/Security.lean:65` `Verifier.append_soundness` (error `ε₁ + ε₂`) | — | `[V₁.IsGuarded]`, second bound "from every deterministic oracle state" `∀ s : σ, V₂.soundness (pure s) impl …` |
| Knowledge soundness | `Append/Security.lean:103` `Verifier.append_knowledgeSoundnessWith` (error `ε₁ + ε₂`, extractor `G₁.appendExtract e₁ e₂`) | — | guarded first verifier, pure transcript-and-output extractors, second bound from every state |
| rbr soundness | `Append/RoundByRound.lean:37` `append_rbrSoundness_of_pure_first` | — | pure first verifier |
| **rbr knowledge soundness** | `Append/GuardedRoundByRound.lean:573` `Verifier.append_rbrKnowledgeSoundnessWith_of_guarded_first` | `Sequential/GuardedRoundByRound.lean:38` `Verifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded`, `:97` `OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded` | every component guarded and rbr knowledge sound between consecutive relations |

The n-ary statement (copied, `Sequential/GuardedRoundByRound.lean:38`):

```lean
theorem seqCompose_rbrKnowledgeSoundnessWith_of_guarded {m : ℕ}
    (Stmt : Fin (m + 1) → Type) (Wit : Fin (m + 1) → Type)
    {n : Fin m → ℕ} {pSpec : ∀ i, ProtocolSpec (n i)}
    [∀ i j, SampleableType ((pSpec i).Challenge j)]
    (rel : ∀ i, Set (Stmt i × Wit i))
    (V : ∀ i, Verifier oSpec (Stmt i.castSucc) (Stmt i.succ) (pSpec i))
    (G : ∀ i, (V i).GuardedForm)
    {WitMid : ∀ i, Fin (n i + 1) → Type}
    (E : ∀ i, Extractor.RoundByRound oSpec (Stmt i.castSucc) (Wit i.castSucc)
      (Wit i.succ) (pSpec i) (WitMid i))
    (K : ∀ i, (V i).KnowledgeStateFunction init impl (rel i.castSucc) (rel i.succ) (E i))
    (ε : ∀ i, (pSpec i).ChallengeIdx → ℝ≥0)
    (h : ∀ i, (V i).rbrKnowledgeSoundnessWith init impl (rel i.castSucc) (rel i.succ)
      (WitMid i) (E i) (K i) (ε i)) :
    (Verifier.seqCompose Stmt V).rbrKnowledgeSoundnessWith init impl (rel 0)
      (rel (Fin.last m)) _ (Extractor.RoundByRound.seqCompose Stmt Wit V G E)
      (KnowledgeStateFunction.seqComposeGuarded Stmt Wit rel V G E K)
      (fun combinedIdx =>
        letI ij := seqComposeChallengeIdxToSigma combinedIdx
        ε ij.1 ij.2)
```

This is the "lemma per argument, then compose" theorem that decision 2 wants for the IOP layer: each argument (gates, permutation, LogUp, trash, quotient, linearisation) is a guarded component with its own rbr knowledge error, and the composed error function is the per-component one.

Context lifting: `A/OracleReduction/LiftContext/` (`Reduction.liftContext`, `OracleReduction.liftContext`, lens-based) with transport of completeness and (rbr) knowledge soundness; used by Plonk and Spartan to run a sub-protocol inside a larger statement.

### 2.7 State-restoration soundness

- **Legacy layer: none.** `L/ArkLib/docs/design/00-current-status.md:471-472`: "The legacy state-restoration definitions (#1409) and the duplex-sponge Fiat–Shamir skeleton (#1368) were removed; state restoration now exists only in the interaction layer." Only the oracle `srChallengeOracle` survives (2.1).
- **Interaction layer**: `A/Interaction/Oracle/Security/StateRestoration*.lean` (seven files, 1,688 lines, sorry-free). Details in 2.14.

### 2.8 The Fiat-Shamir transformation

`A/OracleReduction/FiatShamir/Basic.lean` (166 lines):

```lean
-- :136
def Prover.fiatShamir (P : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    NonInteractiveProver (∀ i, pSpec.Message i) (oSpec + fsChallengeOracle StmtIn pSpec)
      StmtIn WitIn StmtOut WitOut
-- :152
def Verifier.fiatShamir (V : Verifier oSpec StmtIn StmtOut pSpec) :
    NonInteractiveVerifier (∀ i, pSpec.Message i) (oSpec + fsChallengeOracle StmtIn pSpec)
      StmtIn StmtOut where
  verify := fun stmtIn proof => do
    let messages : pSpec.Messages := proof 0
    let transcript ← (messages.deriveTranscriptFS (oSpec := oSpec) stmtIn)
    Option.getM (← (V.verify stmtIn transcript).run)
-- :162
def Reduction.fiatShamir (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) :
    NonInteractiveReduction (∀ i, pSpec.Message i) (oSpec + fsChallengeOracle StmtIn pSpec)
      StmtIn WitIn StmtOut WitOut
```

Theorems, `A/OracleReduction/FiatShamir/Completeness.lean` (749 lines, sorry-free):

```lean
-- :669
theorem fiatShamir_perfectCompleteness
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hR : R.perfectCompleteness init impl relIn relOut)
    (f : QueryImpl (srChallengeOracle StmtIn pSpec) Id) :
    R.fiatShamir.perfectCompleteness (do return (← init, f))
      (impl.addLift fsChallengeQueryImpl') relIn relOut
-- :718
theorem fiatShamir_completeness_randomOracle
    [DecidableEq (srChallengeOracle StmtIn pSpec).Domain]
    (relIn) (relOut) (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec) (ε : ℝ≥0)
    (hR : R.completeness init impl relIn relOut ε) :
    R.fiatShamir.completeness
      (do return (← init, (∅ : (srChallengeOracle StmtIn pSpec).QueryCache)))
      (fsRandomOracleImpl impl) relIn relOut ε
```

with `FiatShamir.fsRandomOracleImpl` (:459) `:= impl.addLift (srChallengeOracle StmtIn pSpec).randomOracle` (the VCVio lazy cached random oracle).

**There is no soundness theorem for Fiat-Shamir.** The file ends (:745) with `-- TODO: state-restoration (knowledge) soundness implies (knowledge) soundness after Fiat-Shamir`. The module docstring of `Basic.lean` (:20-21) says of the duplex-sponge variant "which is not formalized here"; `L/ArkLib/ROADMAP.md:200`: "The duplex-sponge variant of Fiat-Shamir is not yet formalized." `00-current-status.md:435`: "There is no interaction-layer rewinding extractor and no Fiat–Shamir or BCS bridge from state restoration."

### 2.9 Commitment schemes, oracle (functional) commitment schemes

Two unrelated families (`L/ArkLib/docs/wiki/repo-map.md:230-242`).

**Functional commitments** (commit, then prove oracle evaluations), `A/Commitments/Functional/Basic.lean`:

```lean
-- :67
structure Scheme extends
    KeyGen oSpec ComKey VerifKey,                 -- keygen : OracleComp oSpec (ComKey × VerifKey)
    Commit oSpec Data Commitment Decommitment ComKey,
                                    -- commit : ComKey → Data → OracleComp oSpec (Commitment × Decommitment)
    Opening oSpec Data Commitment Decommitment ComKey VerifKey pSpec
      -- opening : (ComKey × VerifKey) →
      --   Proof oSpec (Commitment × (q : O.Query) × O.Response q) (Data × Decommitment) pSpec
```

with `[O : OracleInterface Data]`. Security definitions in the same file:

- `correctness` (:93), `perfectCorrectness` (:112), theorem `perfectCorrectness_of_opening_perfectCompleteness` (:129, proved).
- `BindingAdversary` (:166), `bindingGame` (:182), `bindingExperiment` (:202), `binding` (:219) `: Prop := ∀ AuxState, ∀ adversary, bindingExperiment init impl scheme AuxState adversary ≤ bindingError` (evaluation binding: one commitment, one query, two different accepted responses).
- `StraightlineExtractor` (:226) `:= Commitment → QueryLog oSpec → Data`, `extractabilityGame` (:239), `extractabilityExperiment` (:260), `extractability` (:282). The extractor reads the **query log** of the commit phase; this is the Merkle/ROM style of extraction. It is **not** an algebraic-group-model extractor (it never sees a representation), so it is not the right notion for KZG.
- `FunctionBindingAdversary` (:298), `functionBindingGame` (:319), `functionBindingExperiment` (:346), `functionBinding` (:372): the [CGKY25] notion: the adversary gives one commitment and `L` (query, response) pairs with accepted openings such that no `Data` is consistent with all `L` pairs. Restricted to one-message openings (`hn : n = 1`).
- **Hiding: not defined** in this file. (VCVio's ordinary `CommitmentScheme` has hiding notions; see section 3.8.)

**Ordinary commitments** `A/Commitments/Ordinary/` reuse VCVio's `CommitmentScheme` (commit and reveal): `SimpleRO.lean`, `Ajtai/Simple/`. Not relevant to KZG.

### 2.10 Compiling an oracle reduction with a commitment scheme (BCS / PIOP + PCS)

`A/OracleReduction/BCS/Basic.lean` is 73 lines; its docstring (:14) says "The generalized BCS transformation is not yet formalized." The only declaration is `ProtocolSpec.renameMessage` (:54). **No compiler, no security theorem.** `ROADMAP.md:195-200` lists it under "Directions" with a design document `L/ArkLib/docs/design/04-oracle-elimination-compiler.md` and issue #627.

### 2.11 KZG

`A/Commitments/Functional/KZG/` (4,196 lines, sorry-free).

Setting (`Basic.lean:44-52`): abstract groups `G₁ G₂ Gₜ` with `[Group Gᵢ] [PrimeOrderWith Gᵢ p]`, scalar field **`ZMod p`** with `[Fact (Nat.Prime p)]`, and

```lean
(pairing : (Additive G₁) →ₗ[ZMod p] (Additive G₂) →ₗ[ZMod p] (Additive Gₜ))
```

`PrimeOrderWith` is `A/Data/GroupTheory/PrimeOrder.lean:40` (`hCard : Nat.card G = p`). SRS: `Groups.PowerSrs.tower` (`Algebra.lean:44`) `(g : G) (τ : ZMod p) (n : ℕ) : Vector G (n + 1) := .ofFn (fun i => g ^ (τ.val ^ i.val))`, `Groups.PowerSrs.generate` (:49) `: Vector G₁ (n + 1) × Vector G₂ 2 := (tower g₁ τ n, tower g₂ τ 1)`. Trapdoor sampler `Groups.sampleNonzeroZMod` (`Sampling.lean:38`) uniform on `ZMod p \ {0}`.

Definitions (`Basic.lean`):

```lean
-- :58
def commit (srs : Vector G₁ (n + 1)) (coeffs : Fin (n + 1) → ZMod p) : G₁ :=
  ∏ i : Fin (n + 1), srs[i] ^ (coeffs i).val
-- :63
def generateOpening (srs : Vector G₁ (n + 1)) (coeffs : Fin (n + 1) → ZMod p) (z : ZMod p) : G₁ :=
    letI poly : CPolynomial (ZMod p) := CPolynomial.ofFn coeffs
    letI q : CPolynomial (ZMod p) := divByMonic (poly - C (eval z poly)) (X - C z)
    commit srs (fun i : Fin (n + 1) => q.coeff i)
-- :72
def verifyOpening (verifySrs : Vector G₂ 2) (commitment : G₁) (opening : G₁)
    (z : ZMod p) (v : ZMod p) : Bool :=
  pairing (commitment / g₁ ^ v.val) (verifySrs[0]) =
    pairing opening (verifySrs[1] / g₂ ^ z.val)
-- :244
def kzg : Commitment.Scheme unifSpec (Fin (n + 1) → ZMod p) G₁ Unit
    (Vector G₁ (n + 1) × Vector G₂ 2) (Vector G₁ (n + 1) × Vector G₂ 2) ⟨!v[.P_to_V], !v[G₁]⟩
```

Useful algebra, proved: `commit_eq` (:80) `commit (Groups.PowerSrs.tower g₁ a n) (Polynomial.degreeLTEquiv _ _ poly) = g₁ ^ (poly.1.eval a).val`; `verify_opening_equation` (:174): an accepting opening of `c = g₁ ^ cm.val`, `pf₁ = g₁ ^ prf₁.val` gives `cm - β₁ = prf₁ * (τ - α₁)`.

Theorems:

- **Correctness**: `Correctness.lean:53` `KZG.correctness` (algebraic) and `:163`

```lean
theorem KZG.CommitmentScheme.correctness {g₁ : G₁} {g₂ : G₂} :
    Commitment.perfectCorrectness (pure ∅) (randomOracle)
    (kzg (n := n) (g₁ := g₁) (g₂ := g₂) (pairing := pairing))
```

- **Evaluation binding, as a reduction**: `Binding.lean:756`

```lean
theorem binding_reduces_to_tSdh {g₁ : G₁} {g₂ : G₂}
    (hpair : pairing g₁ g₂ ≠ 0) (AuxState : Type)
    (adversary : KzgBindingAdversary p G₁ G₂ n unifSpec AuxState) :
    Commitment.bindingExperiment (init := pure ∅) (impl := unifFwdImpl unifSpec)
      (kzg (n := n) (g₁ := g₁) (g₂ := g₂) (pairing := pairing)) AuxState adversary
    ≤ Groups.tSdhExperiment (g₁ := g₁) (g₂ := g₂) n
      (bindingReduction (g₁ := g₁) (g₂ := g₂) (pairing := pairing) AuxState adversary)
```

  and the corollary `binding` (:785) under `Groups.tSdhAssumption … n Adv tSdhError` with `hAdv : bindingReduction … adversary ∈ Adv`.
- **Function binding, as a reduction**: `FunctionBinding/Basic.lean:622` `function_binding_reduces_to_arsdh (L : ℕ) (hn : 1 ≤ n) (hp : p ≥ n + 2) (hpair : pairing g₁ g₂ ≠ 0) …` bounding `Commitment.functionBindingExperiment` by `Groups.arsdhExperiment … (reduction … adversary)`; corollary `function_binding` (:650).

Closure: I read both headline proofs; each is a four-step `calc` over lemmas in the same sorry-free files (`binding_game_ext_eq_binding_game`, `binding_cond_le_t_sdh_cond`, `map_binding_instance_drag`, `t_sdh_game_eq`). Confidence: high. `ROADMAP.md:49-50` claims standard axioms only for everything in its "Complete" list, which includes these.

**What KZG in ArkLib does not have**:

- no **extractability** theorem (neither the query-log `Commitment.extractability` nor an AGM one);
- no **batch / multi-point / multi-polynomial opening** (no SHPLONK, no GWC, no linear combination of commitments, no `e(A,[τ]₂)=e(B,[1]₂)` accumulator form); the scheme opens one polynomial at one point with one `G₁` element;
- no **degree bound** statement other than function binding's "no `Data : Fin (n+1) → ZMod p` is consistent";
- no hiding variant;
- the field is `ZMod p`, not an abstract `Field F` (the Reference development is abstract over the algebra, `W/formal/docs/adr/0004`), and the verifier-side SRS is `Vector G₂ 2`;
- the oracle is `unifSpec` (uniform sampling), no hash.

### 2.12 Algebraic group model, hardness assumptions

- AGM: `A/AGM/Basic.lean` is 52 lines. Its whole content:

```lean
structure GroupRepresentation {G : Type*} [Group G] {p : ℕ} [Fact (Nat.Prime p)]
    [PrimeOrderWith G p] {ι : Type*} [Fintype ι] (basis : ι → G) (target : G) where
  exponents : ι → ZMod p
  hEq : (∏ i, basis i ^ (exponents i).val) = target
```

  plus `GroupRepresentation.pow_val_add`. **There is no algebraic adversary type, no AGM game, no AGM extractor, and no theorem that uses `GroupRepresentation`** (grep for `GroupRepresentation` under `A` finds only this file; I checked with `grep -rn GroupRepresentation A` — see section 2.12a below). `ROADMAP.md:190-191` lists "Group models. ArkLib's side of the generic and algebraic group model consolidation in VCVio (#1310)" as in progress.
- Hardness assumptions in ArkLib: `A/Commitments/Functional/KZG/HardnessAssumptions.lean`:

```lean
-- :60
abbrev tSdhAdversary (D : ℕ) :=
  Vector G₁ (D + 1) × Vector G₂ 2 → StateT unifSpec.QueryCache ProbComp (Option (ZMod p × G₁))
-- :65
abbrev tSdhCondition {g₁ : G₁} : (ZMod p × ZMod p × G₁) → Prop :=
  fun (τ, c, h) => τ + c ≠ 0 ∧ h = g₁ ^ (1 / (τ + c)).val
-- :107
def tSdhAssumption {g₁ : G₁} {g₂ : G₂} (D : ℕ)
    (Adv : Set (tSdhAdversary D (G₁ := G₁) (G₂ := G₂) (p := p))) (error : ℝ≥0) : Prop :=
  ∀ adversary ∈ Adv, tSdhExperiment (g₁ := g₁) (g₂ := g₂) D adversary ≤ (error : ℝ≥0∞)
-- :116
lemma not_tSdhAssumption_univ (D : ℕ) (hg₂ : g₂ ≠ 1) (error : ℝ≥0) (herror : error < 1) :
    ¬ tSdhAssumption (p := p) (g₁ := g₁) (g₂ := g₂) D Set.univ error
```

  and the same for ARSDH: `arsdhAdversary` (:141), `arsdhCondition` (:146), `arsdhAssumption` (:176), `not_arsdhAssumption_univ` (:185).

  The two `not_…_univ` lemmas are the single most important modelling fact in the library for this task: **in Lean, "for all adversaries" includes non-computable functions that invert the SRS, so every computational assumption must be parameterised by an adversary class and every computational theorem must either be a reduction inequality or carry a class-membership hypothesis.** A spec that writes `∀ prover, Pr[accept ∧ ¬extract] ≤ ε` for the KZG-compiled verifier states something false, and one that assumes `tSdhAssumption … Set.univ ε` with `ε < 1` assumes `False` (a vacuous theorem).
- **q-DLOG, DLOG in ArkLib: not present.** `grep -rniE 'qdlog|q-dlog|dlog|discreteLog|discrete log' A` — results in section 2.12a. VCVio has DLog/CDH/DDH (section 3.9).

### 2.12a Greps behind 2.12 (run at the pin)

- `grep -rn GroupRepresentation L/ArkLib/ArkLib L/ArkLib/ArkLibTest`: hits only `ArkLib/AGM/Basic.lean` and its test `ArkLibTest/AGM/Basic.lean`. `ArkLib.AGM` is imported only by the umbrella `ArkLib.lean` and that test. **No ArkLib theorem consumes the AGM structure.**
- `grep -rnE 'GroupModel|TSDH\.|ARSDH\.|PairingDLog|IsAlgebraic|Explained' L/ArkLib/ArkLib`: no use of VCVio's group-model library anywhere in ArkLib (three unrelated docstring hits for the word "ARSDH"). ArkLib's KZG does not import `VCVio.CryptoFoundations.GroupModel` or `VCVio.CryptoFoundations.HardnessAssumptions.SDH`; it has its own `Groups.tSdhExperiment` in multiplicative notation.
- `grep -rnilE 'qdlog|q-dlog|dlog|discreteLog|discrete log|qSDH|q-SDH' L/ArkLib/ArkLib`: only `KZG/HardnessAssumptions.lean` (the t-SDH text), one `FunctionBinding` file and an unrelated FFT `Log.lean`. **ArkLib has no DLOG or q-DLOG definition.** They are in VCVio (section 3.9).

### 2.13 Plonk and other constraint systems in ArkLib

Search terms `Plonk`, `R1CS`, `Plonkish`, `permutation`, `lookup`, `LogUp`:

| What | Where | Content |
|---|---|---|
| Plonk relation | `A/ProofSystem/ConstraintSystem/Plonk.lean` (220 lines) | `Plonk.Gate` (:50) = five selectors `qL qR qO qM qC` + three wire indices; `Gate.eval` (:58) `= qL*x a + qR*x b + qO*x c + qM*(x a*x b) + qC`; `ConstraintSystem 𝓡 numWires numGates := Fin numGates → Gate 𝓡 numWires` (:116); `ConstraintSystem.accepts` (:123); `wireAt` (:130), `perm` (:175) `:= Equiv.Perm.fiberCycle cs.wireAt`; `CopyConstraintsSatisfied` (:190); `copyConstraints_iff_invariant` (:195); `Plonk.relation` (:214). |
| R1CS | `A/ProofSystem/ConstraintSystem/R1CS.lean` (175 lines) | standard R1CS relation; used by Spartan. |
| Lookup | `A/ProofSystem/ConstraintSystem/Lookup.lean` (32 lines) | the **whole** content is `def Lookup.relation : Set (Value × Table) := { ⟨values, table⟩ \| ∀ value ∈ values, value ∈ table }` and a comment `-- variants? vector lookups? batched lookups? indexed lookups ...?`. **No lookup argument, no LogUp, no multiplicities, no fractional sums.** `grep -rniE 'logup|log-derivative|logDerivative' L/ArkLib/ArkLib` finds nothing relevant (see 2.13a). |
| Generic CS | `A/ProofSystem/ConstraintSystem/Basic.lean` (220 lines) | `structure ConstraintSystem` (:49: `Index`, `Stmt`, `OStmt`, `toRelation`), `Hom` (:119), `BehavioralContract` (:195). Its docstring mentions "Plonkish" only as a future instance. |
| Memory checking | `A/ProofSystem/ConstraintSystem/MemoryChecking.lean` | relation definitions only. |

**The Plonk in ArkLib is vanilla Plonk [GWC19] as a polynomial oracle reduction: three wire polynomials, five-selector gate, grand-product permutation argument.** It has none of: custom gates of arbitrary degree, multiple advice/fixed/instance columns, rotations other than `ω`, selectors compression, LogUp lookups, the "trash" argument, multi-phase challenges, linearisation, quotient splitting into chunks, blinding rows. So the *statements* are not reusable for a halo2-style system; the *architecture* is.

The architecture, `A/ProofSystem/Plonk/Assembly/Reduction.lean` (323 lines, read in full, sorry-free):

```lean
def rounds : Fin 4 → ℕ := ![1, 2, 1, 2]
def stageSpec : (i : Fin 4) → ProtocolSpec (rounds i)
  | 0 => SendWitness.pSpec F n      -- P sends the three wire polynomials
  | 1 => GrandProduct.pSpec F n     -- V sends (β,γ) : F × F ; P sends Z
  | 2 => Batch.pSpec F              -- V sends α
  | 3 => Quotient.pSpec ω hω hn     -- P sends quotient ; V sends z
def rel : (i : Fin 5) → Set ((Stmt F i × ∀ j, OStmt F n i j) × Wit F n i)
def oracleReduction := OracleReduction.seqCompose (Stmt F) (OStmt F n) (Wit F n)
  (stages ω hω hn cs L pi oSpec)
noncomputable def stageError : (i : Fin 4) → (stageSpec ω hω hn i).ChallengeIdx → ℝ≥0
  | 0 => fun _ => 0
  | 1 => fun _ => ((3 * n - 1 : ℕ) : ℝ≥0) / Fintype.card F
  | 2 => fun _ => 2 / Fintype.card F
  | 3 => fun _ => (GrandProduct.residualDegree n : ℝ≥0) / Fintype.card F

-- :216
theorem oracleVerifier_rbrKnowledgeSoundnessWith :
    (oracleReduction ω hω hn cs L pi oSpec).verifier.toVerifier.rbrKnowledgeSoundnessWith
      init impl (rel ω hω cs pi 0)
        (rel ω hω cs pi 4) _ (rbrExtractor ω hω hn cs L pi oSpec)
        (knowledgeStateFunction ω hω hn cs L pi oSpec init impl) (error ω hω hn)
-- :243
theorem oracleReduction_completeness :
    (oracleReduction ω hω hn cs L pi oSpec).completeness init impl
      (rel ω hω cs pi 0) (rel ω hω cs pi 4)
      (((3 * n : ℕ) : ℝ≥0) / Fintype.card F)
-- :310
theorem oracleVerifier_knowledgeSoundnessWith :
    (oracleReduction ω hω hn cs L pi oSpec).verifier.knowledgeSoundnessWith init impl
      (rel ω hω cs pi 0) (rel ω hω cs pi 4) (transcriptExtractor ω hω hn oSpec)
      (((7 * n - 3 : ℕ) : ℝ≥0) / Fintype.card F)
```

with the named extractor `transcriptExtractor := fun _ _ tr _ _ => pure (tr ⟨0, by decide⟩)` (:298: "read the first message", which is the wire-polynomial table). `A/ProofSystem/Plonk/Assembly/CircuitExtraction.lean:93` restates it against the circuit relation `Plonk.relation cs ℓ hℓ x` with error `(7 * (ℓ + n) - 3) / |F|`.

Proof closure (read): `oracleVerifier_rbrKnowledgeSoundnessWith` is `OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded` applied to four stage lemmas (`SendWitness.…` at `Plonk/SendWitness.lean:129`, `GrandProduct.…` at `Plonk/GrandProduct/Security.lean:69`, `Batch.…` at `Plonk/Batch/Reduction.lean:287`, `Quotient.…` at `Plonk/Quotient/Reduction.lean:182`); `oracleVerifier_knowledgeSoundnessWith` is the guarded bridge of 2.5 plus `sum_error` (:276). All files sorry-free. Confidence: high (source reading; `#print axioms` not run).

Three properties of this development that a halo2 spec must not copy blindly:

1. **The prover's messages are typed as degree-bounded polynomials.** `FiniteDomainQuotient.Poly F d := {p : CPolynomial F // p.toPoly.natDegree ≤ d}` (`A/Data/Polynomial/FiniteDomainQuotient.lean:128`), and the quotient round's message type is `Poly F (d - D.points.card)`. The docstring at `Component/QuotientZeroTest.lean:227` says so: "The message's type enforces the quotient degree even for a dishonest prover." This is the IOP idealisation; the degree bound is exactly what the KZG layer must deliver (SRS length), and it must be a stated obligation there.
2. **Oracles are queried at one point by a guard on the final round**; there is no opening-proof round, no evaluation claims sent by the prover, no shifted-point (`ωx`) bookkeeping as separate oracles, no linearisation. In the real protocol the prover *sends* evaluations and the PCS checks them: the interface between the IOP layer and the PCS layer ("evaluation claims") has to be designed locally.
3. The `oSpec`/`init`/`impl` parameters are fully generic and unused by the Plonk verifier (it is guarded), so the theorem holds "for every ambient oracle"; this is what lets a later layer choose `oSpec` (e.g. a random oracle).

Reusable components (all with `oracleVerifier_rbrKnowledgeSoundnessWith` proved; `A/ProofSystem/Component/`):

| Component | File:line of the rbr theorem | Error | Use for us |
|---|---|---|---|
| `QuotientZeroTest` | `QuotientZeroTest.lean:228` (hyp. `D.points.card ≤ d`) | `d / |F|` | vanishing argument at a random point; domain as `subgroupDomain H` (:47) with nodal `z ^ |H| - 1` |
| `GeneratorBatch` | `GeneratorBatch.lean:225` | parametric `ε` | random linear combination of constraint polynomials by powers of a challenge (halo2's `y`) |
| `RandomQuery` | `RandomQuery.lean:186`, `:257` | from `distanceLE` | equality of two oracles tested at a random point |
| `RandomEvaluation` | `RandomEvaluation.lean:133` | Schwartz-Zippel | multivariate version |
| `SendWitness`, `SendClaim`, `SendChallenge`, `CheckClaim`, `ReduceClaim`, `DoNothing`, `NoInteraction` | same directory | 0 | plumbing |

Counting lemmas the per-argument lemmas will call (all proved):

- `A/Data/Probability/Instances.lean:47` `Probability.prob_polynomial_eval_eq_le {p q : Polynomial R} (hne : p ≠ q) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : Pr{let γ ← $ᵗ R}[p.eval γ = q.eval γ] ≤ (d : ℝ≥0∞) / Fintype.card R`; `:31` `prob_schwartz_zippel_single_variable`; `:67` `prob_degreeLE_eval_eq_le`; `:164` `prob_polynomial_identity_le`; `:246` `prob_uniform_pi_mem_finset_eq`.
- `A/Data/Polynomial/FiniteDomainQuotient.lean:97` `Polynomial.prob_eval_eq_mul_nodal_le (hcard : S.card ≤ d) (hf : ¬ ZeroOn S f) (hfdeg : f.natDegree ≤ d) (hqdeg : q.natDegree ≤ d - S.card) : Pr{let x ← $ᵗ F}[f.eval x = q.eval x * (Lagrange.nodal S id).eval x] ≤ (d : ℝ≥0∞) / Fintype.card F`; `:37` `zeroOn_iff_nodal_dvd`.
- `A/Data/Polynomial/PermutationFingerprint.lean:146` `PermutationFingerprint.prob_fingerprint_eq_zero_le (W : U → F) (ι : U ↪ F) (σ : Equiv.Perm U) (hW : W ∘ σ ≠ W) : Pr{let r ← $ᵗ (F × F)}[fingerprint W ι σ r.1 r.2 = 0] ≤ (((Fintype.card U - 1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0)` — the grand-product soundness fact, with `(β, γ)` sampled **jointly** as one challenge in `F × F` (halo2 squeezes β then γ as two challenges: a different round structure, same counting).
- `A/Data/Polynomial/AffineFactorBadChallenge.lean:65` `prob_badChallenge_le` (denominators vanish with small probability; the analogue is needed for LogUp's `1/(β + t)` terms).
- VCVio `prEvent_eval_eq_zero_univ_le_div` (section 3.5).

There is **no LogUp counting lemma** at the pin (the rational-function identity `∑ 1/(X + aᵢ) = ∑ mⱼ/(X + tⱼ)` implies multiset inclusion when the characteristic is large enough). It must be built locally, or taken from upstream, which merged this algebra core four days after the pin (6.3).

### 2.13a Greps behind 2.13

- `grep -rniE 'logup|log-derivative|logDerivative' L/ArkLib/ArkLib --include='*.lean'`: see section 2.20 (final sweep).
- `grep -rniE 'custom gate|trash|linearis|linearization' L/ArkLib/ArkLib/ProofSystem/Plonk`: see section 2.20.

### 2.14 State-restoration knowledge soundness (interaction layer only)

Files: `A/Interaction/Oracle/Security/StateRestoration*.lean` (seven files, 1,688 lines; no `sorry`), on top of `A/Interaction/Oracle/Security/Knowledge.lean`. This is the **only** state-restoration result in ArkLib at the pin, and it lives in the new interaction layer (PolyFun type trees), not in the legacy `OracleReduction` layer in which Plonk, KZG, Spartan and all components are written. Outside `A/Interaction/`, the only importers of `Interaction.Oracle` are `Relation/Basic.lean`, `ProofSystem/ConstraintSystem/{Basic,Examples}.lean` and `ProofSystem/Sumcheck/{Core,Spec/PolynomialInterface,Interaction}/*`.

**Protocol shape** (`StateRestoration.lean:36`): a list of rounds, each one prover *oracle* message followed by one uniform challenge.

```lean
structure Round where
  Message : Type
  Challenge : Type
  interface : OracleInterface Message
  decEqMessage : DecidableEq Message
  finiteMessage : Finite Message
  finiteChallenge : Finite Challenge
  nonemptyChallenge : Nonempty Challenge
  sampleChallenge : SampleableType Challenge
```

**The restoration oracle** (`:66`, `:228`): keys carry the input and the prefix of prover messages and salts; "Previous verifier challenges are deliberately absent from the key" (module doc).

```lean
@[reducible] def Key (Input Salt : Type) : List Round → Type
  | [] => Empty
  | round :: rounds => (Input × round.Message × Salt) ⊕
      (round.Message × Salt × Key Input Salt rounds)
abbrev oracleSpec (Input Salt : Type) (rounds : List Round) : OracleSpec (Key Input Salt rounds) :=
  OracleSpec.ofFn Key.Challenge
```

So challenge `i` is the random-oracle answer at `(z, m₁, s₁, …, mᵢ, sᵢ)`: this is exactly the "hash the statement and all prover messages so far" Fiat-Shamir oracle (with optional salts), one independent oracle per round. `Input` and `Salt` may be infinite types; messages and challenges must be finite.

**Knowledge certificate** (`Knowledge.lean`): `KnowledgeState` (:37, a witness type with a predicate), `RoundExtractor tree state` (:52, backward witness maps along the tree), `IsProverPreserving` (:202), `BadChallengeOnPath` (:216), `ChallengeSchedule` (:347), `IsLocallyBounded` (:359: at **every** authored prefix, a fresh challenge makes the knowledge state flip from false to true with probability at most the scheduled error).

**Headline theorem** (`StateRestorationGame.lean:102`, copied in full):

```lean
theorem stateRestoration_knowledge_soundness
    [DecidableEq Input] [DecidableEq Salt]
    (state : Input → KnowledgeState.{w})
    (extractor : (z : Input) → RoundExtractor (protocol rounds).tree (state z))
    (Z : Set Input) (error : ENNReal)
    (preserving : ∀ z ∈ Z, (extractor z).IsProverPreserving (protocol rounds).roles)
    (bounded : ∀ z ∈ Z, RoundExtractor.IsLocallyBounded (extractor z) (protocol rounds).roles
      (uniformSchedule error rounds))
    (initial : PFunctor) (impl : Input → QueryImpl (ofPFunctor initial) Id)
    (Out : Input → (protocol rounds).tree.BranchPath → Type)
    (terminal : (z : Input) → (p : (protocol rounds).tree.BranchPath) →
      OracleComp (ofPFunctor (accessAfter (protocol rounds).tree
        (protocol rounds).oracles initial p)) (Out z p))
    (Rin : (z : Input) → (state z).Witness → Prop)
    (Rout : (z : Input) → (p : (protocol rounds).tree.BranchPath) → Out z p → W → Prop)
    (terminalWitness : (z : Input) → (path : (protocol rounds).tree.ExecutionPath) →
      W ≃ ((extractor z).terminalState path).Witness)
    (inputLaw : ∀ z witness, (state z).holds witness ↔ Rin z witness)
    (outputLaw : ∀ z path witness,
      ((extractor z).terminalState path).holds (terminalWitness z path witness) ↔
        Rout z path.toBranchPath (terminalObservation initial impl Out terminal z path) witness)
    (adversary : OracleComp (oracleSpec Input Salt rounds) (Input × Messages Salt rounds × W))
    (Q : ℕ) (queryBound : IsTotalQueryBound adversary Q) :
    Pr{let result ← (simulateQ randomOracle
        (verificationGame initial impl Out terminal adversary)).run' ∅}[
      result.1 ∈ Z ∧ Rout result.1 result.2.1.toBranchPath result.2.2.1 result.2.2.2 ∧
      ¬ Rin result.1 (extractInputWitness state extractor terminalWitness
        result.1 result.2.1 result.2.2.2)] ≤ (Q + rounds.length) * error
```

Reading: an **adaptive** `Q`-query adversary against the lazy random oracle outputs an input `z`, all prover messages with salts, and a terminal witness; the game (`verificationGame` :48) completes the transcript by reading the challenges **from the same oracle** and runs the actual terminal verifier program; the probability that the output relation holds while the *named* backward extractor's input witness is invalid is at most `(Q + k)·error`.

Variants: per-round errors, `stateRestoration_oracle_knowledge_soundness_nonuniform` (`StateRestorationBudget.lean:211`), bound `Q * Finset.univ.sup errors + ∑ j, errors j`; closed oracle outputs with rejection (`StateRestorationOracle.lean:106`); adversary with private coins (`StateRestorationCoins.lean:35`, `:76`); resource-measured extractors (`StateRestorationResources.lean:125`). The probability engine is VCVio's `prEvent_randomOracle_le_of_bad_queries_weighted` (`V/OracleComp/QueryTracking/RandomOracle/FreshQuery.lean:556`, copied in 3.3a).

**Assessment for this project.** This is the right *shape* of theorem for "round-by-round knowledge soundness ⇒ non-interactive knowledge soundness in the ROM" (adaptive statement, query bound, named extractor, `(Q + k)·ε`). It does not apply to `Reference.verify` as is, for five reasons:

1. it is stated for interaction-layer protocols (`List Round` → type tree), while every reusable Plonk-side result is a legacy-layer `rbrKnowledgeSoundnessWith` statement; **no theorem converts a legacy `KnowledgeStateFunction` certificate into an interaction-layer `RoundExtractor` certificate** (`ProofSystem/Sumcheck/Interaction/Legacy.lean` links the two sum-check presentations only);
2. prover messages are **oracle** messages queried through an `OracleInterface` (an IOP); in the compiled protocol the hashed objects are commitments, not polynomials, so the theorem covers the idealised "hash the polynomial" protocol, not the KZG-compiled one;
3. each round has its **own** oracle keyed by the full prefix, whereas the Reference transcript is one hash function applied to a **chain** `state := H(state ‖ absorbed bytes)` (section 5.3); a collision/chain-injectivity argument must be added;
4. messages must be `Finite` (fine: degree-bounded polynomials over a finite field) and challenges uniform over their type (the Reference challenge is `frOfDigest` of a 256-bit digest, not uniform on `Fr`; section 5.3);
5. the adversary only queries the restoration oracle; there is no group/AGM oracle and no SRS.

It can still be used in one of two ways: (a) as a **template to copy** (about 1,700 lines) for a local chained-hash version; or (b) **directly**, by presenting the abstract Plonk IOP as a `List Round` and proving `IsLocallyBounded` for it, then relating the chained hash to the prefix-keyed oracle by a separate hop. Option (b) reuses a proved theorem but requires re-proving the per-round bounds in the interaction layer's vocabulary rather than reusing the legacy components of 2.13.

### 2.15 End-to-end templates: Sum-check and Spartan

- **Sum-check, legacy layer**: `A/ProofSystem/Sumcheck/Spec/General.lean:513` `oracleVerifier_rbrKnowledgeSoundness` (error `deg / |R|` per challenge) and `:528`

```lean
theorem oracleVerifier_knowledgeSoundness [Fintype R] [IsDomain R] :
    (oracleVerifier R deg D n oSpec).knowledgeSoundness init impl
      (relationRound R n deg D 0) (relationRound R n deg D (.last n))
      (∑ _ : (pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R)
```

  proved by `OracleVerifier.seqCompose_rbrKnowledgeSoundness_of_guarded` + `knowledgeSoundness_of_rbrKnowledgeSoundness_of_guarded`: the two-step pattern (per-round certificate, guarded composition, guarded bridge).
- **Sum-check, interaction layer**: `A/ProofSystem/Sumcheck/Interaction/` (19 files): `roundByRound_soundness` (`RoundByRound.lean:659`), `execute_soundness` (`ProtocolSoundness.lean:182`). Soundness only (no knowledge variant found by grep).
- **Spartan** (`A/ProofSystem/Spartan/`, 3,418 lines, no `sorry`): the most complete end-to-end example in the legacy layer, and **the best template for the IT layer of this project**. `Security.lean:179` `rbrKnowledgeSoundnessWith` (seven stages composed with `seqCompose_rbrKnowledgeSoundnessWith_of_guarded`, each challenge "charged exactly its component error"), `:198` `sum_challengeError` (the error ledger), `:230`

```lean
theorem knowledgeSoundnessWith :
    (oracleReduction (R := R) sz oSpec).verifier.knowledgeSoundnessWith init impl
      (WitnessAttachment.relIn sz) (Terminal.relOut params)
      (rbrExtractor (R := R) sz oSpec init impl).foldExtractor
      (totalError (params).ℓ_m (params).ℓ_n (Fintype.card R))
```

  and `:242` the same for an executable `straightlineExtractor`. Like Plonk it is an **oracle reduction** (the witness is an oracle message; no commitment, no Fiat-Shamir).

### 2.16 `OracleInterface` and `LiftContext`

- `A/OracleReduction/OracleInterface.lean:55`: `class OracleInterface (Message : Type u) where Query : Type v; toOC : OracleContext Query (ReaderM Message)`. An oracle message type declares which queries a verifier may make of it. For polynomials the instance used throughout is "evaluate at a point" (e.g. the local instance for `Fin (n+1) → ZMod p` in `Commitments/Functional/KZG/Correctness.lean`, `Query := ZMod p`).
- `A/OracleReduction/LiftContext/{Reduction,OracleReduction}.lean`: a reduction proved on a small "inner" context can be used inside a larger statement/witness through lenses, and every notion transports: `liftContext_completeness` (`OracleReduction.lean:250`), `liftContext_soundness` (:275), `liftContext_knowledgeSoundness` (:290), `liftContext_rbrSoundness` (:312), `liftContext_rbrKnowledgeSoundnessWith` (:360), `liftContext_rbrKnowledgeSoundness` (:390) (and the non-oracle versions at `Reduction.lean:612-824`). This is how a per-argument lemma (permutation, lookup, …) proved on its own columns would be placed inside the full halo2 statement.

### 2.20 What is absent, and the greps behind it

Absent at the pin (each confirmed by reading the directory and by grep):

1. **Any soundness theorem for Fiat-Shamir in the legacy layer** (2.8): only the transform and its completeness.
2. **Duplex-sponge or chained-hash Fiat-Shamir** (2.8): not formalized.
3. **A compiler "oracle reduction + polynomial commitment ⇒ plain reduction/argument"** and any security theorem for it (2.10): `OracleReduction/BCS/` is a 73-line placeholder.
4. **KZG extractability / knowledge soundness in the AGM** (2.11): the *definition* `Commitment.extractability` exists; no theorem instantiates it for KZG. Also absent: batched or multi-point opening (GWC/SHPLONK/halo2 multi-open), hiding, degree checks, commitments to several polynomials.
5. **An algebraic group model in ArkLib** (2.12); the usable one is in VCVio (3.9) and ArkLib does not import it.
6. **q-DLOG as an ArkLib definition** (2.12); VCVio has it (`PairingDLog`).
7. **LogUp / log-derivative lookups; any lookup *argument*** (2.13): `ConstraintSystem/Lookup.lean` is a 32-line relation, with no protocol.
8. **Custom gates of arbitrary degree, the trash argument, multi-phase challenges, halo2's linearisation and multi-open** (2.13).
9. **State-restoration soundness in the legacy layer** (2.7); present only in the interaction layer (2.14), for oracle protocols with per-round prefix-keyed oracles.
10. **A bridge between the two layers** for knowledge certificates (2.14).

Greps (results)

Run over `L/ArkLib/ArkLib`, `L/VCVio/VCVio`, `L/CompPoly/CompPoly`, `--include='*.lean'`:

| Pattern | Result |
|---|---|
| `logup\|log-derivative\|logDerivative\|log derivative` (case-insensitive) | **no hit in any of the three libraries** |
| `custom gate\|trash\|halo2` in ArkLib | no hit (`Plonkish` appears only in docstrings of `ConstraintSystem/Basic.lean` and `Examples.lean`; `linearization` only in unrelated coding-theory files) |
| `duplex\|sponge` | ArkLib: `Data/Classes/Initialize.lean` and the docstring of `FiatShamir/Basic.lean` (which says it is not formalized); VCVio: `Algorithms/Keccak.lean` (the Keccak permutation/sponge as an algorithm, no security model) and `Constructions/UniformPreimage.lean` |
| `shplonk\|gwc\|batch(ed)? open\|multi-?open` | no KZG hit; only Merkle-tree batch openings in VCVio |
| definitions named `…[hH]iding…` | ArkLib: none. VCVio: `CryptoFoundations/CommitmentScheme.lean` (`PerfectlyHiding` :68, `hidingGame` :88) and `VectorCommitment/Hiding.lean` |

---

## 3. VCVio at the pin

`V = L/VCVio/VCVio` (694 files, 208,374 lines); the checkout also holds `ToMathlib/` (74 files), `Examples/` (100), `HashSig/` (364), `LatticeCrypto/` (61), `Interop/`, `Extern/`. Lean `v4.36.0`. VCVio depends on **PolyFun** (`L/PolyFun`, rev `528b3b1f…`, Lean v4.36.0), where the free monad, `prEvent`, `prFail` and `evalDist` now live. Sorry status: zero real `sorry` in VCVio (section 0) and none in `L/PolyFun/PolyFun` (one hit is a comment at `IPFunctor/Notation.lean:181`). VCVio's own `CLAUDE.md` states the CI gate: `lake exe axiomsweep --check` holds `scripts/axiom_baseline.json` at `{"sorry": [], "nonstandard": []}`.

### 3.1 `OracleSpec`, `OracleComp`, `ProbComp`

```lean
-- V/OracleComp/OracleSpec.lean:~27
def OracleSpec (ι : Type u) : Type (max u (v + 1)) := ι → Type v
abbrev Domain (_spec : OracleSpec ι) : Type _ := ι
abbrev Range (spec : OracleSpec ι) (t : ι) : Type _ := spec t
notation A " →ₒ " B => OracleSpec.ofFn (ι := A) (fun _ => B)     -- one oracle A → B
instance : HAdd (OracleSpec ι) (OracleSpec ι') (OracleSpec (ι ⊕ ι'))  -- `+` (the old `++ₒ` is gone)
@[reducible] def coinSpec : OracleSpec.{0, 0} Unit := Unit →ₒ Bool   -- :231
@[inline, reducible] def unifSpec : OracleSpec ℕ                     -- :237, query n : Fin (n+1)

-- V/OracleComp/OracleComp.lean:27
@[reducible] def OracleComp {ι : Type u} (spec : OracleSpec.{u, v} ι) : Type w → Type (max u v w) :=
  PFunctor.FreeM spec.toPFunctor
```

`ProbComp α := OracleComp unifSpec α`. An `OracleComp` is a finite tree; it cannot fail (failure is added by `OptionT`). Since the spec is only "index ↦ answer type", an oracle with domain `Bytes` and range `H256` is `Bytes →ₒ H256`.

### 3.2 Query implementations and simulation

```lean
-- V/OracleComp/SimSemantics/QueryImpl/Basic.lean:36
@[reducible] def QueryImpl {ι} (spec : OracleSpec ι) (m : Type u → Type v) :=
  (x : spec.Domain) → m (spec.Range x)
-- V/OracleComp/SimSemantics/SimulateQ.lean:43
def simulateQ {ι} {spec : OracleSpec ι} {r : Type u → Type _} [Monad r]
    (impl : QueryImpl spec r) {α : Type u} (mx : OracleComp spec α) : r α :=
  PFunctor.FreeM.liftM impl mx
-- :140
def evalWithAnswerFn {ι} {spec : OracleSpec ι} (f : QueryImpl spec Id)
    {α : Type u} (mx : OracleComp spec α) : α := simulateQ f mx
-- V/OracleComp/SimSemantics/Append/Core.lean:28, :52
protected def QueryImpl.add (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ m) :
    QueryImpl (spec₁ + spec₂) m | .inl t => impl₁ t | .inr t => impl₂ t
def QueryImpl.addLift … (impl₁ : QueryImpl spec₁ m) (impl₂ : QueryImpl spec₂ n) :
    QueryImpl (spec₁ + spec₂) r := (impl₁.liftTarget r) + (impl₂.liftTarget r)
```

- **`SimOracle` no longer exists** (`grep -rn SimOracle L/VCVio/VCVio` is empty). `QueryImpl` + `simulateQ` replace it. Laws: `simulateQ_pure`, `simulateQ_bind` (`SimulateQ.lean:51`, `:55`).
- A pure function `f : D → R` is a `QueryImpl (D →ₒ R) Id` (`QueryImpl.ofFn f`), and `evalWithAnswerFn (QueryImpl.ofFn f) oa` runs an oracle computation against it. **This is the VCVio object that corresponds to "a verifier that takes the hash as a function parameter"** (section 5.4).
- Instrumentation: `QueryImpl.withLogging` (`QueryTracking/LoggingOracle/Core.lean:93`, `WriterT (QueryLog spec)`), `withCaching` (`QueryTracking/CachingOracle.lean:39`, `StateT spec.QueryCache`), `withCost` (`CountingOracle/Core.lean:63`), state-projection lemmas (`SimSemantics/StateT/StateProjection.lean`), identical-until-bad (`SimSemantics/StateT/UntilBad.lean`), invariants (`StateT/PreservesInv.lean`).

### 3.3 Random oracle

```lean
-- V/OracleComp/QueryTracking/RandomOracle/Basic.lean:33
@[inline, reducible] def OracleSpec.randomOracle {ι} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] :
    QueryImpl spec (StateT spec.QueryCache ProbComp) :=
  uniformSampleImpl.withCaching
-- V/OracleComp/QueryTracking/RandomOracle/Simulation.lean:226
abbrev romImpl : QueryImpl (unifSpec + hashSpec) (StateT hashSpec.QueryCache ProbComp) :=
  unifFwdImpl hashSpec + hashSpec.randomOracle
```

`randomOracle.run_eq` (:49): on a cached point return it, else sample `$ᵗ` and cache. `unifFwdImpl` (`Simulation.lean:59`) forwards the adversary's own coins; `unifFwdAnswerImpl f` (:285) is the fixed-table counterpart.

**Lazy = eager, finite domain only.** `V/OracleComp/QueryTracking/RandomOracle/EagerTable.lean:148`:

```lean
theorem evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable
    {α : Type} [MeasurableSpace α] (oa : OracleComp (D →ₒ R) α) :
    𝒟[(simulateQ randomOracle oa).run' ∅] =
      𝒟[do let g ← $ᵗ (D → R); pure (evalWithAnswerFn (QueryImpl.ofFn g) oa)]
```

and the dependent-range and ROM-with-coins forms `evalDist_simulateQ_randomOracle_run'_eq_completeTable` (`RandomOracle/DependentTable.lean:171`), `evalDist_simulateQ_romImpl_run'_eq_completeTable` (:198). All are under `variable [DecidableEq D] [Finite D]` (`DependentTable.lean:97`, `:192`): a uniform function exists only on a **finite** domain. `Reference`'s `Hash := Bytes → H256` (`W/formal/Midfall/Reference/Exec/Native.lean:110`, `Bytes := ByteArray`) has an infinite domain, so "sample `H` uniformly, then run `Reference.verify … H …`" is **not expressible** directly; see 5.4 for the two ways round.

**3.3a The infinite-domain tool (decisive for `Bytes → H256`).** `V/OracleComp/QueryTracking/RandomOracle/FreshQuery.lean` works with a lazy oracle on a possibly **infinite** key domain, by restricting a fixed computation to its finitely many reachable keys (`possibleQueryKeys` :330, `restrictQueries` :364, `randomOracle_restrictQueries` :463, `evalWithAnswerFn_restrictQueries` :414, `extendTable` :487). The headline (:515), copied:

```lean
theorem prEvent_randomOracle_le_of_bad_queries [DecidableEq D]
    [∀ d, SampleableType (R d)]
    (oa : OracleComp (ofFn R) α) (n : ℕ) (hbound : IsTotalQueryBound oa n)
    (event : α → Prop) (bad : D → (∀ d, R d) → Prop) (error : ENNReal)
    (hbad : ∀ t g, Pr{let u ← $ᵗ (R t)}[bad t (Function.update g t u)] ≤ error)
    (htrace : ∀ g, event (evalWithAnswerFn (QueryImpl.ofFn g) oa) →
      ∃ q ∈ tableQueryLog oa g, bad q.1 g) :
    Pr{let result ← (simulateQ randomOracle oa).run' ∅}[event result] ≤ n * error
```

and the weighted form `prEvent_randomOracle_le_of_bad_queries_weighted` (:556; per-key `error : D → ENNReal`, budget `WorstCaseCostBound oa ⟨error⟩ B`, conclusion `≤ B`). Reading: if (i) for **every pure table** `g`, the event on the deterministic run `evalWithAnswerFn (QueryImpl.ofFn g) oa` implies that some query made in that run is "bad" for `g`, and (ii) resampling the answer at any one key makes that key bad with probability at most `error`, then the lazy-random-oracle probability of the event is at most `n·error`. Hypothesis (i) is a statement about a **pure function `g : D → R` passed to a deterministic run**, which is exactly the form in which `Reference.verify … H …` consumes its hash. This is the engine behind ArkLib's state-restoration theorem (2.14) and the natural engine for a local chained-hash Fiat-Shamir theorem. Its limit: `bad` may depend on the key and the whole table but not on the query history, so collision-type events (a fresh digest equal to an earlier one) are handled by the separate collision lemmas (`QueryTracking/Collision.lean`, `Birthday.lean`), not by this one.

Other ROM tools present and proved: programming (`RandomOracle/Programming.lean`, `QueryTracking/ProgrammingOracle.lean`), fresh-query/unpredictability bounds (`RandomOracle/FreshQuery.lean`, `FreshAnswer.lean`, `QueryTracking/Unpredictability.lean`), collision and birthday bounds (`QueryTracking/Collision.lean`, `Birthday.lean`), deferred sampling (`RandomOracle/DeferredSampling.lean`, `Defer.lean`), relabelling (`Relabel.lean`), seeded oracle (`QueryTracking/SeededOracle.lean`, `RandomOracle/Eager.lean:138` `eagerRandomOracle_evalDist_generateSeed_bind`).

### 3.4 `evalDist`, `prEvent`, notation

- Semantics: `𝒟[oa]` (`evalDist`) is a Mathlib `Measure` (successful-output sub-probability measure); VCVio's `CLAUDE.md` gotcha 10: "Probability is `Measure`/`Kernel`, never `PMF`." The former discrete API (`SPMF`, `probOutput`, `probEvent`, `Pr[= x | mx]`, `Pr[p | mx]`, `IsUniformSpec`) **was removed**; `L/VCVio/docs/agents/probability-migration.md` is the conversion guide. So the names `probOutput` / `probEvent` in the task brief do not exist at the pin; their replacements are below.
- `prEvent` (`L/PolyFun/PolyFun/Control/Monad/Measure/Event.lean:44`): `noncomputable def prEvent {m : Type → Type v} [EvalDistSemantics m] (mx : m Prop) : ℝ≥0∞ := evalDist mx {True}`; `prFail` (:61).
- Notation (`V/EvalDist/ProbabilityNotation.lean:38`): `syntax "Pr{" doSeq "}[" term "]" : term`. `Pr{let x ← mx}[p x] = prEvent (p <$> mx)`; "probability of output `a`" is `Pr{let x ← mx}[x = a]`. Distributional equality `mx =ᵈ my` (`EvalDist/EvalDistEq.lean`). `$ᵗ T` uniform over a type, `$ xs` over a collection.
- For arbitrary specs, `𝒟[…]`/`Pr{…}` need `[OracleSpec.AnswerMeasure spec]`; global instances exist for `unifSpec` and `coinSpec` only (VCVio `CLAUDE.md` gotcha 1). In ArkLib-style statements everything is first `simulateQ`-ed into `StateT σ ProbComp`/`OptionT ProbComp`, so only `ProbComp` is measured.

### 3.5 Uniform sampling and "card / card"

```lean
-- V/OracleComp/Constructions/SampleableType/Basic.lean:51
class SampleableType (β : Type) where
  selectElem : ProbComp β
  evalDist_selectElem_eq_uniform :
    ∀ [MeasurableSpace β] [MeasurableSingletonClass β], 𝒟[selectElem] = uniformOn Set.univ
def uniformSample (β : Type) [h : SampleableType β] : ProbComp β := h.selectElem
notation:90 "$ᵗ " α:91 => uniformSample α
```

**The requested lemma exists**, `V/OracleComp/Constructions/SampleableType/Measure.lean:89`:

```lean
theorem SampleableType.prEvent_uniformSample {α : Type} [SampleableType α] [_root_.Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Pr{let x ← $ᵗ α}[p x] = (Finset.univ.filter p).card / (Fintype.card α : ENNReal)
```

Companions in the same file: `evalDist_uniformSample_singleton` (:52), `evalDist_uniformSample_le_of_encard_le` (:59), `evalDist_uniformSample_eq_encard_div` (:69), `prEvent_uniformSample_eq_singleton` (:156), `prEvent_uniformSample_equiv` (:320, change of variable along a bijection), `prEvent_uniformSample_prod` (:352), `prEvent_uniformSample_prod_le_of_forall_fst/snd` (:357, :367; "for every fixed β, a uniform γ is bad w.p. ≤ ε" for a joint draw), `prEvent_uniformSample_finSnoc_le_add` (:433), `evalDist_bitVec` (:130).

Instances (`Basic.lean`): `Fin n` (:119), `Unique` (:123), products (:140), `ofEquiv` (:166), `FinEnum` (:179), `ZMod n` is `FinEnum` (:214), `Vector α n` (:273), `Fin n → α` (:279), `β → α` for `FinEnum β` (:285), noncomputable `ofFintype` (:187), `piOfFintype` (:196), `subtype` (:204). `BitVec n` gets its instance from Mathlib's `FinEnum (BitVec n)` (`L/mathlib/Mathlib/Data/FinEnum.lean:302`) through the `FinEnum` instance at :179, so `$ᵗ H256` typechecks for `H256 := BitVec 256` (`SampleableType.evalDist_bitVec`, `Measure.lean:130`).

Schwartz–Zippel, `V/OracleComp/Constructions/SampleableType/SchwartzZippel.lean:62`:

```lean
lemma prEvent_eval_eq_zero_univ_le_div
    {F : Type} [CommRing F] [IsDomain F] [Fintype F]
    {ι : Type} [Finite ι] [SampleableType (ι → F)] {d : ℕ}
    (f : MvPolynomial ι F) (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :
    Pr{let x ← $ᵗ (ι → F)}[MvPolynomial.eval x f = 0] ≤ (d : ℝ≥0∞) / Fintype.card F
```

and the product-of-subsets form `prEvent_eval_eq_zero_le_div` (:25).

### 3.6 Union bounds and bind

`V/EvalDist/ProbabilityBounds.lean` (507 lines; variables `[Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]`):

| Lemma | Line | Statement |
|---|---|---|
| `prEvent_or_le` | 68 | `Pr{let x ← mx}[p x ∨ q x] ≤ Pr{let x ← mx}[p x] + Pr{let x ← mx}[q x]` |
| `prEvent_exists_finset_le` | 75 | `Pr{let x ← mx}[∃ i ∈ s, p i x] ≤ ∑ i ∈ s, Pr{let x ← mx}[p i x]` |
| `prEvent_exists_le` | 104 | the `Fintype` form |
| `prEvent_exists_le_card_mul` | 109 | `… ≤ Fintype.card ι * ε` from a uniform bound |
| `prEvent_bind_le_of_forall_le` | 209 | `(∀ a, Pr{let y ← f a}[q y] ≤ ε) → Pr{let y ← mx >>= f}[q y] ≤ ε` (no losslessness needed) |
| `prEvent_bind_mono_of_forall_le` | 220 | pointwise comparison survives a common prefix |
| `prEvent_bind_le_prEvent_add` | 342 | `(∀ a, ¬ p a → Pr{…f a}[q] ≤ ε) → Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[p a] + ε` (the "bad event + ε" hop) |
| `prEvent_bind_le_prEvent_add_mul_prEvent_not` | 303 | conditioning form |
| `prEvent_le_prEvent_add_prEvent_and_not` | 151 | `Pr[p] ≤ Pr[q] + Pr[p ∧ ¬q]` |
| `…_of_support` variants | 400-500 | the same with hypotheses only on the support |

Core laws in PolyFun `Event.lean`: `prEvent_mono` (:193), `prEvent_bind_eq_lintegral` (:207), `prEvent_map` (:286), `prEvent_pure` (:332), `prEvent_bind_eq_sum_fintype` (:341), `prEvent_le_one` (:411), `prEvent_congr` (:135).

### 3.7 Query bounds

`V/OracleComp/QueryTracking/QueryBound/Basic.lean`:

```lean
def IsQueryBound (oa : OracleComp spec α) (budget : B)
    (canQuery : ι → B → Prop) (cost : ι → B → B) : Prop :=               -- :54
  PFunctor.FreeM.IsRollBound (P := spec.toPFunctor) oa budget canQuery cost
def IsQueryBoundP (oa : OracleComp spec α) (p : ι → Prop) [DecidablePred p] (n : ℕ) : Prop :=  -- :230
  IsQueryBound oa n (fun t qb => ¬ p t ∨ 0 < qb) (fun t qb => if p t then qb - 1 else qb)
abbrev IsPerIndexQueryBound (oa : OracleComp spec α) (qb : ι → ℕ) : Prop                      -- :574
def IsTotalQueryBound (oa : OracleComp spec α) (n : ℕ) : Prop :=                               -- :720
  IsQueryBound oa n (fun _ b => 0 < b) (fun _ b => b - 1)
```

These are **structural (worst-case over all answer paths)** bounds on the syntax tree of the computation, so they are checkable properties of an adversary given as an `OracleComp`; this is how a `Q`-query ROM adversary class is stated (`IsQueryBoundP A (fun i => i.isRight) Q` on `unifSpec + hashSpec`: coins free, hash queries counted). Closure lemmas: `isQueryBoundP_bind` (:320), `IsQueryBoundP.mono` (:313), `isTotalQueryBound_bind` (:761), `QueryBound/Simulation.lean` (1,248 lines: bounds through `simulateQ`).

### 3.8 Forking lemma, rewinding, Fiat-Shamir for Σ-protocols, commitments

- `V/CryptoFoundations/SeededFork.lean` (524 lines): Bellare–Neven; `le_prEvent_isSome_seededFork` (:480), `le_prEvent_isSome_seededFork_sq` (:507, the `acc²/q − acc/h` form).
- `V/CryptoFoundations/ReplayFork.lean` (852 lines): replay forking, `le_prEvent_isSome_contextFork`.
- `V/CryptoFoundations/Rewinding/` (18 files, 4,052 lines; VCVio HEAD commit is "feat(Rewinding): charge reruns by their query cost (#1166)").
- `V/CryptoFoundations/FiatShamir/` (39 files, 17,005 lines): Fiat-Shamir **for Σ-protocols and signatures** (EUF-CMA via forking), plus `Fischlin/` (straight-line extraction transform). Not a multi-round FS compiler for IOPs; see 3.10.
- `V/CryptoFoundations/SigmaProtocol.lean`: `ChallengeVerifyProtocol` (:70), `SigmaProtocol` (:86), `SpeciallySound` (:131), `HVZK` (:177).
- `V/CryptoFoundations/RoundByRound.lean` (423 lines): an extensional round-indexed game family (`GameFamily` :63, `KnowledgeTransitionFamily` :115, `KnowledgeExtractionFamily` :193 after [BGTZ23] Def. 3.12). Not connected to ArkLib's `rbrKnowledgeSoundness` by any theorem I found.
- `V/CryptoFoundations/CommitmentScheme.lean`: ordinary commit/reveal schemes: `CommitmentScheme PP M C D` (:46), `PerfectlyCorrect` (:60), `PerfectlyHiding` (:68), `hidingGame` (:88), `bindingExperiment` (:110), `TrapdoorExtractor` (:131). `V/Schemes/Pedersen/` and `VectorPedersen.lean` instantiate it (and use the group model).
- `V/CryptoFoundations/MerkleTree/` (74 files) and `VectorCommitment/` (6 files): ROM vector commitments with extraction and hiding. Irrelevant to KZG.

### 3.9 Hardness assumptions and the group models (important)

`V/CryptoFoundations/HardnessAssumptions/`:

- `DiffieHellman.lean`: additive notation, `[Module F G]`. `DLogAdversary F G := G → G → ProbComp F` (:58), `dlogExperiment` (:66), `cdhExperiment` (:86), `ddhGame` (:112), `ddhAdvantage` (:134), reductions with **named** reduction adversaries (`dlogSuccess_sq_le_cdhSuccess_dlogToCDHReduction` :244, …).
- `PairingDLog.lean` (45 lines): the two-source **(q₁, q₂)-DLOG** of Bauer–Fuchsbauer–Loss:

```lean
def PairingDLog.Adversary (F G₁ G₂ : Type) (q₁ q₂ : ℕ) :=
  (Fin (q₁ + 1) → G₁) → (Fin (q₂ + 1) → G₂) → ProbComp F
def PairingDLog.experiment … (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂ q₁ q₂) : ProbComp Bool := do
  let x ← $ᵗ F
  let c ← A (fun i => x ^ (i : ℕ) • g₁) (fun j => x ^ (j : ℕ) • g₂)
  return decide (c = x)
```

- `SDH.lean` (75 lines): `SDH.sampleTrapdoor` (uniform nonzero), `TSDH.Adversary F G₁ G₂ D := (Fin (D + 1) → G₁) → (Fin 2 → G₂) → ProbComp (F × G₁)`, `TSDH.experiment` (returns `decide (τ + c ≠ 0 ∧ h = (τ + c)⁻¹ • g₁)`), `ARSDH.Adversary`, `ARSDH.experiment`.
- also `CoCDH.lean`, `XDH.lean`, `SXDH.lean`, `DiscreteLogRelation.lean`, `CollisionResistance.lean`, `OneWay.lean`.

`V/CryptoFoundations/GroupModel/` (30 files, 7,692 lines, sorry-free): **a generic group model and an algebraic group model, with pairings.**

- `Signature.lean`: `Handle := ℕ` (:30), `Sig S` (:34, sorts with linear and bilinear structure maps), `Model F σ V` (:67), `pairingSig : Sig PSort` (:199, Type-3 pairing), `symmPairingSig` (:209).
- `Oracle.lean`: table semantics; `genSpec F σ := spec F σ + unifSpec` (:140), `runGen` (:143). A *generic adversary* is `OracleComp (genSpec F pairingSig) α`: it only holds handles and asks `add`/`smul`/pairing/equality queries.
- `MasterBound.lean`: Shoup's argument, `measureETVDist_runGen_symbolic_le` and the computational master theorem `prEvent_runGen_symbolic_le_add_of_polynomial` (:646).
- **Proved unconditional hardness for generic adversaries in a Type-3 pairing group** (`e g₁ g₂ ≠ 0`):

```lean
-- GroupModel/GenericPairing.lean:202
theorem PairingDLog.experiment_ofGeneric_le_of_total …
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (he : e g₁ g₂ ≠ 0)
    (q₁ q₂ : ℕ) (A : OracleComp (genSpec F pairingSig) F) (q : ℕ)
    (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← experiment g₁ g₂ (Adversary.ofGeneric (q₁ := q₁) (q₂ := q₂) e A)}[b = true] ≤
      (((q₁ + q + 2).choose 2 * q₁ + (q₂ + q + 2).choose 2 * q₂ +
        (q + 1).choose 2 * (q₁ + q₂) + 1 : ℕ) : ℝ≥0∞) / Fintype.card F
-- GroupModel/GenericSDH.lean:253
theorem TSDH.experiment_ofGeneric_le_of_total … (D : ℕ)
    (A : OracleComp (genSpec F pairingSig) (F × Handle)) (q : ℕ)
    (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← experiment g₁ g₂ (Adversary.ofGeneric (D := D) e A)}[b = true] ≤
      (((D + q + 2).choose 2 * D + (q + 3).choose 2 +
        (q + 1).choose 2 * (D + 1) + (D + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F - 1 : ℕ)
-- GroupModel/GenericSDH.lean:384   ARSDH.experiment_ofGeneric_le_of_total, last term (2 * D + 1)
```

  also `dlogExperiment_ofGeneric_le`, `cdhExperiment_ofGeneric_le` (`GenericHardness.lean:91`, `:156`), DDH/XDH/SXDH/co-CDH files.
- **Algebraic adversaries (Fuchsbauer–Kiltz–Loss)**, `GroupModel/Interaction.lean`:

```lean
structure Explained (F Data : Type) (G : Tag → Type) where        -- :60
  value : Message Data G
  coefficients : Tag → List (List F)
def Explained.Valid … (inputs : Groups G) (out : Explained F Data G) : Prop :=   -- :72
  ∀ s, List.Forall₂
    (fun g coeff => coeff.length = (inputs s).length ∧ evaluate coeff (inputs s) = g)
    (out.value.groups s) (out.coefficients s)
def IsAlgebraic (inputs : Groups G)                                 -- :114
    (program : OracleComp (explainedSpec F G Query Reply) (Explained F Result G)) : Prop
structure Adversary (F : Type) (G : Tag → Type) (Input Query : Type) (Reply : Query → Type)
    (Result : Type) … where                                         -- :133
  main : Message Input G → OracleComp (explainedSpec F G Query Reply) (Explained F Result G)
  algebraic : ∀ input, IsAlgebraic input.groups (main input)
theorem Adversary.run_valid …                                       -- :151
```

  i.e. an interactive adversary every one of whose outgoing group elements (final output **and** every oracle query, e.g. a random-oracle query containing group elements) carries coefficients over the group elements it has received so far, per sort. Translations: `toExplained` / `toExplained_run` (`ToExplained.lean:307`, `:484`: every handle (generic) adversary is algebraic), `ofExplained` (`OfExplained.lean:227`), typed outputs (`Typed.lean`). The module docstring notes its limit: "This does not supply pairing-product representations in a target group" (not needed: Plonk/KZG provers output only `G₁` elements).
- Consumers at the pin: only `V/Schemes/Pedersen/Generic.lean`, `V/Schemes/VectorPedersen.lean`, `Examples/ElGamal/Generic*.lean`. **No KZG, no SNARK.** The design note `L/VCVio/docs/design/group-models.md` (1,447 lines) lists "KZG extraction: a named straight-line extractor; `Pr[accept ∧ p(z) ≠ v] ≤` the t-SDH advantage of a named reduction" as a *target* (§8.3, "milestone 6"), not as done.

Two mismatches to budget for:

1. **Notation/structure mismatch with ArkLib's KZG and with `Reference`.** VCVio's games are additive (`[AddCommGroup G] [Module F G]`, abstract `Field F`); ArkLib's KZG and the Reference verifier (`W/formal/Midfall/Reference/Exec/Native.lean:68-73`) are multiplicative (`[Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]`, pairing on `Additive`). The bridge is instantiation at `G := Additive G₁`, `F := ZMod p`; ArkLib's `Groups.tSdhExperiment` and VCVio's `TSDH.experiment` are **different definitions with no equivalence theorem at the pin** (ArkLib's adversary also threads a `unifSpec.QueryCache` state). If the spec states its assumption with VCVio's `PairingDLog.experiment`/`TSDH.experiment` at `Additive G₁` it can use the generic bounds directly and never touches ArkLib's `Groups.*`.
2. The design note (written against an older ArkLib) says `Commitment.extractability` has body `False`; at the pin it is a real game (2.9). The note's other criticism still applies: the extractor type `Commitment → QueryLog oSpec → Data` is not what an AGM extractor needs (it needs the representation).

### 3.10 What VCVio does not have (for this task)

- No multi-round Fiat-Shamir compiler for interactive (oracle) proofs and no "state-restoration ⇒ NI soundness" theorem. The `FiatShamir/` directory is about Σ-protocols/signatures.
- No KZG, no polynomial commitment, no SNARK knowledge-soundness game.
- No uniform function on an infinite domain (3.3).
- No sponge/duplex model.

---

## 4. CompPoly at the pin

`C = L/CompPoly/CompPoly`, rev `afb9b136…`, Lean v4.36.0, 401 files / 124,523 lines, zero real `sorry` (section 0). Directory map in 1.3.

### 4.1 Representations and their equivalences with Mathlib

| Type | File:line | What it is | Bridge to Mathlib |
|---|---|---|---|
| `CPolynomial.Raw R` | `C/Univariate/Raw/Core.lean` | coefficient `Array R`, non-canonical (trailing zeros allowed) | `Raw.toPoly`, `Raw.eval_toPoly_eq_eval` (`ToPoly/Core.lean:78`) |
| `CPolynomial R` | `C/Univariate/Basic.lean:59`: `def CPolynomial (R : Type*) [Zero R] := { p : CPolynomial.Raw R // IsCanonical p }` | canonical (trimmed) array; computable ring operations, `eval`, `divByMonic`, Lagrange interpolation, NTT | `toPoly` (`ToPoly/Core.lean:60`, noncomputable); **`ringEquiv : CPolynomial R ≃+* Polynomial R`** (`ToPoly/Equiv.lean:176`, needs `[LawfulBEq R] [Nontrivial R]`); `toPolyLinearEquiv : CPolynomial R ≃ₗ[R] R[X]` (`ToPoly/Degree.lean:39`); `toPoly_injective` (`ToPoly/RingHom.lean:33`) |
| `QuotientCPolynomial R` | `C/Univariate/Quotient/` | quotient of `Raw` by coefficient-wise equality | equivalent to `CPolynomial` (`Quotient/Equiv.lean`) |
| `CMlPolynomial R n` | `C/Multilinear/Basic.lean:39`: `Vector R (2 ^ n)` (monomial basis); `CMlPolynomialEval` (:47, Lagrange basis) | multilinear | `equivMvPolynomialDeg1 : CMlPolynomial R n ≃ MvPolynomial.restrictDegree (Fin n) R 1` (`Multilinear/Equiv.lean:200`) |
| `CMvPolynomial n R` | `C/Multivariate/` | sparse multivariate | `polyRingEquiv : CMvPolynomial n R ≃+* MvPolynomial (Fin n) R` (`Multivariate/MvPolyEquiv/Instances.lean:372`); `eval_equiv`, `totalDegree_equiv` (`MvPolyEquiv/Eval.lean:53`, `:60`) |
| `CBivariate` | `C/Bivariate/` | `CPolynomial (CPolynomial R)` | `Bivariate/ToPoly.lean:278` `ringEquiv` |

Transport lemmas for the univariate case, all proved (`C/Univariate/ToPoly/Impl.lean`):

```lean
theorem eval_toPoly      [BEq R] [LawfulBEq R] (x : R) (p : CPolynomial R) : eval x p = p.toPoly.eval x      -- :61
theorem coeff_toPoly     [BEq R] [LawfulBEq R] (p : CPolynomial R) (i : ℕ) : p.coeff i = p.toPoly.coeff i    -- :94
theorem degree_toPoly    [BEq R] [LawfulBEq R] (p : CPolynomial R) : p.degree = p.toPoly.degree              -- :137
theorem natDegree_toPoly [BEq R] [LawfulBEq R] (p : CPolynomial R) : p.natDegree = p.toPoly.natDegree        -- :154
theorem monic_toPoly_iff …                                                                                   -- :196
```

plus `toPoly_add/_mul/_sub/_neg/_pow/_sum/_prod/_C/_X/_one/_zero` (`ToPoly/Equiv.lean:32-170`), `divByMonic_toPoly_eq_divByMonic` (`DivisionCorrectness.lean:488`), `degreeLTEquiv` (`ToPoly/Degree.lean:135`; `CPolynomial` of degree `< n` ≃ `Fin n → R`).

### 4.2 Is CompPoly needed here?

- **For `Reference.verify` itself: no.** A verifier handles field elements and group elements only; `W/formal/Midfall` imports from CompPoly only `CompPoly.Fields.BLS12_381.Basic` and `CompPoly.Fields.PrattCertificate` (concrete primes and primality certificates) and from ArkLib only `ArkLib.Data.GroupTheory.PrimeOrder` (grep of `^import` lines under `W/formal/Midfall`). The verifier's polynomial content (Lagrange basis evaluations, vanishing polynomial at `x`) is computed pointwise.
- **For the abstract protocol layer: only by contagion.** ArkLib's KZG takes `CPolynomial (ZMod p)` (`A/Commitments/Functional/KZG/Basic.lean:65`, coefficients as `Fin (n+1) → ZMod p` converted with `CPolynomial.ofFn`), and ArkLib's `QuotientZeroTest`, `GeneratorBatch` and Plonk type their oracle messages as `FiniteDomainQuotient.Poly d := {p : CPolynomial F // p.toPoly.natDegree ≤ d}` (`A/Data/Polynomial/FiniteDomainQuotient.lean:128`). Whoever reuses those components inherits `CPolynomial` in statements. All the *mathematics* in those files is done after `toPoly`, in Mathlib's `Polynomial`.
- **Recommendation.** State the local abstract protocol over Mathlib `Polynomial (ZMod p)` with degree bounds (`Polynomial.degreeLT`), since no prover is executed in this project (completeness and zero-knowledge are out of scope) and nothing needs to compute with polynomials. Cross to `CPolynomial` only at the boundary of a reused ArkLib component, through `ringEquiv` / `degreeLTEquiv`; the cost is a few transport lemmas per component (they exist). Do not adopt `CPolynomial` as the spec's own representation: it adds `[BEq R] [LawfulBEq R]` side conditions and canonical-form proofs with no benefit for a verifier-side development.
- The multilinear, multivariate and bivariate representations are **not needed** (halo2/Plonk is univariate). Mathlib's `MvPolynomial` is enough for the one place a multivariate object appears (gate expressions as polynomials in column values; Schwartz–Zippel over several challenges), and VCVio's `prEvent_eval_eq_zero_univ_le_div` is stated for it.

---

## 5. Verdict: in which definitions to state the two layers, with examples

None of the Lean in this section was compiled (no builds allowed in this research task). Library names, argument orders and line numbers are the ones read at the pin; every identifier marked `[LOCAL]` does not exist and must be written.

### 5.1 Verdict in one table

| Layer of the spec | State it in | Why | Reused proved theorems |
|---|---|---|---|
| (i) IT soundness of the polynomial IOP, one lemma per argument | ArkLib **legacy** layer: `OracleVerifier.rbrKnowledgeSoundnessWith` per component, with a **named** `Extractor.RoundByRound` and `KnowledgeStateFunction` (2.5) | a statement about one fixed prefix and one fresh challenge; no prover, no oracle state; it is what Fiat-Shamir consumes; ArkLib's Plonk and Spartan are stated this way | `OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded` (2.6), `liftContext_rbrKnowledgeSoundnessWith` (2.16), `OracleVerifier.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith_of_guarded` (2.5), components `QuotientZeroTest`, `GeneratorBatch` (2.13), counting lemmas (2.13, 3.5) |
| Interactive corollary (sanity anchor, optional) | ArkLib `OracleVerifier.knowledgeSoundnessWith` with the folded extractor and error `∑ i, ε i` | free from the bridge; documents the IOP in the community's vocabulary | as above |
| KZG layer (commitments are polynomials; openings are evaluations) | **Local game** over VCVio: `GroupModel.Interaction.Adversary` / `IsAlgebraic` for the adversary class, `PairingDLog.experiment` (or `TSDH`/`ARSDH`) with a **named reduction** for the bound | ArkLib has no AGM, no extractability theorem, no batch opening; ArkLib's `∀ adversary` assumption style is refuted by its own `not_tSdhAssumption_univ`; VCVio has the adversary class and the assumption games, and unconditional generic-group bounds for them | VCVio `Adversary.run_valid`, `toExplained_run`, `PairingDLog.experiment_ofGeneric_le_of_total`, `TSDH.experiment_ofGeneric_le_of_total`; ArkLib KZG algebra lemmas (`KZG/Algebra.lean`, `Binding.lean`) as proof material |
| (ii) NI knowledge soundness of `Reference.verify` in the ROM | **Local game** as a VCVio `OracleComp (unifSpec + (Bytes →ₒ H256))` program run under `(Bytes →ₒ H256).romImpl` from the empty cache; adversary class by `IsQueryBoundP`; named extractor; bound with named reduction | ArkLib's `knowledgeSoundnessWith` has a fixed statement, no query bound, an unrestricted prover and per-round typed oracles (2.4, 2.8); no ArkLib FS soundness theorem exists | VCVio `prEvent_randomOracle_le_of_bad_queries(_weighted)` (3.3a), union/bad-event lemmas (3.6), collision bounds; ArkLib interaction-layer `stateRestoration_knowledge_soundness` as template or, for the prefix-keyed idealisation, as a theorem (2.14) |
| Refinement `Reference.verify` ↔ abstract verifier | plain Lean equalities; ArkLib's `Verifier.IsGuardedWith` shape (`verify = if check then pure out else failure`) for the abstract verifier | makes "verifier-side completeness" a prover-free iff | — |

"ArkLib notions where they exist" is therefore satisfiable for the IT layer in full, and only for vocabulary (not for theorems) at the top level. Section 5.6 says why the top-level theorem should not be forced into `Verifier.knowledgeSoundnessWith`. **All of section 5 is relative to the pinned revisions.** Upstream `main` now has a non-interactive argument notion that fits the top level much better, and has deleted the legacy templates used in 5.2; section 6.4 says what changes if the pin is bumped.

### 5.2 Example (i): the information-theoretic layer

Shape copied from `A/ProofSystem/Plonk/Assembly/Reduction.lean:216` and `:310` and `A/ProofSystem/Spartan/Security.lean:179`, `:230`.

```lean
import ArkLib.OracleReduction.Security.RoundByRound
import ArkLib.OracleReduction.Security.GuardedBridges
import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound

namespace Midfall.Security.Iop

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

variable {p : ℕ} [Fact (Nat.Prime p)]
-- Ambient oracle, as in ArkLib's statements. The IOP makes no ambient query, so the
-- theorems hold for every `oSpec`, `init`, `impl`.
variable {ι : Type} (oSpec : OracleSpec ι) {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/- [LOCAL] for a circuit description `C : Circuit (ZMod p)`:
   `pSpec C : ProtocolSpec (rounds C)`           messages: degree-bounded polynomials
                                                 challenges: see 5.3 (d) for `ZMod p` versus `H256`
   `Stmt C`, `OStmt C`, `Wit C`                  public inputs; fixed/permutation oracles; advice
   `relIn C : Set ((Stmt C × ∀ i, OStmt C i) × Wit C)`   "the advice satisfies C on the public inputs"
   `oracleVerifier C : OracleVerifier oSpec (Stmt C) (OStmt C) Bool (fun _ : Empty => Unit) (pSpec C)`
   `stage C i`, `stageError C i`                 one guarded component per argument
   `rbrExtractor C`, `knowledgeStateFunction C`  obtained by `seqCompose`, not written by hand -/

/-- Per-challenge error of the whole IOP: each challenge is charged the error of the argument
that consumes it (theta: lookup compression; beta, gamma: permutation and LogUp; the trash
challenge; y: constraint batching; x: the quotient identity; the multi-open challenges). -/
noncomputable def error (C : Circuit (ZMod p)) : (pSpec C).ChallengeIdx → ℝ≥0 :=
  fun i => let ij := seqComposeChallengeIdxToSigma i; stageError C ij.1 ij.2

/-- Round-by-round knowledge soundness of the abstract halo2 IOP, with a named extractor. -/
theorem oracleVerifier_rbrKnowledgeSoundnessWith (C : Circuit (ZMod p)) :
    (oracleVerifier oSpec C).toVerifier.rbrKnowledgeSoundnessWith init impl
      (relIn C) acceptRejectOracleRel _
      (rbrExtractor oSpec C) (knowledgeStateFunction oSpec init impl C) (error C) := by
  -- `OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded` applied to the stages;
  -- one goal per argument, each closed by that argument's own lemma (below).
  sorry

/-- The lemma for one argument, here LogUp. `Logup.relIn` says "every looked-up tuple is in the
table"; `Logup.relOut` says "the helper and accumulator oracles satisfy the LogUp identities on
the domain", which is the input relation of the quotient stage. -/
theorem Logup.oracleVerifier_rbrKnowledgeSoundnessWith (C : Circuit (ZMod p)) (a : Logup.Arg C) :
    (Logup.oracleVerifier oSpec C a).toVerifier.rbrKnowledgeSoundnessWith init impl
      (Logup.relIn C a) (Logup.relOut C a) _
      (Logup.rbrExtractor oSpec C a) (Logup.knowledgeStateFunction oSpec init impl C a)
      (fun _ => ((Logup.badChallenges C a : ℕ) : ℝ≥0) / Fintype.card (ZMod p)) := by
  sorry

/-- Interactive corollary with the explicit folded extractor and the summed error. -/
theorem oracleVerifier_knowledgeSoundnessWith (C : Circuit (ZMod p)) :
    (oracleVerifier oSpec C).knowledgeSoundnessWith init impl
      (relIn C) acceptRejectOracleRel
      (rbrExtractor oSpec C).foldExtractor (∑ i, error C i) :=
  OracleVerifier.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith_of_guarded
    (guardedForm oSpec C) (knowledgeStateFunction oSpec init impl C)
    (oracleVerifier_rbrKnowledgeSoundnessWith oSpec init impl C)

end Midfall.Security.Iop
```

(The `sorry`s above mark where the local proofs go; they are not library gaps.)

Notes on this example.

- `acceptRejectOracleRel : Set ((Bool × (∀ _ : Empty, Unit)) × Unit) := { ((true, isEmptyElim), ()) }` is `A/OracleReduction/Prelude.lean:141`; `OracleProofVerifier` is `A/OracleReduction/Basic.lean:693`.
- **Multi-phase challenges (decision 5).** `relIn` is a set of `(statement, witness)` pairs fixed before round 0, so it cannot mention a transcript challenge. For gates that read challenges, the general statement is a **transcript event**, not an input relation: "the verifier accepts and the extracted advice does not satisfy the gates instantiated at this transcript's challenges". ArkLib has the tool for that form: `Verifier.prob_terminal_event_le_of_badEvents` (`A/OracleReduction/Security/Accumulation.lean:180`; it is in `namespace Verifier` and takes the prover as an argument), which bounds by `∑ i, ε i` the probability of *any* terminal transcript event `E : pSpec.FullTranscript → Prop` that implies a bad-event state, and `Verifier.GuardedForm.knowledgeSoundnessWith_of_output_transcript_event` (`Security/Acceptance.lean:167`). In the composed form it is simply the chain of intermediate relations `rel i` of `seqCompose` (2.6): the relation after phase `k` has the phase-`k` challenges in its *statement* `Stmt i`, so each stage is an ordinary relation-to-relation reduction; only the end-to-end reading "there is a witness for an NP relation" is lost. The plain corollary (no challenge-reading gate) is the special case where `rel 0` is an NP relation.
- **What the IOP's "oracle messages" are.** As in ArkLib's Plonk, messages are polynomials with a degree bound and the verifier queries evaluations. The halo2 verifier instead receives claimed evaluations and one multi-open proof. That difference is the job of the KZG layer (5.5 item 3), not of the IOP.

### 5.3 Mismatches between the libraries and `Reference.verify`, and how to bridge each

Facts about the Reference verifier used here: `abbrev Hash := Bytes → H256` (`W/formal/Midfall/Reference/Exec/Native.lean:110`), `H256 := BitVec 256`, `Bytes := ByteArray` (`Common/Bytes.lean:69,72`); `Reference.verify (E) (H : Hash) (F) (params) (vk) (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit` (`Reference/Verdict.lean:88`); the transcript (`Exec/Transcript.lean`) keeps `state : Bytes` (bytes absorbed since the last squeeze), `common` appends `toInput` of the absorbed value (:150), `squeeze` computes `d := wordToBytesBE (t.hash t.state)` and **replaces the state by `d`** (:157), `squeezeChallenge` returns `frOfDigest (bytesToWordBE d)` (:166) with `frOfDigest (d : H256) : Fr p := Nat.cast d.toNat` (`Common/Codec.lean:61`); `read` decodes a fixed-width value from the proof bytes and absorbs its canonical `toInput` (:175); the verifying key enters the transcript only through `vk.transcriptRepr : Fr` (`Exec/VerifyingKey.lean:77`, `:99`). The hash is a field of the transcript state and is called nowhere but in `squeeze`.

**(a) Pure function with `H` as a parameter, versus oracle computations.** ArkLib verifiers are `StmtIn → FullTranscript pSpec → OptionT (OracleComp oSpec) StmtOut`; VCVio adversaries and games are `OracleComp spec α`. The VCVio object that corresponds to "a function taking the hash" is `evalWithAnswerFn (QueryImpl.ofFn H) oa` (3.2): a pure function `H` is a `QueryImpl (Bytes →ₒ H256) Id`. So the bridge is a refinement lemma of the form

```lean
theorem verify_eq_evalWithAnswerFn (H : Hash) … :
    Reference.verify (Gₜ := Gₜ) E H F params vk inst π =
      evalWithAnswerFn (QueryImpl.ofFn H) (verifyM (Gₜ := Gₜ) E F params vk inst π)
```

for a `[LOCAL]` oracle program `verifyM … : OracleComp (Bytes →ₒ H256) (Except Fault Unit)`, quantified over **every** `H`. The game then runs `verifyM` against the lazy random oracle, and the lemma says that what the game runs is `Reference.verify` with the oracle's table. To keep `verifyM` from being a second copy of the verifier, factor the verifier first (this factoring is the refinement theorem of decision 1 anyway):

1. `[LOCAL]` a pure description of the transcript: `segments E F vk inst π : Option (List Bytes)` (the byte strings absorbed between consecutive squeezes, a function of the proof bytes and the read schedule only, since the hash is not consulted when reading) and `chain H segs : List H256` (`d₀ := H s₀`, `dᵢ₊₁ := H (wordToBytesBE dᵢ ++ sᵢ₊₁)`);
2. `[LOCAL]` `Reference.verify E H … π = .ok () ↔ ∃ segs, segments … = some segs ∧ Check … (chain H segs)`, with `Check` hash-free;
3. the oracle twin is then only `chainM : List Bytes → OracleComp (Bytes →ₒ H256) (List H256)` (ten lines), with `evalWithAnswerFn (QueryImpl.ofFn H) (chainM segs) = chain H segs` by induction, and `verifyM := do let ds ← chainM segs; pure (check ds)`.

**(b) `Bytes` is infinite: no uniformly random `H`.** `$ᵗ (Bytes → H256)` does not exist and VCVio's lazy = eager theorems assume `[Finite D]` (3.3). Three ways, in order of preference:

1. **Lazy oracle (recommended).** State the game as `(simulateQ (Bytes →ₒ H256).romImpl game).run' ∅`. No uniform function is ever needed, and VCVio's bad-query bounds for infinite key domains (3.3a) apply directly; their hypothesis `htrace` quantifies over all pure tables `g : Bytes → H256` and deterministic runs, which is where `Reference.verify … g …` appears literally (through (a)).
2. **Uniform table on the reachable keys.** For a fixed game program `oa`, `possibleQueryKeys oa` is a finite set and VCVio proves `randomOracle_restrictQueries`, `evalWithAnswerFn_restrictQueries` (`FreshQuery.lean:463`, `:414`) and `evalDist_simulateQ_randomOracle_run'_eq_completeTable`. Combining them gives, as a short `[LOCAL]` corollary (not stated in VCVio), `𝒟[(simulateQ randomOracle oa).run' ∅] = 𝒟[do let g ← $ᵗ ((d : S) → H256); pure (evalWithAnswerFn (QueryImpl.ofFn (extendTable S g)) oa)]`. This yields a top-level corollary in which `Reference.verify E H …` appears with `H := extendTable S g` for a uniformly sampled finite table `g`.
3. **Bounded-length domain.** The inputs hashed by the verifier have length at most `32 + |π| + (absorbed vk and instance bytes)`. Restricting the oracle to byte strings up to a bound gives a finite domain and `evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable` applies. Costs a subtype of `Bytes` everywhere; not recommended.

**(c) One hash and a chain, versus ArkLib's per-round prefix-keyed oracles.** ArkLib's `fsChallengeOracle` (2.1) and the interaction layer's `Key` (2.14) give challenge `i` as an independent oracle applied to `(statement, m₁, …, mᵢ)`. The Reference transcript computes `dᵢ = H(dᵢ₋₁ ‖ sᵢ)`. The two agree up to (1) **chain collisions**: two different histories reaching the same 32-byte state; bounded by a birthday term in the number of hash queries (VCVio `QueryTracking/Collision.lean`, `Birthday.lean`), and (2) **unambiguous parsing**: the map from (previous digest, absorbed values) to the hashed byte string must be injective for a fixed schedule; true here because every absorbed item has a fixed width determined by the verifying key and `Features` (G₁ points absorbed in a 128-byte form, scalars as 32 big-endian bytes; `Exec/Transcript.lean:86-100`) and the digest prefix has fixed width 32; and (3) **domain separation between rounds**: unlike ArkLib's oracles, the single hash is not indexed by the round, so "a query for round `i` reused as a query for round `j`" must be excluded by the same length/schedule argument or charged to the collision term. This needs a local theorem ("chained Fiat-Shamir"); nothing in either library states it.

**(d) Challenges are not uniform field elements.** `frOfDigest` reduces a uniform 256-bit value modulo `p`. ArkLib's rbr definition samples `$ᵗ (pSpec.Challenge i)`. Two options:

- *Type the IOP's challenges as `H256`* and let the abstract verifier apply `frOfDigest`. `SampleableType (BitVec 256)` exists (Mathlib `FinEnum (BitVec n)`, `Mathlib/Data/FinEnum.lean:302`, through VCVio's `FinEnum` instance `SampleableType/Basic.lean:179`; `evalDist_bitVec` at `SampleableType/Measure.lean:130`). Every per-round bound then needs the `[LOCAL]` counting lemma

```lean
theorem prEvent_frOfDigest_mem_le (Bad : Finset (ZMod p)) :
    Pr{let d ← $ᵗ H256}[(frOfDigest d : ZMod p) ∈ Bad] ≤
      ((Bad.card * (2 ^ 256 / p + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256
```

  (from `SampleableType.prEvent_uniformSample`, 3.5: each residue has at most `⌊2^256/p⌋ + 1` preimages). The error per challenge becomes `k·(⌊2^256/p⌋+1)/2^256 ≤ (k/p)·(1 + p/2^256)` instead of `k/p`. This is exact and keeps the refinement to `Reference` an equality.
- *Keep `ZMod p` challenges in the IOP* (reusing ArkLib components verbatim) and pay the same factor once, in the Fiat-Shamir theorem, through the weighted bad-query lemma (3.3a), whose `hbad` hypothesis is about resampling a hash cell `$ᵗ H256` anyway. **Recommended**: the IOP stays in ArkLib's standard form (`Fintype.card F` denominators, components reusable), and the non-uniformity is handled in exactly one place.

**(e) Fixed statement, no query bound, unrestricted prover.** ArkLib's `knowledgeSoundnessWith` quantifies `∀ stmtIn` outside the probability, never bounds queries, and lets the prover be any function (2.4). A NARK statement in the ROM with an SRS needs: statement chosen by the adversary after seeing the SRS and after hash queries; at most `Q` hash queries; an algebraic adversary. Hence a local game (5.4). The interaction-layer state-restoration theorem (2.14) has the first two features and is the model to follow.

**(f) What binds the statement into the hash.** The transcript absorbs `vk.transcriptRepr` (a field element stored in the key, not recomputed by the verifier), then the instance. The soundness theorem must therefore assume, in `KeyOf C vk` or as an explicit hypothesis, whatever the proof needs of `transcriptRepr`. In a model where `vk` is fixed before the oracle is sampled (non-adaptive in `vk`, adaptive in the instance), nothing is needed of it; for a statement adaptive in `vk` it would have to be a collision-resistant digest of the key, which the verifier does not check. Recommended: fix `C` and `vk` outside the probability (they are deployment constants), make only `inst` and `π` adversarial.

**(g) Groups: multiplicative (ArkLib, `Reference`) versus additive (VCVio).** `Reference` and ArkLib's KZG use `[Group Gᵢ] [PrimeOrderWith Gᵢ p] [Module (ZMod p) (Additive Gᵢ)]` and a pairing that is linear on `Additive` (`Exec/Native.lean:68-73`). VCVio's games and group model use `[AddCommGroup G] [Module F G]`. Instantiate VCVio at `G := Additive G₁`, `F := ZMod p`; ArkLib's own `Groups.tSdhExperiment` then never appears in the spec. No equivalence between ArkLib's and VCVio's t-SDH/ARSDH experiments is proved at the pin; do not depend on one.

**(h) IOP messages are polynomials; proofs contain commitments and evaluations.** ArkLib has no interface from "oracle message + evaluation query" to "commitment + claimed evaluation + opening proof". This must be designed locally (5.5 item 3).

### 5.4 Example (ii): non-interactive knowledge soundness of `Reference.verify` in the ROM (with the AGM for KZG)

```lean
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation   -- `OracleSpec.romImpl`
import VCVio.OracleComp.QueryTracking.QueryBound.Basic          -- `IsTotalQueryBound`
import VCVio.CryptoFoundations.GroupModel.Interaction           -- algebraic adversaries
import VCVio.CryptoFoundations.HardnessAssumptions.PairingDLog  -- (q₁,q₂)-DLOG
import Midfall.Reference.Verdict                                -- `Reference.verify`

namespace Midfall.Security

open OracleComp OracleSpec GroupModel
open Midfall Midfall.Halo2 Midfall.Reference
open scoped ENNReal

-- the variables of `Reference/Verdict.lean:73` (prime `p`, groups `G₁ G₂ Gₜ`, pairing, …)

/-- The single hash oracle of the model: byte strings to 256-bit digests. -/
abbrev hashSpec : OracleSpec Bytes := Bytes →ₒ H256

/-- [LOCAL] The oracle program whose pure reading is `Reference.verify` (5.3 (a)). -/
def verifyM (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    OracleComp hashSpec (Except Fault Unit) := sorry

/-- [LOCAL, refinement] For EVERY hash function, the executable verifier is that program
answered by the function. This is the only place where `H : Hash` and oracles meet. -/
theorem verify_eq_evalWithAnswerFn (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) :
    Reference.verify (Gₜ := Gₜ) E H F params vk inst π =
      evalWithAnswerFn (QueryImpl.ofFn H) (verifyM (Gₜ := Gₜ) E F params vk inst π) := sorry

/-- [LOCAL] The two source groups as VCVio sorts, additively. -/
abbrev Src (G₁ G₂ : Type) : Bool → Type
  | false => Additive G₁
  | true  => Additive G₂

/-- [LOCAL] An algebraic prover (Fuchsbauer–Kiltz–Loss): it receives the SRS as group inputs,
makes hash queries, and outputs public inputs and proof bytes. `Interaction.Adversary` carries
the proof (`algebraic`) that every group element it sends out, in a hash query or in its final
output, is explained by coefficients over the group elements it has received. -/
abbrev AlgProver (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ : Type) [Group G₁] [Group G₂]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)] :=
  Interaction.Adversary (ZMod p) (Src G₁ G₂) PublicData HashQuery (fun _ => H256)
    (Array (Fr p) × ProofItems)

/-- [LOCAL] Outcome of one run: the verdict of the verifier, the instance, the extracted
witness. -/
structure Outcome (p : ℕ) (C : Circuit (Fr p)) where
  verdict : Except Fault Unit
  inst : Array (Fr p)
  witness : C.Witness

/-- [LOCAL] The experiment: sample the trapdoor, derive the SRS and the key, run the prover
with access to the hash oracle, verify with the SAME oracle, run the NAMED extractor on the
prover's explanations. -/
def ksExperiment (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (C : Circuit (Fr p))
    (mkVk : Srs p G₁ G₂ → VerifyingKey (Fr p) G₁) (A : AlgProver p G₁ G₂) :
    OracleComp (unifSpec + hashSpec) (Outcome p C) := do
  let τ ← ($ᵗ (ZMod p) : ProbComp (ZMod p))
  let srs := Srs.ofTrapdoor C.degreeBound τ
  let vk := mkVk srs
  let (out, _) ← A.run (hashHandler E) (srs.toMessage vk)     -- hash queries go to the oracle
  let (inst, items) := out.value.data
  let π := encodeProof E items out.value.groups                -- proof bytes, as `verify` reads them
  let verdict ← verifyM (Gₜ := Gₜ) E F srs.verifierParams vk inst π
  return ⟨verdict, inst, extract C srs out⟩                     -- `extract` is a definition, not ∃

/-- Knowledge soundness of the Reference verifier: for every algebraic prover making at most
`Q` hash queries, the probability that the verifier accepts while the named extractor's
witness does not satisfy the circuit is at most the Fiat–Shamir-amplified IOP error, plus the
hash-chain collision term, plus the success probability of a NAMED (q₁,q₂)-DLOG solver built
from the prover. -/
theorem verify_knowledgeSound
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (C : Circuit (Fr p))
    (mkVk : Srs p G₁ G₂ → VerifyingKey (Fr p) G₁) (hkey : ∀ srs, KeyOf C srs (mkVk srs))
    (A : AlgProver p G₁ G₂) (Q : ℕ) (hQ : ∀ input, IsTotalQueryBound (A.main input) Q) :
    Pr{let r ← (simulateQ hashSpec.romImpl (ksExperiment (Gₜ := Gₜ) E F C mkVk A)).run' ∅}[
        r.verdict = .ok () ∧ ¬ C.Satisfies r.inst r.witness]
      ≤ fsError C Q
        + chainError Q (rounds C)
        + Pr{let b ← PairingDLog.experiment (Additive.ofMul g₁) (Additive.ofMul g₂)
              (qdlogSolver (Gₜ := Gₜ) E F C mkVk A)}[b = true] := sorry

end Midfall.Security
```

How the library pieces are used.

- `hashSpec.romImpl` is `OracleSpec.romImpl` (`V/OracleComp/QueryTracking/RandomOracle/Simulation.lean:226`): `unifFwdImpl hashSpec + hashSpec.randomOracle : QueryImpl (unifSpec + hashSpec) (StateT hashSpec.QueryCache ProbComp)`. It needs `[DecidableEq Bytes]` and `[SampleableType H256]`; the second exists (5.3 (d)); `DecidableEq ByteArray` is provided by Batteries (`L/batteries/Batteries/Data/ByteArray.lean:14`).
- `Interaction.Adversary`, `Adversary.run`, `Explained`, `Explained.Valid`: `V/CryptoFoundations/GroupModel/Interaction.lean:133`, `:142`, `:60`, `:72`. `A.run impl input : N (Explained F Result G × Groups G)`; `Adversary.run_valid` (:151) gives that the final explanation is valid over the received group inputs, which is what `extract` reads to turn every commitment in the proof into a polynomial (its coefficient vector over the SRS powers).
- `PairingDLog.experiment` and `PairingDLog.Adversary`: `V/CryptoFoundations/HardnessAssumptions/PairingDLog.lean` (3.9). The reduction is a term `qdlogSolver … A`, per VCVio gotcha 11 and ArkLib's `not_tSdhAssumption_univ`. If a statement without any assumption is wanted, VCVio's `PairingDLog.experiment_ofGeneric_le_of_total` bounds the last term for generic-group provers by `(…)/|F|` (3.9); that needs the solver to be expressed as a generic (handle) program, which is extra work and optional.
- `fsError C Q` is `(Q + rounds C) · max_i ε_i`-shaped (or the per-round `Q · sup + ∑` of 2.14), where `ε_i` are the IOP errors of 5.2, with the `(1 + p/2^256)` factor of 5.3 (d).
- The plain corollary and the general statement (decision 5): `C.Satisfies r.inst r.witness` is the NP-relation form. In general the event is `¬ C.SatisfiesAt r.inst r.witness r.challenges`, with `r.challenges` the chain's challenges (which the experiment has in hand).

Four modelling points that this example exposes and that the spec must decide explicitly.

1. **The SRS is sampled inside the experiment, so the key cannot be a constant.** A computational bound needs the trapdoor to be random in the game, hence `vk` is a function of the SRS (`mkVk`) and the key predicate takes the SRS: `KeyOf C srs vk`. (For the IOP layer and for the refinement theorem, `vk` can stay a constant.)
2. **Hash queries must carry explanations.** A straight-line AGM proof needs the polynomial behind a commitment to be fixed when the commitment is hashed, i.e. the prover must explain group elements at hash-query time (the FKL convention for algebraic adversaries with a random oracle), which is what `Interaction.IsAlgebraic` requires of *typed* queries. But `Reference` hashes **bytes**. VCVio's own warning applies (`Interaction.lean:26-28`): "The plain-data/group distinction is syntactic. Games must not hide unlisted group inputs in plain data … Neither that semantic independence condition nor computational efficiency is enforced here." So the query alphabet `HashQuery` and `hashHandler` must be designed so that a byte string containing a G₁ encoding at a position where the verifier's schedule reads a point can only be queried with that point listed as a group argument; whatever cannot be enforced by typing is an **explicit restriction on the adversary class** and must be listed among the model assumptions. I could not find this designed anywhere in the two libraries; it is the main open modelling risk of the top-level statement. (With final-output explanations only, I believe a proof would need rewinding and lose tightness; I did not verify this against a reference.)
3. **Proof bytes versus proof items.** The algebraic prover outputs typed items (group elements with explanations, scalars); the game encodes them to the wire bytes `Reference.verify` reads (`encodeProof`, the inverse of the decoding `Reference` already has: `msgWire`, `readMsgs`, `repack`). A prover that outputs raw bytes not in the image of `encodeProof` is rejected by decoding or is outside the adversary class; say which.
4. **Coins.** `Interaction.Adversary.main` has no `unifSpec` access; give the prover coins through its input or a sampling query.

### 5.5 What must be built locally

Sizes are rough estimates by analogy with the closest library code (ArkLib vanilla Plonk 3,604 lines; Spartan 3,418; interaction-layer state restoration 1,688 + `Knowledge.lean` ~480; ArkLib KZG single-opening reductions 4,196; VCVio `GenericSDH` + `GenericPairing` 613).

| # | Item | Library base | Estimate (lines) |
|---|---|---|---|
| 1 | Abstract halo2 IOP in ArkLib's legacy layer: circuit and relation model (columns, rotations, gate expressions, multi-phase challenges, blinding rows) | `ProofSystem/Plonk/Relation`, `Encoding` as model only | 1,000–1,500 |
| 1a | Permutation argument (chunked grand products over many columns) | `Plonk/GrandProduct`, `Accumulator`, `Data/Polynomial/PermutationFingerprint.lean` (`prob_fingerprint_eq_zero_le`) | 1,200–1,800 |
| 1b | LogUp lookup argument | none at the pin (no LogUp lemma in any of the three libraries); Mathlib rational functions/partial fractions. Upstream now has the algebra core (6.3) | 1,200–2,000 at the pin |
| 1c | Custom gates and batching by `y` | `Component/GeneratorBatch.lean`, `Plonk/Batch` | 400–700 |
| 1d | Trash argument | none | not estimated (I did not read its definition; another agent's topic) |
| 1e | Vanishing/quotient with split quotient | `Component/QuotientZeroTest.lean` (`oracleVerifier_rbrKnowledgeSoundnessWith`, error `d/|F|`) | 300–600 |
| 1f | Assembly, error ledger, guarded forms, composed extractor | `seqCompose_rbrKnowledgeSoundnessWith_of_guarded`, Spartan `Security.lean` as template | 600–900 |
| 2 | Chained-hash Fiat-Shamir: rbr knowledge certificate ⇒ `(Q + k)·ε + collisions` against a lazy oracle on `Bytes`, with the `frOfDigest` factor | VCVio `prEvent_randomOracle_le_of_bad_queries_weighted`, collision/birthday files; ArkLib `StateRestoration*` as template | 2,500–4,000 |
| 3 | KZG in the AGM: polynomial from explanation; single-opening extraction lemma; halo2 multi-point multi-polynomial opening reduced to it; named (q₁,q₂)-DLOG solver | VCVio `Interaction`, `PairingDLog`; ArkLib `KZG/Algebra.lean`, `Binding.lean` as proof material | 3,500–5,500 |
| 4 | IOP ↔ PCS interface ("evaluation query" ↔ "claimed evaluation + opening"), and the hop from the NI game with commitments to the IOP game with polynomials | none | 1,500–2,500 |
| 5 | Hash side of the refinement: `segments`, `chain`, `chainM`, `verifyM`, `verify_eq_evalWithAnswerFn`, injectivity of the absorbed encoding | VCVio `evalWithAnswerFn`, `simulateQ` laws | 600–1,000 (on top of the algebraic refinement, another agent's topic) |
| 6 | Game, adversary class (typed hash queries), extractor, top-level assembly; adapters multiplicative ↔ additive | VCVio `Additive` instantiation | 800–1,200 |
| 7 | Counting lemma for `frOfDigest`; `SampleableType`/`Fintype` plumbing | `SampleableType.prEvent_uniformSample` | 100–200 |
| 8 | Accumulator and IVC recursion | none in the libraries (ArkLib's `Plonk/Accumulator` is the permutation accumulator, unrelated) | other agent |

Items 1–1f are "ordinary" ArkLib-style work with a worked template. Items 2, 3 and 4 have **no proved precedent in either library** and carry the schedule risk; item 2 has a close template, items 3–4 only a design note (`L/VCVio/docs/design/group-models.md` §8.3).

### 5.6 Why the top-level theorem should not be forced into `Verifier.knowledgeSoundnessWith`

One can type the Reference verifier as an ArkLib `NonInteractiveVerifier Bytes hashSpec (Array (Fr p)) Bool` and instantiate `knowledgeSoundnessWith (init := pure ∅) (impl := hashSpec.randomOracle)`. The resulting proposition quantifies over **every** `Prover hashSpec …` with no query bound and no algebraic restriction, for a **fixed** statement, with no SRS in the game (2.4). For a KZG-based argument it is false for any useful error: an unrestricted prover can query the hash without bound, and nothing models the SRS trapdoor being hidden. It is the right definition for the IOP (5.2) and the wrong one for the argument. The spec should say so in one sentence and state the argument-level theorem as the game of 5.4, borrowing ArkLib's *shape* (named extractor, event "extracted witness invalid ∧ accept", `≤ error`) but not its definition.

### 5.7 Vacuity checks specific to these definitions

1. **Named extractor.** `Verifier.knowledgeSoundness_iff_relationSoundness` (`A/OracleReduction/Security/UnboundedExtraction.lean:194`) shows the `∃ extractor` form is plain soundness; `rbrSoundness_iff_rbrKnowledgeSoundness` (`Security/Implications.lean:76`) the same round by round. Use only the `…With` forms and a `def extract`.
2. **Named reduction.** `Groups.not_tSdhAssumption_univ` / `not_arsdhAssumption_univ` (ArkLib KZG `HardnessAssumptions.lean`) and VCVio's gotcha 11: a hypothesis `∀ adversary, advantage ≤ ε` is false or only true at trivial `ε`; an `∃ reduction` conclusion is trivially true. The bound must contain `Pr{… experiment (namedSolver A) …}`.
3. **Query-bounded class is meaningful only for the statistical part.** `∀ A, IsTotalQueryBound A Q → …` is a sound way to state the ROM/IOP term (VCVio's stated exception for statistical ROM security), not the KZG term.
4. **The error must be below 1 at the real parameters.** `ℝ≥0`/`ℝ≥0∞` bounds are true but empty if `≥ 1`. Add a numeric lemma instantiating `fsError + chainError` at the BLS12-381 scalar field and a concrete `Q` (e.g. `2^80`) and showing it small.
5. **Failure is not success.** In `Pr{…}` over `OptionT`, missing mass is failure and does not count for the event (ArkLib's definitions rely on this); in the local game the verdict is an `Except` value and the event must be `= .ok ()`.
6. **Satisfiable hypotheses.** `KeyOf C srs (mkVk srs)` for all `srs`, `he : e g₁ g₂ ≠ 0`, `PrimeOrderWith`, degree bounds `C.degreeBound < p`: exhibit one model in which all hold (a test instance), otherwise the theorem may be about nothing.
7. **Guardedness.** ArkLib's bridges need `GuardedForm` (the verifier makes no ambient-oracle query). The abstract IOP verifier satisfies it; state `guardedForm` as a definition and use it, as Plonk/Spartan do.
8. **Relations that are not `Set.univ`.** `relIn C` must mention the public inputs the verifier is given (`inst`), with the instance-column encoding the verifier actually uses; a relation that ignores `inst` makes the theorem say nothing about the instance.

---

## 6. Upstream status (web, read 2026-12-24)

Method and limits: unauthenticated fetches of `raw.githubusercontent.com/Verified-zkEVM/ArkLib/main/…`, the same for `VCV-io`, and `api.github.com/repos/…/commits`, each read through a summarising fetch tool. The tool refused to reproduce long passages verbatim, so **upstream theorem statements below are paraphrases of what the tool reported, not copied Lean**; names and paths are as reported. Nothing upstream was built or type-checked by me. The pin is five weeks old (2026-11-18); upstream `main` was at ArkLib `22814e3b` (2026-12-23) and VCV-io `5e11ce7f` (2026-12-23).

### 6.1 Toolchain and dependency revisions of upstream `main`

- ArkLib `main` `lean-toolchain`: `leanprover/lean4:v4.36.0`. VCV-io `main`: `leanprover/lean4:v4.36.0`. **Same toolchain as the pin.**
- ArkLib `main` `lake-manifest.json`: mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, **the same mathlib revision as `W/formal/lake-manifest.json`**; also identical: batteries `b4b25a38…`, aesop `66ff77cf…`, Qq `ff055a2f…`, plausible `054b228c…`, proofwidgets `2f0f3520…`, importGraph `8370c640…`, LeanSearchClient `4fb58e74…`, Cli `50810f72…`, cslib `22b39634…`, QuantumFoundations `5ecbeec2…`. Different: VCVio `a67dc14a18c8fb0327b8d23d7207652d5f318c29` (pin `f1e63c78…`), CompPoly `ab99722d732540d50314d07589c202266ed0b845` (pin `afb9b136…`), PolyFun `ecbda703308f84f08f5c3532abe8d136f025a652` (pin `528b3b1f…`).
- Consequence: a bump to upstream `main` changes four packages (ArkLib, VCVio, CompPoly, PolyFun) and **neither the Lean toolchain nor mathlib**; the mathlib build cache survives.

### 6.2 How far upstream has moved in five weeks

ArkLib PR numbers went from #1527 (the pin) to #1863. Reported by `README.md`, `ROADMAP.md`, `docs/design/00-current-status.md` and directory listings of `main`:

- Top-level directories of `ArkLib/` on `main`: `Commitments`, `Data`, `Interactive`, `NonInteractiveArgument`, `OracleReduction`, `ProofSystem`, `Relation`, `Security`, `ToCompPoly`, `ToMathlib`, `ToVCVio`. Compared with the pin: `Interaction/` is gone (the new layer is `Interactive/`; PRs #1571, #1573, #1574 of 2026-11-24/25 deleted "the old generic interaction layer" and "the frozen Sumcheck interaction layer"), `AGM/` is gone, and `NonInteractiveArgument/`, `Security/`, `ToVCVio/` are new.
- **The legacy Plonk and Spartan reductions were deleted.** Current-status document: "Plonk is the `protocol` block `Plonk.plonk` …, and the legacy Plonk reductions are deleted"; "ArkLib deleted the legacy Spartan reductions on the `ArkLib.OracleReduction` layer"; Spartan is rewritten as `Choreo` scripts. The legacy layer still holds the security notions, the guarded composition theorems and FRI/Binius/ring-switching/Hachi.
- "no general embedding of the legacy `OracleReduction` layer into the core exists yet" (ROADMAP); `Interactive/Legacy/*` holds partial embeddings and security transfers (#1480, #1481).
- The README repeats: until the port is complete the project gives no backward-compatibility guarantee.

So the two templates this report recommends for the IT layer (2.13, 2.15: legacy `Plonk.Assembly`, legacy Spartan) **exist at the pin and no longer exist upstream.**

### 6.3 What upstream `main` adds, topic by topic

| Topic | At the pin | Upstream `main` (as reported; statements not verified by me) |
|---|---|---|
| **Non-interactive argument notions** | none beyond `NonInteractiveVerifier` (2.2) | `ArkLib/NonInteractiveArgument/NARG.lean` (no `sorry` reported): `NARG.Prover publicSpec Statement NARGString := OracleComp (unifSpec + publicSpec) (Statement × NARGString)` (**the adversary chooses the statement**), `NARG.Verifier := Statement → NARGString → OptionT (OracleComp publicSpec) StmtOut`, `NARG.Extractor := Statement → NARGString → QueryLog publicSpec → QueryLog publicSpec → OptionT (OracleComp (unifSpec + publicSpec)) Witness`; experiments `adaptiveNARGSoundnessExp`, `adaptiveNARGKnowledgeSoundnessExp`; predicates `adaptiveNARGSoundnessQueryBounded … (counts) (t : ℕ) (error)`, `adaptiveNARGKnowledgeSoundnessWithExtractor`, **`adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor (relIn) (langOut) (E) (counts) (t) (error)`** (named extractor, query budget). It also proves the collapse theorems `adaptiveNARGKnowledgeSoundness_iff_adaptiveNARGSoundness` and the query-bounded one, i.e. the existential forms are again plain soundness. |
| **Fiat-Shamir, security** | completeness only (2.8) | `ArkLib/Interactive/FiatShamir/` (`Compiler`, `Soundness`, `KnowledgeSoundness`, `MeasuredKnowledgeSoundness`, `Extractor`, `Salt`, `Grind`, `Completeness`). Compiler: challenges from `keyedChallengeSpec StmtIn protocol`, "each challenge is keyed by the input statement and the preceding prover messages", unsalted, **a typed keyed challenge cache, not one hash on byte strings**. Theorem `Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`: from round-by-round knowledge soundness with per-challenge errors `≤ e` and at most `k` challenge nodes per path, knowledge soundness of `V.fiatShamir` in the world `world.prod (.cached _)` with error `fun q => (q + k) * e`. Also `…_iff_sr`, and measured (cost-bounded extractor) forms. Current-status document: "No protocol under `ArkLib/ProofSystem/` applies them yet." |
| **Duplex-sponge Fiat-Shamir** | not formalized | `ArkLib/Interactive/FiatShamir/DuplexSponge/` (14 files + 5 sub-directories): compiler, completeness, zero knowledge, `Soundness.lean`, `KnowledgeSoundness.lean`, after Chiesa–Orrù, *A Fiat–Shamir Transformation From Duplex Sponges* [CO25]. Reported theorem `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith`: if the salted Fiat-Shamir verifier is knowledge sound with error `ε`, the duplex-sponge verifier is knowledge sound with the named extractor `d2sExtractor codec E`, query budget `Q`, error `ε + (Q + L)^2 / |U|^C + Q * bias.max + bias.total` (`C` capacity, `L` verifier queries, `bias` the codec's decoding bias). Model: a duplex sponge over a unit alphabet with a static rate-aligned codec. |
| **State restoration** | interaction layer only, salted fixed-round game (2.14) | `Security/StateRestoration/Game.lean` `srGame` ("One cached random oracle answers every key"), on any protocol tree with per-node errors, bound `(Q + k) * error`; the salted fixed-round game of the pin "was removed on 2026-12-12". |
| **KZG security** | correctness; binding ⇒ t-SDH and function binding ⇒ ARSDH as ArkLib-local games; no AGM (2.11, 2.12) | Rewritten **in additive notation over a field `F`** against VCVio's experiments. `KZG/AGM/{Adversary,Polynomial,Reduction,FirstReduction,FirstSecurity,RandomizedSecurity,Sampling,Security}.lean`: the adversary is `GroupModel.Interaction.Adversary F (Group G₁ G₂) Unit ℕ (fun k => Fin (k + 1)) D`; `coefficients out i` reads the explanation; `point_eq_commit`. `KZG.AGM.extract_le_pairingDLog`: under `e g₁ g₂ ≠ 0` and a root finder, the extraction experiment's win probability is at most that of a (named) PairingDLog reduction plus `1 / |F|`; `evalBinding_le_pairingDLog`, `functionBinding_le_pairingDLog`. `KZG/Generic/*`: `KZG.Generic.evalBinding_le_generic`, `functionBinding_le_generic` with bound `((n + 1) * (q + 2*n + 3) * (q + 2*n + 4) + 2) / |F|`. **Scope: one commitment, a list of opening claims against it. No random oracle. No batching of several polynomials, no multi-point batched proof (GWC/SHPLONK/halo2 multi-open).** |
| **Group models in VCVio** | 30 files (3.9) | 39 files + 2 directories; new names include `GenericUber`, `GenericUberDecisional`, `PairingExplained`, `PairingVariants`, `HashToGroup`, `AccessibleSpan`, `Virtualize`, `Certificate`. ArkLib issue #1310 ("group models") still listed as in progress. |
| **BCS / IOP + commitment compilation** | 73-line placeholder (2.10) | Not done. Current-status: "no BCS bridge from state restoration"; ROADMAP lists it under Directions; issue #627 is open, last updated 2026-09-29, "No BCS stage is marked complete." |
| **Plonk** | legacy oracle reduction, vanilla, unblinded (2.13) | `Plonk.plonk` on the interaction layer for `Plonk.wireRelation` (and `Plonk.plonkCircuit`): `Plonk.plonk_completeness` (`3N/|F|`), `Plonk.plonk_rbrKnowledgeSoundness`, `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWith` (`(7N - 3)/|F|`). Still vanilla and unblinded; no commitments; no Fiat-Shamir instance. |
| **LogUp** | nothing | PR #1334 merged 2026-11-22 (four days after the pin): `ArkLib/Data/Polynomial/LogDerivative.lean`, `ArkLib/Data/List/NetMult.lean`, `ArkLib/ToMathlib/Algebra/CharP/NatCast.lean`, `ArkLib/ProofSystem/ConstraintSystem/LogUp.lean`. The **algebra core** only (after eprint 2022/1530, Lemmas 3 and 5): `f ⊆ t` iff `∑ 1/(X - f_j) = ∑ m_i/(X - t_i)` for some multiplicities, the reverse direction under the hypothesis that `1 … (largest count)` are nonzero in the field, and a counter-example showing the hypothesis is needed. "There is no protocol work here." PR #1341 (executable native lookup arguments) is open. PR #1639 (merged 2026-12-05) adds tuple fingerprints and grand-product polynomials under `Data`. |
| **Lookups / halo2 gates / trash / multi-open** | nothing | nothing found (ROADMAP: "pairing-based systems" and "IVC folding" are listed under Directions). |

### 6.4 Would a pin bump buy proved theorems? Yes, four that matter

1. **The top-level vocabulary.** `NARG.Verifier.adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor` has exactly the features whose absence at the pin forced a local game in 5.4/5.6: adaptive statement, query budget, named extractor, verifier typed as an oracle program on a string. `verifyM` of 5.3 (a) has its verifier type. It still quantifies over **all** query-bounded provers, so by itself it fits a statistical statement (ROM, or ROM + generic group model with the group as an oracle); for an AGM statement with a named reduction the game remains local, but can follow these definitions' shape exactly.
2. **Fiat-Shamir from round-by-round knowledge soundness**, `(q + k)·e`, proved; and a proved duplex-sponge instance whose error has the same three ingredients as the chained-hash theorem this project needs (a collision term, a per-query decoding-bias term, the underlying error). Neither is the Reference's transcript (one hash, chained state, `frOfDigest`), so item 2 of 5.5 remains, but shrinks to "relate the hash chain to the keyed challenge cache": a collision/injectivity hop plus the decoding bias, in place of a full state-restoration analysis (my estimate: from 2,500–4,000 to 1,000–2,000 lines).
3. **KZG extraction in the AGM**, reduced to PairingDLog with a named reduction, for one commitment and many openings. This is the kernel of item 3 of 5.5; the halo2 multi-polynomial, multi-point batched opening and the random-oracle interplay are still local (estimate: from 3,500–5,500 to 2,000–3,500 lines).
4. **The LogUp algebra core**, which is the hard lemma of item 1b.

What a bump costs.

- No toolchain or mathlib change (6.1); rebuild of ArkLib, VCVio, CompPoly, PolyFun.
- The IT layer would have to be written in the **interaction layer** (`protocol` blocks / `Choreo`), because the upstream Fiat-Shamir theorem consumes that layer's round-by-round notion and the legacy Plonk templates are gone; section 5.2's example (legacy layer) would be rewritten. I have not read upstream source, so I cannot say how heavy that API is or how stable; the commit log shows breaking refactors (`!`) several times a day.
- KZG moved to additive notation; `Reference` is multiplicative with `Additive` (5.3 (g)) — the same instantiation as for VCVio.
- `Midfall` imports four library modules today (grep of `^import` under `W/formal/Midfall`): `ArkLib.Data.GroupTheory.PrimeOrder` (`Reference/Common/Curve.lean:3`), `VCVio.Algorithms.Keccak` (`Reference/Common/Keccak.lean:1`), `CompPoly.Fields.BLS12_381.Basic` (`Spec/Assumptions/Pairing.lean:1`), `CompPoly.Fields.PrattCertificate` (`Spec/Assumptions/BasePrime.lean:1`). On upstream `main`, `VCVio/Algorithms/Keccak.lean` and `CompPoly/Fields/BLS12_381/Basic.lean` are served; **`ArkLib/Data/GroupTheory/PrimeOrder.lean` returns HTTP 404**: the file that defines `PrimeOrder` and `PrimeOrderWith` (51 lines at the pin; `PrimeOrderWith` is used by 103 files of `Midfall`) has been removed or moved, consistent with KZG's rewrite to additive notation. A bump therefore needs a local copy of that class (small) or the new location (not looked up). `PrattCertificate` was not checked.

Recommendation: **decide the pin before writing the compiled skeleton.** The choice is between (A) the pin, legacy layer, worked templates, more local proof (FS and KZG extraction from scratch); and (B) upstream `main` at a fixed commit, interaction layer, the four theorems above for free, no local template for a Plonk-style legacy assembly, and an API that is still moving. A half-day prototype settles it: bump the four revisions in a scratch copy, check that `Midfall` still builds, and try to state (i) one component in a `protocol` block with `rbrKnowledgeSoundness`, (ii) `verifyM` as an `NARG.Verifier`. Given the user's policy ("ArkLib notions, no sorry") and that the two hardest missing pieces at the pin are exactly what upstream has since proved, (B) looks better on paper; this judgement rests on second-hand reading of upstream and must be confirmed on source.

### 6.5 Things I could not verify

- Upstream theorem statements (6.3) are tool summaries; none was read as source or compiled. In particular I did not see whether the upstream Fiat-Shamir knowledge-soundness theorem names its extractor in its conclusion (a `…With` form) or uses an existential one; the measured variants and the duplex-sponge theorem are reported as named.
- Whether upstream tags a release at each toolchain change (the README says so) and whether the pin is such a tag: not checked.
- The GitHub web pages returned HTTP 429; issues #1310, #1410, #1267, #1409, #1368, #1352 and VCV-io #906 were not opened individually. Their status as given above comes from `ROADMAP.md` and `00-current-status.md` of `main` (#1310 group models and #1410 rewinding: in progress; #1409 legacy state-restoration definitions and #1368 legacy duplex-sponge skeleton: removed, per the pin's own status document quoted in 2.7).
- VCV-io `main`: only the commit list, the README and the `GroupModel` directory listing were read. The README does not mention group models or KZG.

<!-- END -->
