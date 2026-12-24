# 09 — Existing machine-checked formalisations to reuse or learn from

Status: COMPLETE (2026-12-24). Sections were written incrementally, so numbering is not strictly sequential: 0–5 first, then 5b–5f, 6–8, 4.1-bis, 5d-bis, 9–13, and the closing sections (a)–(d) at the end. Start with the closing sections.

Date of research: 2026-12-24. Every claim carries a URL. Where I could not verify something from a primary source, I say so explicitly ("NOT VERIFIED").

Conventions: "KS" = knowledge soundness; "AGM" = algebraic group model; "ROM" = random-oracle model; "RBR" = round-by-round; "SR" = state-restoration; "FS" = Fiat-Shamir.


---

## 0. Orientation: what the local project already pins

(Read-only observation of the local `formal/lake-manifest.json` and `formal/.lake/packages`, made so that "reusable" can be judged against what is actually on disk.)

| Dependency | Pinned rev | Date of pinned commit | Lean files at pin | Upstream `main` today |
|---|---|---|---|---|
| ArkLib | `608f550b` ("update ArkLib to Lean v4.36.0 (#1527)") | 2026-11-18 | 1,213 under `ArkLib/` | `22814e3b` on 2026-12-23, 2,168 `.lean` files, ~31 MB of Lean; still `leanprover/lean4:v4.36.0` |
| VCVio | `f1e63c78` | 2026-11-18 | 1,767 | pushed 2026-12-24; 2,540 `.lean` files, ~30 MB; `v4.36.0` |
| CompPoly | `afb9b136` | 2026-11-18 | 560 | pushed 2026-12-17; `main` is on `v4.37.0` |

Sources: <https://raw.githubusercontent.com/Verified-zkEVM/ArkLib/main/lean-toolchain>, <https://raw.githubusercontent.com/Verified-zkEVM/VCVio/main/lean-toolchain>, <https://raw.githubusercontent.com/Verified-zkEVM/CompPoly/main/lean-toolchain>, GitHub API `repos/Verified-zkEVM/ArkLib/commits` (fetched 2026-12-24).

**Decision-relevant consequence.** ArkLib moved a great deal in the five weeks after the pin, and `main` is still on the same Lean toolchain (v4.36.0). Several results that the four target theorems need exist only *after* the pin (details in section 1). A re-pin is therefore a real option, but ArkLib states that until its legacy layer is replaced it "makes no backward-compatibility guarantees" (<https://github.com/Verified-zkEVM/ArkLib/blob/main/ROADMAP.md>), and ArkLib `main` pins CompPoly `ab99722d`, VCVio `a67dc14a` and PolyFun `ecbda703` (its `lake-manifest.json`, fetched 2026-12-24), all different from the project's pins; see the practical notes under closing section (a).

---

## 1. ArkLib, VCVio, CompPoly (Lean 4; the project's own dependencies)

### 1.1 ArkLib (Verified-zkEVM/ArkLib)

- Repository: <https://github.com/Verified-zkEVM/ArkLib>. Licence Apache-2.0. Created 2024-12-18; 370 stars, 146 forks, 60 open issues; last push 2026-12-24 (GitHub API). Lean `v4.36.0`.
- Size on `main`: 2,168 `.lean` files (about 31 MB), of which the coding-theory library alone is 463 files (GitHub tree API, fetched 2026-12-24).
- Policy: "No admitted proof may merge into `main`"; every result under "Complete" in the roadmap "depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`)" and there is an axiom regression gate (<https://github.com/Verified-zkEVM/ArkLib/blob/main/README.md>, <https://github.com/Verified-zkEVM/ArkLib/blob/main/ROADMAP.md>).
- Blueprint: <https://verified-zkevm.github.io/ArkLib/blueprint>. Lean use-case page: <https://lean-lang.org/use-cases/arklib>.
- Two layers: a *legacy layer* (`ArkLib/OracleReduction/`, fixed-shape `ProtocolSpec n`, round-indexed prover state machines) and an *interaction layer* (`ArkLib/Interactive/` on `main`; `ArkLib/Interaction/` at the pin) built on PolyFun's free-monad protocol trees. The project's stated priority is to delete the legacy layer. Why: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/design/legacy-layer-limitations.md>.

#### What is proved, component by component (from `ROADMAP.md` on `main`, 2026-12-23)

| Component | Result on `main` | At the project's pin (2026-11-18) |
|---|---|---|
| Sum-check | perfect completeness; RBR knowledge soundness with error `deg/|R|` per challenge; KS with the sum; interaction-layer versions incl. zero-check | legacy theorems present; interaction layer had completeness, soundness, RBR soundness |
| FRI, batched FRI | perfect and noisy completeness, soundness, RBR soundness, KS with a named straight-line extractor, extractor operation counts | same legacy theorems |
| Binary Basefold, ring switching, FRI-Binius | perfect completeness + KS (RBR to KS via a proved "guarded bridge") | present; unrolled FRI-Binius not yet |
| Spartan | interaction layer: `Spartan.spartan_perfectlyComplete`, `_rbrKnowledgeSoundness`, `_nonAdaptiveKnowledgeSoundness`, error `(4ℓ_m + 2ℓ_n + 1)/|R|` | legacy seven-stage reduction |
| **Plonk** | **unblinded polynomial IOP** of GWZC19 as one `protocol` block `Plonk.plonk`: `Plonk.plonk_completeness` (error `3N/|F|`), `Plonk.plonk_rbrKnowledgeSoundness`, `Plonk.plonk_nonAdaptiveSoundness`, `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWith` (error `(7N−3)/|F|`); executable prover, verifier, extractors | legacy: `Plonk.Assembly.oracleReduction_completeness` (`3n/|F|`), `Plonk.Assembly.oracleVerifier_knowledgeSoundnessWith` (`(7n−3)/|F|`) |
| **KZG** | correctness; evaluation binding ⇒ t-SDH; function binding ⇒ ARSDH; **AGM**: extractability and both binding games reduce to `(n,1)`-PairingDLog with additive `1/|F|`; **Type-3 generic group model** bounds | correctness; `KZG.CommitmentScheme.binding_reduces_to_tSdh`; `function_binding_reduces_to_arsdh`. No AGM theorem for KZG (only `ArkLib/AGM/Basic.lean`, "group representations for algebraic adversaries") |
| STIR | proximity gap and components only; protocol not formalised | same |
| WHIR | a `ProofSystem/Whir/` directory with 51 files exists on `main`, but the roadmap lists WHIR only under "Directions"; treat as in progress | absent |
| **Fiat–Shamir** | canonical (basic) transform with completeness **and soundness / knowledge-soundness transfer from state-restoration security**; duplex-sponge (CO25) completeness; interaction-layer duplex-sponge compiler with soundness adaptations of CO25 Thms 6.1/6.2 and a ZK theorem | "the basic transform and its completeness under fixed tables and a lazy random oracle"; no soundness theorem; "duplex-sponge variant … not yet formalized" |
| State-restoration | interaction layer: SR soundness and SR knowledge soundness on any protocol tree from RBR, bound `(Q + k)·error`; "No production protocol instantiates the state-restoration theorems yet" | SR KS for fixed-round public-coin protocols with `(Q + k)·error`; "No concrete protocol consumes the knowledge certificates yet" |
| BCS / commitment compilation | **not done**: only under "Directions" ("Turn oracle guarantees into commitment and opening obligations through the BCS transform …"); `OracleReduction/BCS/Basic.lean` is 2.8 kB | not done |
| Rewinding KS | in progress (issue #1410) | in progress |
| IVC folding | listed as a future direction only ("WHIR, zero knowledge, pairing-based systems, Twist/Shout, IVC folding …") | — |
| LogUp | **algebraic core only** (see below) | absent |

Sources: <https://github.com/Verified-zkEVM/ArkLib/blob/main/ROADMAP.md> (main), the same file in the local pinned checkout, and the GitHub tree API.

#### The four pieces most relevant to this project, read at source level

1. **Plonk PIOP** (`ArkLib/ProofSystem/Plonk/`, 19 files, ~190 kB; design record `docs/design/interaction-rebuild/D20-plonk.md`, 114 kB). Scope stated by the authors: "The record ports the unblinded point-evaluation polynomial IOP of PLONK, from GWZC19 … sections 5 to 8 … The commitment scheme, Fiat–Shamir and zero knowledge are out of scope." It is vanilla three-wire PLONK with `q_M,q_L,q_R,q_O,q_C` selectors: "with blinding, commitments, linearisation and the opening round removed. The verifier queries each oracle at the evaluation point". The protocol is five reusable stages: `attachWitness`, `copyFingerprint` (β,γ), generic `grandProduct` over a multiplicative subgroup, `powerBatch` (α), generic `zeroTest` over a certified finite domain. The seam table in D20 §2.2–2.3 is exactly the hybrid argument that the information-theoretic layer of target theorem (3) needs (bad event per challenge line; per-seam "soundness implication"). URL: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/design/interaction-rebuild/D20-plonk.md>.
   - Not covered and needed here: custom gates beyond the five selectors, lookups, the trash argument, linearisation, the multi-point opening, more than one permutation chunk / extended coset domain / halo2's "last rows" blinding layout (ArkLib normalises `Z(1)=1` with a plain cyclic domain).
   - Reusable generic stages on `main`: `ArkLib/ProofSystem/VanishingCheck/Univariate/{GrandProduct,ZeroTest,GeneratorBatch,Residual}.lean`, `ArkLib/ProofSystem/Batching/{Claims,Generator,Knowledge}.lean`, `ArkLib/Data/Polynomial/{PermutationFingerprint,PermutationFingerprintDegree,CyclicAccumulator,FiniteDomainQuotient}.lean`.
2. **KZG in the AGM** (`ArkLib/Commitments/Functional/KZG/AGM/`, 8 files; authors' header cites FKL18 and the KZG10 technical report). The algebraic adversary is VCVio's `GroupModel.Interaction.Adversary` over two source sorts (G₁, G₂); its outputs are `Explained` values carrying one coefficient vector per output group element, and algebraicity is a predicate `IsAlgebraic` defined by recursion on the oracle-computation tree ("Every outgoing message is explained using only group inputs already received on that path"). Headline: `KZG.AGM.extract_le_pairingDLog`:
   `Pr[extractExperiment …] ≤ Pr[PairingDLog.experiment g₁ g₂ (reduction …)] + 1/|F|`, with hypotheses `e g₁ g₂ ≠ 0` and a complete root finder `roots : CPolynomial F → List F`. `evalBinding_le_pairingDLog` and `functionBinding_le_pairingDLog` follow. URLs: <https://github.com/Verified-zkEVM/ArkLib/blob/main/ArkLib/Commitments/Functional/KZG/AGM/Security.lean>, <https://github.com/Verified-zkEVM/ArkLib/blob/main/ArkLib/Commitments/Functional/KZG/AGM/Adversary.lean>, <https://github.com/Verified-zkEVM/VCVio/blob/main/VCVio/CryptoFoundations/GroupModel/Interaction.lean>.
   - What this is: single-polynomial, single- or multi-claim extractability of *one commitment* (the extractor "reads the commitment's coefficients"; the experiment wins if an accepted opening disagrees with the explained polynomial).
   - What it is not: a batched multi-point opening (SHPLONK/GWC-style with several commitments, several points and random linear combinations), nor a compiler from a PIOP to an argument. Those are absent from the tree (no file matching `Shplonk`, `MultiOpen`, `Lineari`, `Gemini`).
   - The VCVio header is explicit about a modelling caveat: "The plain-data/group distinction is syntactic. Games must not hide unlisted group inputs in plain data, closures, or auxiliary advice. Neither that semantic independence condition nor computational efficiency is enforced here."
3. **Fiat–Shamir** (`ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Security/Soundness.lean`). `canonicalFiatShamir_soundness` is stated as "[CO25, Theorem 3.18] Single-salt FS soundness from IP SR-soundness. If `V` has state-restoration soundness … with error ε, then `Verifier.compileFiatShamir V` has adaptive NARG soundness in the ROM with error ε", "Adapted from [ChiesaYogev2024, Theorem 14.3.1]"; `canonicalFiatShamir_knowledgeSoundness_of_fixedExtractor` is "Adapted from the straightline case of [ChiesaYogev2024, Theorem 14.4.1]". URL: <https://github.com/Verified-zkEVM/ArkLib/blob/main/ArkLib/OracleReduction/NARG/FiatShamir/Canonical/Security/Soundness.lean>. Wiki: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/wiki/fiat-shamir.md>.
   - The "canonical" transform derives each verifier message from a random oracle keyed by `(statement, salt, prover messages so far)`. **This is not a hash chain.** The project's Keccak transcript is a hash-chain FS. ArkLib's compiler design note says "Hash-chain and basic variants both provided; hash-chain needs backtracking transducers", but that sentence is a design intention: there is no `HashChain` file in ArkLib's tree on `main` (tree API search), only a duplex-sponge "backtrack" development (`ArkLib/Security/DuplexSponge/Backtrack.lean`, `ArkLib/Interactive/FiatShamir/DuplexSponge/Soundness/BacktrackChain.lean`). VCVio has a small `CryptoFoundations/HashChain/` (three files: first-merge extraction on addressed chains, antichains) which is a combinatorial lemma, not a transform.
   - The duplex-sponge transform is modelled with an ideal permutation, which matches Keccak-as-sponge better than Keccak-as-random-oracle, but the construction is CO25's overwrite duplex with a codec; a `keccak256(prev ‖ data)` chain is neither of the two.
   - Byte serialisation: `NonInteractiveArgument/Serialization/*` proves round-trip, canonical acceptance, prefix-freeness and transports soundness to byte proofs — directly relevant to target theorem (1)/(3) where proofs are byte strings.
4. **LogUp** (`ArkLib/Data/Polynomial/LogDerivative.lean`, `ArkLib/ProofSystem/ConstraintSystem/LogUp.lean`; author Thomas Coratger; 2026). Proved: Haböck's Lemma 5 (`f ⊆ t ⇔ ∃ m, Σ_j 1/(X−f_j) = Σ_i m_i/(X−t_i)`) and Lemma 3 (permutation ⇔ equal log-derivative sums), in `RatFunc`, with the characteristic hypothesis made explicit (`NatCastNeZeroUpTo F f.maxCount`) and a proved counter-example without it. The file says: "This file is the algebra core of lookups by logarithmic derivatives (LogUp) [Hab22]. A LogUp protocol spec should build on it, not on a second proof." There is **no LogUp protocol** (no running-sum, selector, univariate protocol or soundness theorem) in ArkLib. URLs: <https://github.com/Verified-zkEVM/ArkLib/blob/main/ArkLib/Data/Polynomial/LogDerivative.lean>, <https://github.com/Verified-zkEVM/ArkLib/blob/main/ArkLib/ProofSystem/ConstraintSystem/LogUp.lean>.

Other directly reusable ArkLib mathematics: Schwartz–Zippel (`ArkLib/ToMathlib/MvPolynomial/SchwartzZippel.lean`, plus Mathlib's own, see section 7), `Data/Probability/*`, `OracleReduction/Security/Accumulation.lean` (error accumulation along an adaptive prover run, `Prover.prob_state_runToRound_le`; note that "Accumulation" here means *summing per-round errors*, not an accumulation scheme), `Security/BadEvents`.

### 1.2 VCVio (Verified-zkEVM/VCVio; originally dtumad/VCV-io, Devon Tuma)

- Repository: <https://github.com/Verified-zkEVM/VCVio>. Apache-2.0. Created 2024-03-11; 199 stars; last push 2026-12-24. Lean `v4.36.0`. 2,540 `.lean` files on `main` (~30 MB) including lattice crypto, SLH-DSA and quantum sub-libraries.
- Papers: "Formally Verified Cryptographic Proofs in Lean 4" / VCV-io, ePrint 2024/1819 (<https://eprint.iacr.org/2024/1819>); a 2026 paper by Tuma, Dao, Waters, Hicks et al., ePrint 2026/899 (<https://eprint.iacr.org/2026/899>) — I could not fetch the ePrint page (HTTP 403), so the following is from a search-result summary only: it reports that the Bellare–Neven forking lemma is mechanised "without the rewindability axioms used in the recent EasyCrypt formalization by Firsov and Janků". NOT VERIFIED against the paper text.
- Core: `OracleComp spec α` (free monad over an oracle signature), `ProbComp`, `evalDist`, `Pr{…}[…]` notation, `simulateQ` for oracle implementations (lazy random oracles, logging, caching), a pRHL-style relational program logic (README: <https://github.com/Verified-zkEVM/VCVio/blob/main/README.md>).
- Forking: `VCVio/CryptoFoundations/SeededFork.lean`, `ReplayFork.lean`, `CoordinateFork*` (10 files), `FiatShamir/Sigma/Fork.lean` (70 kB), `Rewinding/` (27 files, ~440 kB). Docs: <https://verified-zkevm.github.io/ArkLib/docs/VCVio/CryptoFoundations/Fork.html>.
- Fiat–Shamir for Σ-protocols and for identification-with-abort (`FiatShamir/Sigma/*`, `FiatShamir/WithAbort/*`), Fischlin transform, Schnorr (`VCVio/Schemes/Schnorr`), BLS (`VCVio/Schemes/BLS`, 40 files).
- **Group models** (`VCVio/CryptoFoundations/GroupModel/`, 69 files, ~640 kB on `main`): AGM as "algebraic interaction with separately tracked group sorts" (`Interaction.lean`, author Kobi Gurkan, zkSecurity, 2026, citing FKL18 §2.1), translations between explained/algebraic and generic adversaries (`OfExplained`, `ToExplained`), generic-group hardness of DLog, CDH variants, **SDH** (`GenericSDH.lean`), uber-assumptions (`GenericUber*.lean`), pairing variants, a `MasterBound`. At the project's pin a 30-file version of this directory already exists (local checkout).
- `VCVio/CryptoFoundations/RoundByRound.lean`: round-indexed event games and the *extensional* clauses of generalised RBR knowledge (BGTZ, ePrint 2023/1256, Def. 3.12). The header warns: "It is therefore the soundness-strength/existence content of Definition 3.12, **not** the paper's full computational round-by-round knowledge claim; it carries no security parameter, encoding, runtime bound, or polynomial-time predicate on the extractor." URL: <https://github.com/Verified-zkEVM/VCVio/blob/main/VCVio/CryptoFoundations/RoundByRound.lean>.
- Merkle trees with extractability (77 files), relevant only as a template for "commitment backend as a game record".
- `Interop/Aeneas`: "verifies Rust code extracted by hax and Aeneas" — a precedent inside the same ecosystem for target theorem (1) style refinement (README).

### 1.3 CompPoly (Verified-zkEVM/CompPoly)

- Repository: <https://github.com/Verified-zkEVM/CompPoly>. Apache-2.0. Created 2025-10-22 by merging NethermindEth/CompPoly with ArkLib content; 51 stars; last push 2026-12-17; `main` on Lean `v4.37.0` (the project's pin is the `v4.36.0` bump commit).
- Content: computable `CPolynomial R` (univariate) with a `RingEquiv` to Mathlib `Polynomial R`, `CMvPolynomial`, multilinear and bivariate types, Lagrange and barycentric interpolation, finite-field instances **including the BLS12-381 scalar field**, Montgomery arithmetic for primes up to 256 bits, NTT, Reed–Solomon decoders, a finite-field root finder used by ArkLib's KZG AGM reduction (README: <https://github.com/Verified-zkEVM/CompPoly/blob/main/README.md>).
- Reuse for this project: the bridge "executable polynomial ↔ Mathlib polynomial" is exactly what target theorem (1) needs wherever the executable verifier evaluates Lagrange bases, vanishing polynomials or linearisation polynomials.


---

## 2. Bailey & Miller: Groth16-family SNARKs in the AGM (Lean)

- Paper: Bolton Bailey, Andrew Miller, "Formalizing Soundness Proofs of Linear PCP SNARKs", USENIX Security 2024, pp. 1489–1506. <https://www.usenix.org/conference/usenixsecurity24/presentation/bailey>, PDF <https://www.usenix.org/system/files/usenixsecurity24-bailey.pdf>. Earlier ePrint version 2023/656 ("Formalizing Soundness Proofs of SNARKs", "Our codebase is written in the Lean 3 theorem proving language"): <https://eprint.iacr.org/2023/656>.
- Repository: <https://github.com/BoltonBailey/formal-snarks-project>. Apache-2.0. 64 stars, 269 commits. `lean-toolchain` on `master` is `leanprover/lean4:v4.33.0` (fetched 2026-12-24). The README says the project "didn't fully make the transition to Lean 4" when the ecosystem did, was later restored to a building state, and lists as next steps adding VCVio/ArkLib as dependencies and expressing the SNARKs in their AGM (partial work on a branch `arklib-models`).
- Covered SNARKs (six): GGPR, Pinocchio, Groth16, Baghery et al. (Groth16 for Type-III pairings), Lipmaa's simulation-extractable variant, Baby SNARK.

**How the AGM is modelled.** There are no groups, no pairings and no probability in the formal statement. A structure `AGMProofSystemInstantiation F` records: index types for the toxic-waste samples, SRS elements in G1/G2 *as multivariate polynomials in the toxic waste*, proof-element index types, and, for each verifier equality check, lists of pairings with field coefficients. An algebraic prover (`AGMProofSystemInstantiation.Prover`) is, by definition, a choice of field coefficients expressing each proof element as a linear combination of SRS elements. `verify` is the proposition that, for each check, the corresponding identity holds *as an identity of multivariate polynomials* in the toxic waste.

**How extraction is stated** (paper, Figure 3):

```lean
def AGMProofSystemInstantiation.soundness (F : Type) [Field F]
    (P : AGMProofSystemInstantiation F) (Wit : Type)
    (relation : P.Stmt → Wit → Prop) (extractor : P.Prover → Wit) : Prop :=
  ∀ stmt : P.Stmt, ∀ prover : P.Prover,
    P.verify prover stmt → relation stmt (extractor prover)
```

The extractor is a function of the prover's *coefficients* — in all six schemes "it is always a projection function".

**What is elided (their own words).** After stating Schwartz–Zippel informally: "We use this fact to do away with the 'except with negligible probability' clause, and simply directly check in our formalization that the polynomials are equal." Future work: "ironing out some of the details, (such as the Schwartz-Zippel lemma applications) that we currently elide." So the result is the *algebraic core* of an AGM knowledge-soundness proof, not a probabilistic game or a reduction to a q-type assumption. It also has no Fiat–Shamir, and the authors name PLONK-like systems as out of reach for that reason: "These 'Polynomial IOP' SNARKs use the Fiat-Shamir paradigm, which involves the random oracle model, so a formalization here would have to cover this idea."

**Automation.** A recursive custom tactic `integral_domain_tactic` ("only around 13 lines") that case-splits products equal to zero in an integral domain and simplifies, followed by Mathlib's `polyrith` (Gröbner bases through an external Sage call) for the remaining ideal-membership goals; coefficient extraction by rewriting with `MvPolynomial.optionEquivRight` to hide the unbounded-degree variable inside `Polynomial F`. They state a decidability theorem for "straightforward" linear-PCP SNARK schemes.

**Lessons they report.**
- Published soundness arguments were "misleading" in places (their §5); a typo in the Groth16 paper is noted.
- Type-I/II pairings need extra care (SRS elements identified across groups); their framework handles Type III natively.
- Performance: each proof script takes "at least several seconds"; Gröbner bases are only tractable because the scheme (not the circuit) fixes the problem size.

**Reuse for this project.** The code is not a dependency candidate (older toolchain, no probability). The *idea* transfers exactly to the KZG layer of target theorem (3): once the adversary is algebraic, every pairing check is a polynomial identity in the trapdoor, and the remaining work splits into (i) a Schwartz–Zippel / root-counting step, which Bailey–Miller skip and ArkLib's `KZG.AGM` does via a root finder and a reduction to PairingDLog, and (ii) pure ideal-membership algebra, for which `linear_combination`/`polyrith`-style automation is the right tool.


---

## 3. PLONK and PLONKish systems outside ArkLib

(Saved incrementally; entries marked "to deepen" may be extended further down.)

### 3.1 Nethermind: the ZKsync Era on-chain PLONK verifier in EasyCrypt

- Blog (Feb 2025): <https://www.nethermind.io/blog/who-verifies-the-zk-verifier-nethermind>; follow-up (Sep 2025): <https://www.nethermind.io/blog/we-verified-the-verifier-a-first-for-zero-knowledge-proof-systems>. Repository: <https://github.com/NethermindEth/zksync-verification>. Motivation paper: Firsov, Livshits, "The Ouroboros of ZK: Why Verifying the Verifier Unlocks Longer-Term ZK Innovation", ePrint 2024/768, <https://eprint.iacr.org/2024/768>.
- **What is proved:** only what they call *honesty*: "We have proven that the actual on-chain implementation of the ZKsync zk verifier in Yul is honest", i.e. the `verify()` entry point of the 1,710-line Yul verifier is equivalent to an abstract verifier written over field and group elements that has "eyeball equivalence" with the verifier of the PLONK and plookup papers. This is the analogue of this project's target theorem (1), and nothing more.
- **Refinement stack (three hops, composed by transitivity):** extracted Yul → *low-level* (machine words, memory, reverts; compiler temporaries removed) → *mid-level* (integers; memory replaced by arguments and results, revert becomes `None`, overflow side conditions discharged) → *high-level* (finite field and elliptic-curve group; modular division becomes field inversion).
- **Trusted / assumed:** a hand-written EasyCrypt model of the Yul subset used (validated by "eyeball" comparison with the Yellow Paper and a few sanity lemmas, since "EasyCrypt has no formal semantics"); direct models of the precompiles `modexp`, `ecAdd`, `ecMul`, `ecPairing`; the Solidity-to-EasyCrypt transpiler (from the ZKsync compiler front end); no gas, partial correctness only; EasyCrypt itself and its SMT back ends (EasyCrypt is not foundational).
- **Not proved:** soundness, knowledge soundness, completeness, zero knowledge. They state that a pen-and-paper proof exists only "for a slightly simpler verifier".
- **Effort:** "roughly 2.5 months", including learning EasyCrypt and building the Yul model.
- **Their stated next step** is to move to Lean ("a verification infrastructure in the Lean proof assistant"; a grant proposal to embed pRHL in Lean).
- **Reuse:** the three-hop layering (machine → integers → algebra) is the blueprint for target theorem (1). No code reuse (EasyCrypt).

### 3.2 ArkLib Plonk (Lean 4) — see section 1.1

The only machine-checked knowledge-soundness result for a PLONK polynomial IOP that I found: `Plonk.plonk_rbrKnowledgeSoundness` / `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWith` with error `(7N−3)/|F|`, information-theoretic, unblinded, no commitments, no Fiat–Shamir. <https://github.com/Verified-zkEVM/ArkLib/blob/main/ROADMAP.md>.

### 3.3 "Verified PlonKup" (Lean 4, independent, small)

- <https://github.com/Tongji708A/verified-plonkup> (Hao Xu, Tongji University). Lean 4.31.0 + Mathlib; MIT; 24 declarations in 4 modules; one commit; 0 stars; self-described as "Simplified model; not a full verification of the paper's theorems". Algebraic invariants of PlonKup (ePrint 2022/086): lookup-gate compression, the `(1+β)` sorted-difference algebra, merged PLONK/plookup grand products.
- Reported findings (by the repository's README, not independently checked by me): (i) with gating `f_i := q_K · query_i`, disabled rows emit `0`, so unless `(0,0,0) ∈ T` honest proofs fail (they propose "dummy-clamped" gating); (ii) multiplying the permutation and lookup grand products into one accumulator without an independent separation challenge allows cross-cancellation (`Π_perm = c`, `Π_lookup = c⁻¹`).
- Reuse: none as code; (ii) is a useful *check-list item* for this project's argument that separate arguments (permutation, LogUp, trash) are batched with an independent challenge.

### 3.4 Circuit-level (not proof-system-level) Lean/Rocq work on PLONKish systems

These verify that *constraints* imply a specification, and **assume** the proof system is sound; they do not help with theorems (2)–(4) but matter for how "soundness" is phrased downstream.

- **CertiPlonk** (Nethermind; Lean 4): extracts Plonky3 AIR constraints and bus interactions by symbolic evaluation and proves them against a spec. <https://www.nethermind.io/blog/formally-verifying-zero-knowledge-circuits-introducing-certiplonk>, <https://github.com/NethermindEth/CertiPlonk>, follow-up <https://www.nethermind.io/blog/from-certiplonk-to-zkvms-shared-methodologies-for-verifying-risc-v-conformance>.
- **clean** (zkSecurity, now under Verified-zkEVM; Lean 4): an embedded DSL where each `FormalCircuit` carries soundness and completeness proofs; targets AIR, PLONK, R1CS. Its roadmap lists "prove lookup protocols end to end" as an open, optional item. <https://blog.zksecurity.xyz/posts/clean/>, <https://reservoir.lean-lang.org/@Verified-zkEVM/Clean>, <https://blog.zksecurity.xyz/posts/clean-verified-zkvms/>.
- **zkLean** (Galois; Lean 4 DSL for ZK statements, Hoare triples via `Std.Do`): <https://www.galois.com/articles/zklean-a-dsl-for-zk-statement-verification>.
- **zkWasm circuit soundness** (CertiK, Columbia, Yale; Rocq; ACM CCS 2026): "We prove circuit-soundness for zkWasm … we use a hand-translated shallow embedding into Rocq, and this approach is also applicable to other zk-applications written using Halo2 or other PLONKish systems … we uncovered three critical bugs". The Halo2 proof system itself is assumed. <https://www.cs.columbia.edu/~rgu/publications/ccs26-sjoberg.pdf>.
- **Formal Land "Garden"** (Rocq): circuit verification framework; largest example is Plonky3's Keccak, with constraints translated by hand. <https://github.com/formal-land/garden>.
- **StarkWare S-two AIR** (Lean 4; Avigad et al., arXiv 2606.04311): soundness of the Cairo AIR encoding; includes a **LogUp** development (section 12.1 below). <https://arxiv.org/abs/2606.04311>, repository <https://github.com/starkware-libs/formal-proofs>.
- **Rust-to-Lean pipeline** (Klaus, Conejero, Tolmach; arXiv 2605.30106; AIMACS@CAV 2026): Charon+Aeneas or hax extraction of Plonky3 (FRI folding, Mersenne31/KoalaBear arithmetic, Horner evaluation) and RISC Zero (Merkle inclusion) code, proved against ArkLib/CompPoly specifications; reports "Lean 4 toolchain drift and Aeneas/Hax extraction limits" as the main obstacles. <https://arxiv.org/abs/2605.30106>. This is the closest precedent for *refining executable verifier-side Rust code to ArkLib-level mathematics*.

---

## 4. KZG formalisations

### 4.1 Rothmann: KZG and batched KZG in Isabelle/CryptHOL, with an AGM

- AFP entry "Polynomial Commitment Schemes" (Tobias Rothmann, 2026-07-13; BSD licence): <https://www.isa-afp.org/entries/Polynomial_Commitment_Schemes.html>. Releases for Isabelle2025-2 and Isabelle2026. Depends on CryptHOL, `Sigma_Commit_Crypto`, Berlekamp–Zassenhaus, Polynomial_Interpolation. 21 theories: `Pairing`, `Primitives`, `Restrictive_Comp`, `Algebraic_Group_Model`, `CryptHOL_ext`; `DL_assumption`, `tDL_assumption`, `tSDH_assumption`, `tBSDH_assumption`; `Polynomial_Commitment_Schemes`; `KZG_def`, `KZG_correct`, `KZG_poly_bind`, `KZG_eval_bind`, `KZG_knowledge_sound`, `KZG_hiding`; `BatchKZG_def`, `BatchKZG_correct`, `BatchKZG_poly_bind`, `BatchKZG_eval_bind`, `BatchKZG_knowledge_sound`.
- Paper: "On the Formal Verification of Polynomial Commitments: two KZG constructions and the Algebraic Group Model", ePrint 2026/1490, ESORICS 2026: <https://eprint.iacr.org/2026/1490>. Abstract claims: "the first formalization of polynomial commitment schemes, the first formalization of the AGM, and the first formal verification of the security proofs for any concrete polynomial commitment scheme"; the AGM is formalised "using a novel constraint-programming-inspired approach"; proofs follow Shoup's sequence of games.
- Earlier workshop paper (Rothmann, Kreuzer, FCS 2024): <https://fcs-workshop.github.io/fcs2024/papers/FCS_Rothmann_Kreuzer.pdf>; older repository <https://github.com/tobias-rothmann/KZG-Polynomial-Commitment-Scheme>.
- **Caveats that matter here:** (i) it formalises *symmetric* pairings (the AFP abstract says "symmetric pairings"); BLS12-381 is Type 3; (ii) "batched KZG" is the KZG10 batch opening of **one polynomial at several points** (the `BatchKZG_*` theories), not the multi-polynomial multi-point SHPLONK/GWC opening used by halo2-style verifiers (VERIFIED later against the AFP proof outline, <https://isa-afp.org/browser_info/current/AFP/Polynomial_Commitment_Schemes/outline.pdf>, theory `BatchKZG_def`: "The batched version allows to verifiably open a commitment to a polynomial for up to max_deg points using only one witness. Note, that this batch version is different from the one mentioned in the Sonic and PLONK SNARKs, where multiple commitments can be batch opened for one point.").
- **Lesson reported (FCS paper):** the KZG10 hiding proof does not transfer to a game-based proof as written — "the original proof samples the indices i ∈ I uniformly at random whereas the hiding game requires I to be an arbitrary list"; they changed the reduction (arbitrary `I`, DL instance placed at a deterministically chosen `x ∉ I` instead of at 0).

### 4.2 Palak & Haines: KZG in EasyCrypt

- "Formalisation of the KZG polynomial commitment schemes in EasyCrypt", ESORICS 2025, ePrint 2025/1972: <https://eprint.iacr.org/2025/1972>. Proves correctness, polynomial binding, evaluation binding and hiding; the abstract says the formalisation "validates the current understanding of KZG's PCSs as secure while clarifying various issues in the original claims". No knowledge soundness / AGM claimed in the abstract.

### 4.3 ArkLib KZG (Lean 4) — see section 1.1

Correctness; evaluation binding ⇐ t-SDH; function binding ⇐ ARSDH; AGM extractability ⇐ `(n,1)`-PairingDLog + `1/|F|`; Type-3 generic-group bounds. Asymmetric (two source groups). <https://github.com/Verified-zkEVM/ArkLib/tree/main/ArkLib/Commitments/Functional/KZG>.

---

## 5. Fiat–Shamir, forking, random oracles (first entries; extended below)

- **VCVio (Lean 4)**: general forking lemma, FS for Σ-protocols, Schnorr EUF-CMA; ePrint 2024/1819 <https://eprint.iacr.org/2024/1819>; ePrint 2026/899 <https://eprint.iacr.org/2026/899> ("rewinding reduces to deterministic transcript replay without any internal adversary state"; "the Bellare–Neven forking lemma, mechanized without the rewindability axioms used in the recent EasyCrypt formalization by Firsov and Janků").
- **EasyCrypt forking lemma**: Firsov, Janků, "Forking Lemma in EasyCrypt", ePrint 2025/573 <https://eprint.iacr.org/2025/573> — Bellare–Neven general forking lemma, applied to Schnorr EUF-CMA.
- **EasyCrypt zero knowledge / rewinding**: Firsov, Unruh, "Zero-Knowledge in EasyCrypt", CSF 2023, ePrint 2022/926 <https://eprint.iacr.org/2022/926>; Schnorr in Jasmin connected to those proofs, ePrint 2023/752 <https://eprint.iacr.org/2023/752>.
- **ArkLib (Lean 4)**: multi-round FS: SR soundness ⇒ adaptive NARG soundness in the ROM (canonical FS), SR from RBR with `(Q+k)·ε` (interaction layer), duplex-sponge FS; section 1.1.
- **Isabelle/STARK** (Marmsoler, arXiv 2608.01965, v3 2026-11-26): a query-bounded soundness theorem for a concrete STARK-style protocol in Isabelle/HOL that connects "adaptive, randomized Fiat-Shamir transcript producers" to a staged adversary experiment, in "a classical, field-valued random-oracle model"; fixed statement, fixed parameters (192-bit field, trace length 1024, 640 queries, bound `2^-137` for ≤ `2^20` oracle calls); explicitly no knowledge extraction, no zero knowledge, and no claim about "a deployed bit-hash implementation". <https://arxiv.org/abs/2608.01965>.

### A cautionary tale to carry into section (d)

Oechsner, Pereira, Scholl, "Who Verifies the Verifiers? Lessons Learned From Formally Verified Line-Point Zero-Knowledge", IACR CiC 2025, ePrint 2025/1835 <https://eprint.iacr.org/2025/1835>: an EasyCrypt-verified LPZK implementation (CCS 2023, ePrint 2023/1322) "had critical security vulnerabilities": "the EasyCrypt soundness proof was incorrectly done, allowing an attack on the scheme that leads honest verifiers into accepting false statements", and the formalisation "inherited a deficient model of zero knowledge". The proof scripts checked; the *model and definitions* were wrong.


---

## 5b. leanVM `formal/` (Lean 4): the closest existing end-to-end precedent

**This is the single most instructive project for the shape of target theorems (1), (3) and (4), even though the proof system is hash-based (WHIR-style), not KZG.**

- Repository: <https://github.com/leanEthereum/leanVM> ("Minimal zkVM for Ethereum"), directory `formal/`. Apache-2.0. 240 stars; pushed 2026-12-23. `formal/lean-toolchain`: `leanprover/lean4:v4.36.0`. 5,748 `.lean` files, about 61 MB (GitHub tree API) — most of it generated or per-function proof files (`formal/Proofs/lean_vm` 2,514 files, `formal/Proofs/lean_vm_asm` 1,897 files).
- Self-description (`formal/README.md`, <https://github.com/leanEthereum/leanVM/blob/main/formal/README.md>): "Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover … makes a proof the verifier accepts." Checked with "no sorry, axioms Lean's three".
- Layout: `Spec/` ("what you need to reimplement leanVM"), `Security/` ("what you read to be convinced it is secure", headline file `Security/Theorems.lean`), `Bridge/` ("what is proved of the machine code rustc compiles for the signature verifiers and the leanVM verifier"), `Proofs/`.
- **The statement packages do not depend on Mathlib, ArkLib or VCVio**: `formal/Security/lake-manifest.json` lists only the local `Spec` package, and `Security/Probability.lean` defines its own free monad of queries, a lazily sampled random permutation and probabilities "in Lean alone … in `Rat`". (I did not inspect what the `Proofs/` projects import; NOT VERIFIED.) The design choice is deliberate: the *statement* a reader must trust is self-contained and small.

**The knowledge-soundness statement** (`formal/Security/LeanVmSoundness.lean`, <https://github.com/leanEthereum/leanVM/blob/main/formal/Security/LeanVmSoundness.lean>):

- Adversary: `RandomPermutationAdversary := Rpm.Comp (ProgramAndInput × Proof)` — a computation with coins, `π` and `π⁻¹` that *adaptively* outputs the statement and the proof.
- Experiment: run the adversary while recording every query, then run the **actual verifier** `leanVmVerifier Rpm.queryPermutation program input proof` over the same lazily sampled permutation.
- Extractor: `StraightLineExtractor := (program) → PublicInput → Rpm.Log → Proof → Option (Execution program)` — "It reads nothing else: it neither queries π nor runs the adversary again."
- Break event: verifier accepts and the extractor does not output a valid execution.
- Theorem shape:
  `∀ adversary Q, adversary.QueryCostAtMost Rpm.permutationCallCost Q → Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment adversary)) (BreaksKnowledgeSoundness extractor) ≤ knowledgeSoundnessBound Q`
  with the concrete bound `(Q + 2^14)/2^128 + (Q + 2^14)^2/2^255`.
- The extractor is not an arbitrary function: `Security.Theorems` states KS "for the extractor a cost-machine program computes" (`CostMachine.lean`), which addresses the standard vacuity objection to existential/unbounded extractors.
- The soundness statements are mechanically checked not to mention the honest prover ("its soundness statements depend on no honest prover … which `statement-scan.py` checks") — the same discipline as this project's "prover-free" requirement.

**What it says about recursion** (`formal/LIMITATIONS.md`, <https://github.com/leanEthereum/leanVM/blob/main/formal/LIMITATIONS.md>), quoted because it is exactly the gap behind target theorem (4):

> "1. Keccak-f[1600] behaves like a random permutation. … 2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem."

The one-step statement (`Security/GuestSoundness.lean`) is a knowledge-soundness statement for the guest program: a valid execution decodes to a node statement and witness satisfying `NodeRelation` — "its signatures, its DA digest, its children's proofs, and its deferred claim, the batching of its children's" — together with `BatchingSound` and `StatementDigestBinds` ("up to a Keccak-256 collision"). So the pattern "children's checks are *deferred* and *batched* into one claim that the outermost verifier must discharge" is formalised there for one level.

**What it says about implementation refinement**: "The Rust verifier and prover are tested against the Lean, not proved equal to it." The machine-code proofs (`Bridge/`) cover the pinned x86-64/AArch64 builds of the verifiers "given a prepared program and the required memory regions" and list their trusted base in `TCB.md` files (instruction semantics, assembler, linker, loader).

**Reuse.** Not as a dependency (own probability model, different proof system). As a blueprint: (i) the split `Spec` / `Security` / `Proofs` with a one-screen `Theorems` structure; (ii) the experiment-with-recorded-queries formulation and straight-line extractor signature; (iii) a `LIMITATIONS.md` that states the ideal-model heuristic and the recursion assumption as the two key assumptions; (iv) the tooling: axiom-footprint, statement scan for prover-freeness, kernel replay.

A related tracking issue shows the intended proof route for the Fiat–Shamir layer of that system: "Prove Fiat-Shamir soundness from round-by-round soundness in the random permutation model", with target bound `(Q + Q_V) · max_i ε_i·2^(-b_i) + 5(Q + Q_V)²·2^(-256)`, using VCVio's `OracleComp` (<https://github.com/ethereum/EthLib/issues/2768>, opened 2026-11-18, closed 2026-12-04 as moved to the leanVM repository).


---

## 5c. EthLib (ethereum/EthLib, Lean 4): concrete BLS12-381, Keccak, KZG batch binding in AGM+ROM, EVM precompiles

**A second major find, and the most directly reusable one after ArkLib/VCVio, because it is on the same toolchain and nearly the same dependency pins as this project.**

- Repository: <https://github.com/ethereum/EthLib> — "Formally verified Ethereum primitives, written in Lean." Licence **CC0-1.0**. Created 2024-08-26; 150 stars; pushed 2026-12-24. `lean-toolchain`: `leanprover/lean4:v4.36.0`. 2,703+ `.lean` files (the GitHub tree listing was truncated, so this is a lower bound), ≥ 54 MB of Lean.
- Dependencies (`lake-manifest.json` on `master`): VCVio `de1c84d6a9`, Mathlib `fc4f59e577` (tag v4.36.0 — **the same Mathlib revision this project pins**), PolyFun, QuantumFoundations, cslib `22b39634cb` (v4.36.0, also the same as this project). VCVio is at a newer commit than this project's pin.
- Trust statement: `SOUNDNESS.md` (1.7 MB) "says what a user trusts" and lists the main theorems; it has explicit sections "A1. A wrong definition", "A2. Hypotheses inside theorems", "A4. Idealisations", "B. does the code that runs match the definitions?", "C. is the proof itself sound?". <https://github.com/ethereum/EthLib/blob/master/SOUNDNESS.md>. Statement browser: <https://ethereum.github.io/EthLib/>.

What is proved that this project could use (all quotes from `SOUNDNESS.md`):

1. **BLS12-381 pairing, concretely.** "`pairingBilinear` (`Proofs/Bls/PairingAte.lean`) proves that the pairing is bilinear on the multiples of the generators: `e(a g_1, b g_2) = e(g_1, g_2)^(a b)` for all `a` and `b` in `Fr`." "`orderOf_pairing_generators` … proves that the pairing of the two generators has order `r`, so it is not 1; the kernel evaluates that pairing." The consequences needed by verifiers are packaged as one structure `PairingLaws`, proved by `pairingLaws`; "`TargetGroup.ofPairingLaws` … builds a model of the target group from the proved law." Also `G1.card_point` (`#E(Fp) = h · r`), subgroup checks, and that 7 generates `Fr^×`.
   - Consequence: the hypothesis `e g₁ g₂ ≠ 0` and bilinearity that ArkLib's `KZG.AGM.extract_le_pairingDLog` takes as assumptions can be *discharged* for the real curve, if one ever wants a concrete instantiation rather than an abstract pairing.
2. **EIP-2537 precompiles (the BLS12-381 precompiles an on-chain verifier calls).** Encoding round trips and uniqueness, "`bls12Pairing_eq_one_iff` proves that the output is the word 1 exactly when `sum_i a_i * b_i = 0`, that is, when the product of the pairings is 1", MSM semantics ("Each scalar `m_i` is the integer of its 32 bytes, not reduced modulo the subgroup order"), and the caveat "Neither [ADD] precompile checks that its inputs lie in the subgroup, as EIP-2537 specifies." Also a MODEXP section and EVM instruction semantics.
   - Consequence for target theorem (1): a ready-made, *proved* specification of the precompile boundary, where Nethermind's EasyCrypt proof had to *assume* hand-written precompile models.
3. **Keccak-256.** "`keccak256_eq` … prove[s] that Keccak-256 and Keccak-512 equal the model on every message" where "the model is one reading of FIPS 202 Algorithms 1 to 9"; `keccakF_bijective`; `pad_injective`. Security: collision and preimage bounds "in the random permutation model only", and — importantly — **indifferentiability of Keccak-256 from a random oracle**: "`keccak256Indifferentiable` (`Proofs/Hash/Keccak/SpongeTight.lean`) proves it with the closed form, with no hypothesis beyond the uniform permutation", after Bertoni–Daemen–Peeters–Van Assche, "without its bounds on running times"; "`Indifferentiable.prEvent_le_add` applies indifferentiability to a computation that calls only the hash, at a cost of at most `N`."
   - Consequence for target theorem (3): this is the missing bridge between "transcript hash = random oracle" (the model in which a Fiat–Shamir theorem is naturally stated) and "Keccak-f[1600] = random permutation". It lets the ROM assumption be replaced by the weaker random-permutation idealisation with an explicit additive term. Caveat: the transfer lemma is stated for computations that call *only the hash*; a hash-chain transcript satisfies that, but I did not check the lemma's exact side conditions (NOT VERIFIED).
4. **KZG (EIP-4844 blobs and PeerDAS cells) — batch verification with a hashed challenge, in the AGM + ROM.**
   - Deterministic core: "`verifyKzgProofBatch_ok_iff_root` (`Proofs/Kzg/BatchBinding.lean`) states when the batch check of openings accepts, as an equivalence. For a well-formed setup, its verdict is true exactly when its challenge `r` is a root of `P(X) = sum_i X^i (c_i - y_i - w_i (τ - z_i))`." Then "`verifyBlobKzgProofBatch_valid_or_root` … splits an accepted batch into two cases. Every entry satisfies `c_i - y_i = w_i (τ - z_i)` …, or the batch challenge is a root of a nonzero error polynomial."
   - Probabilistic/AGM layer: "`blobBindingAdvantage_le` (`Proofs/Kzg/BlobBindingAdvantage.lean`) … The game samples the setup secret uniformly in `Fr` and gives the algebraic adversary only the public setup powers. … With at most `qBlob` individual challenge queries and `qBatch` batch challenge queries by the adversary, the bound is `(qBlob + n) 4095 / r + (qBatch + 1) (n - 1) / r` plus the success probability of `setupSecretReduction`." "`blobBindingAdvantage_le_bsdh` … replaces the secret-recovery term by the advantage of one reduction against BSDH, Definition 1 of Wagner and Zapico, ePrint 2025/1683."
   - Their own caveats: "This reading is the algebraic group model, an assumption"; "nothing restricts how the adversary computes its representations"; "Root search is noncomputable in the model; no theorem proves the reduction's running time"; "It is not computational binding"; "No theorem covers the code that runs, the C boundary, or timing."
   - Consequence: this is **the existing Lean template for the "batched opening with Fiat–Shamir-derived batching challenge" step** — `accept ⇔ challenge is a root of an explicit error polynomial`, then `valid-or-root`, then a ROM query-counting bound, then a reduction of the residual event to a q-type assumption. The scheme differs (single evaluation point per polynomial, EIP-4844 hashing), so the statements are a blueprint, not a drop-in.
5. **Multiproof batching lemma**: "`multiproof_batching` (`Proofs/Kzg/MultiproofBatching.lean`) proves Lemma 2 of 2025/1683, the multiproof batching lemma, over any field" and ARSDH / BSDH definitions (`Proofs/Kzg/Arsdh.lean`).


---

## 5d. cslib-frontier (Lean 4): broad, recent, agent-written; PLONK PIOP, "known-polynomial" KZG compilation, LogUp core, AGM→q-SDH, Nova folding, multi-round Fiat–Shamir

- Repository: <https://github.com/cslib-community/cslib-frontier> — "A frontier formalization of all of theoretical computer science built atop CSLib." Apache-2.0. Created 2026-10-15; 107 stars, 85 forks; pushed 2026-12-24; repository size ≈ 660 MB. `lean-toolchain` on `main`: `leanprover/lean4:v4.38.0-rc2` (so **not** on this project's toolchain; the README advertises per-toolchain tags such as `v4.37.0`). Contribution model is explicitly AI-agent oriented (README, "Working with an AI coding agent?").
- Module docstrings are unusually candid about scope; several say "primary-source PDF was not inspected locally for theorem or section locators" and "no … `register_result` entry [is] claimed". Treat as a source of *statements and proof ideas to re-derive*, not as audited results.

Relevant modules (all under `CslibFrontier/Crypto/`; quotes from module docstrings fetched 2026-12-24):

| Module | What it states it proves | What it states it does not |
|---|---|---|
| `Protocols/Plonk/PIOP.lean` (38 kB) | 3-wire PLONK arithmetisation; `plonk_copySat_iff_permPoly_eq`; `plonkPIOP_complete`; `plonkPIOP_sound_le`: "Schwartz–Zippel soundness bound `(7 * n + 2) / |F|` for any adaptive prover strategies `Z_strat β γ` … and `t_strat β γ α` … against fixed degree-`≤ n − 1` witness polynomials `(a, b, c)` failing `PlonkSat`" | commitments, Fiat–Shamir, blinding, public-input separation |
| `Protocols/Plonk/KZG.lean` (34 kB) | KZG-compiled PLONK verifier (13 polynomials opened at ζ by a random linear combination, `Z` at ωζ); `plonkKZG_complete`; a trichotomy `plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl`; `plonkKZG_escape_prob_le` with bound `(7n + 3)/q` | "algebraic step toward KZG-compiled PLONK soundness (not full PLONK knowledge soundness or computational q-SDH soundness)"; works "in the known-polynomial commitment model (assuming the prover's commitments equal `kzgCommit srs` of known degree-≤ tSrs polynomials); algebraic group model (AGM) knowledge soundness, computational t-SDH / q-SDH strict-PPT reductions, Fiat–Shamir / random-oracle compilation, and zero-knowledge blinding are outside the model" |
| `Protocols/LogUp.lean` (+ `LogUp/BatchedAndSubtable.lean`, 45 kB) | Bayer–Groth grand-product multiset check with bound `max |a| |b| / |F|`; LogUp identity in `RatFunc F`; `logUp_sound_zmod` ("under `f.length < q` and `∀ j, m j < q`"); `toOuterMeasure_logUp_eval_eq_le`: a uniformly random pole-avoiding `β` falsely accepts with probability at most `((f.toFinset ∪ t.toFinset).card − 1)/q` | "Polynomial commitment schemes, IOP compilation, sumcheck … and zero-knowledge blinding are out of scope"; no running-sum / selector protocol |
| `Protocols/KZG.lean` | algebraic KZG over a pairing family: completeness, homomorphism, single-point equivocation ⇒ `(τ − z)⁻¹·g₀`, multi-point (one polynomial, a set of points) completeness and an "equivocation relation" | "no computational t-SDH … hardness reduction claims … or trapdoor-free batch-equivocation extraction claims" |
| `Models/AGM.lean` (62 kB) | representation predicates; `agmSRSPolyRelToQSDH` — "adaptive SRS polynomial-relation game and uniform strict-PPT reduction to `BonehBoyenSig.qsdhGame`", with explicit `IsPPT` certificates on bit-string encodings | labelled "original modular formalization", FKL18 "not locally inspected" |
| `Protocols/NovaFolding.lean` | Nova folding for committed relaxed R1CS: `nova_fold_complete`; deterministic 3-challenge extraction returning "either valid witnesses or an explicit nontrivial `DLRelation`"; iterated N-step accumulator-folding **completeness** | "does **not** formalize state-transition chaining `z_{i+1} = F(z_i)`, recursive verifier arithmetization, cycle-of-curves instantiation, IVC knowledge soundness, Fiat–Shamir ROM compilation" |
| `Protocols/FiatShamir/MultiRound.lean` (103 kB), merged 2026-12-19 (PR #18307, <https://github.com/cslib-community/cslib-frontier/pull/18307>) | `stateRestorationSound_of_roundByRound`, `roundByRoundSound_of_treeSpecialSoundness`, `fsSoundnessGame_le_of_stateRestoration` with bound `ε_sr(Q + k) + C(Q + k, 2)/|Chal|`; a **weak-vs-strong Fiat–Shamir** pair: `weakFiatShamir_missingStatement_advantage_one` and `strongFiatShamir_prevents_missingStatement_attack`; byte framing with `encodeOp_prefix_free`, `encodeTranscriptFrame_injective` | PR review notes: `StateRestorationSound` "is an adaptive plain-IP specialization, not IOP Definition 23.2.2 verbatim"; citation locators "not verified" |

Also present (not inspected): `Protocols/Plookup`, `Protocols/Groth16.lean`, `Protocols/BCS`, `Protocols/BatchVerify`, `Protocols/BulletproofIPA`, `Protocols/TreeSpecialSound`, `Protocols/PolynomialIOP`, `Protocols/PolynomialCommitment`, `Models/GGM.lean`, `Models/Indifferentiability.lean`.

**Why it matters here.** (i) It shows the exact intermediate lemma shapes for a KZG-compiled PLONK verifier ("accept ⇒ PIOP check holds ∨ extract a shifted-trapdoor witness ∨ batching collision"), which is the right trichotomy for the linearised/batched opening in this project. (ii) Its weak-Fiat–Shamir theorem is a ready model for a *negative* sanity theorem ("if the statement / verifying key were not absorbed into the transcript, soundness advantage is 1"), which is a cheap guard against a vacuous or mis-scoped transcript model. (iii) The byte-framing injectivity lemmas are what a Keccak hash-chain transcript model needs so that "distinct transcripts ⇒ distinct hash inputs".


---

## 5e. Lessons recorded inside ArkLib's own design notes (raw notes; consolidated in section (d) at the end)

- **Unbounded-extractor knowledge soundness is (almost) just soundness.** "For any relation, classical choice defines a pure optional selector `chooseWitness x` which returns a valid witness whenever one exists and `none` otherwise." ArkLib proves the collapse: "`Verifier.knowledgeSoundness_iff_relationSoundness` … already proves the exact equivalence with `Verifier.relationSoundness` for the current game". "The existential `knowledgeSoundness` and its typeclass `IsKnowledgeSound` impose no computational restriction. Naming the extractor preserves the connection to a separate cost proof; it does not itself prove efficiency." Their repair: state KS *for a named extractor* (`knowledgeSoundnessWith`) and attach a measured program and instruction budget (`knowledgeSoundnessWithResources`). Source: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/design/03a-extractor-efficiency.md>.
- The same note: legacy round-by-round *knowledge* soundness "coincides with round-by-round soundness of the induced languages when input-witness types are inhabited"; and "an efficient terminal extractor alone establishes neither round-by-round extraction nor security of a Fiat–Shamir compilation."
- **Probability mass can hide failure.** "An interpreter with missing probability mass would need the corresponding losslessness condition: otherwise extraction could hide part of the valid-output event by losing mass." (same file). Relevant whenever verifier or adversary computations live in `OptionT`/sub-distributions.
- **Sequential composition needs the right quantifier over oracle state.** In the legacy layer, "Sequential composition of soundness (`Verifier.append_soundness`) therefore needs a guarded first verifier and a second-stage bound that holds from every fixed oracle state. This premise cannot justify a second-stage bound that relies on the prover not knowing the sampled oracle state, for example a hidden trapdoor or an eagerly sampled random function." Source: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/design/legacy-layer-limitations.md>. This is exactly the situation of a KZG trapdoor sampled at setup and a PIOP composed after it.
- **Rejection vs. failure.** "A legacy verifier returns `OptionT`, whose `none` does not distinguish rejection from different reported faults." (same file).
- **A proximity test does not discharge an exact-codeword guarantee**; more generally "Every type-level guarantee on an ideal oracle slot (degree bound, codeword membership, well-formedness) must be explicitly discharged by the compilation of that slot" — for KZG this is the *degree bound*: the PIOP's oracles are typed as polynomials of degree `< d`, and the commitment layer must actually enforce that. Source: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/design/04-oracle-elimination-compiler.md>.
- **API churn is real.** The fixed-round state-restoration game the project's pin contains "were removed on December 12, 2026" and replaced by a tree game with different events and witness interface ("A matching bound does not make the tree theorem a specialization of the removed one"). Source: <https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/kb/audits/interaction-state-restoration-correspondence.md>.


---

## 6. Schwartz–Zippel, sum-check, FRI

### 6.1 Schwartz–Zippel

| Where | Statement | Notes |
|---|---|---|
| **Mathlib** `Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean` (present at this project's pinned Mathlib; checked in the local `.lake/packages/mathlib`) | `schwartz_zippel_sup_sum`, `schwartz_zippel_sum_degreeOf`, `schwartz_zippel_totalDegree : #{f ∈ piFinset fun _ ↦ S | eval f p = 0} / (#S ^ n : ℚ≥0) ≤ p.totalDegree / #S` for `p ≠ 0` over an integral domain | counting form over `Finset`, `MvPolynomial (Fin n) R`; no probability monad. Docs mirror: <https://nicolasrouquette.github.io/doc-verification-bridge/mathlib4/site/api/Mathlib/Algebra/MvPolynomial/SchwartzZippel.html> |
| **Mathlib** `Polynomial.card_roots'` (`Mathlib/Algebra/Polynomial/Roots.lean`) | `Multiset.card p.roots ≤ natDegree p` | the univariate case, which is all a univariate PIOP needs for each single challenge |
| **ArkLib** `ArkLib/ToMathlib/MvPolynomial/SchwartzZippel.lean` (present at the pin) | `card_filter_eval_eq_zero_le` | plus `ArkLib/ProofSystem/Component/RandomEvaluation.lean` with `prob_answer_eq_zero_le` and RBR knowledge-soundness of the "evaluate at a random point" reduction — i.e. Schwartz–Zippel already packaged as an oracle reduction with a probability statement |
| **ArkLib** `ArkLib/Data/Polynomial/PermutationFingerprint.lean` (present at the pin) | `invariant_iff_fingerprint_eq_zero`, `prob_fingerprint_eq_zero_le` | the algebraic and probabilistic core of the (β, γ) permutation argument, already in the pinned library |
| **Isabelle AFP** entry `Schwartz_Zippel` | multivariate, "under a uniform product distribution over a finite set S", bound total degree / |S|; with a bipartite perfect-matching application | <https://isa-afp.org/entries/Schwartz_Zippel.html> |
| Rocq/Coq | none found in my search (NOT VERIFIED that none exists) | |
| Bailey–Miller (Lean) | deliberately *not* used: soundness is stated at the level of polynomial identities (section 2) | |

Take-away: Schwartz–Zippel is not a gap. The work is in (i) phrasing each verifier check as "a fixed non-zero polynomial of degree ≤ d vanishes at a uniformly sampled point" with the *right dependency order* (the polynomial must be determined before the challenge), and (ii) summing the per-round bounds.

### 6.2 Sum-check

- ArkLib (section 1): sum-check as oracle reduction, completeness and RBR knowledge soundness.
- Isabelle/HOL: A. Garvía Bosshard, J. Bootle, C. Sprenger, "Formal Verification of the Sumcheck Protocol", CSF 2024, <https://arxiv.org/abs/2402.06093> — completeness and soundness, first for an abstract axiomatised structure, then instantiated to multivariate polynomials. Whether it formalises Schwartz–Zippel itself: NOT VERIFIED.
- cslib-frontier: `Cslib.Interactive.Sumcheck`, `Protocols/SpartanSumcheck.lean`, and `IP = PSPACE` (`Computability/Complexity/Classes/IP/Shamir.lean`) per its README, <https://github.com/cslib-community/cslib-frontier>.
- Not needed by this project (univariate PIOP), listed for completeness.

### 6.3 FRI / STARK-side

- ArkLib FRI, STIR, WHIR, Binius (section 1).
- Isabelle/STARK and leanVM (sections 5, 5b); S-two AIR in Lean 4 (section 3.4).
- RISC Zero: `risc0-lean4` is "an executable Lean 4 model of the RISC Zero zkVM … FRI verification, Merkle inclusion proofs, and receipt verification"; its authors say they are "still developing the meta-theory needed for formal soundness proofs" (as summarised from <https://reservoir.lean-lang.org/@risc0/risc0-lean4>; I did not open the repository — treat scope as NOT VERIFIED beyond that page). This is the closest earlier analogue of "an executable Lean port of a production verifier exists first; soundness theory comes later", i.e. this project's starting position.
- Not needed by this project (KZG, not FRI).

---

## 7. Halo2-specific formalisations (the project's own lineage)

Nothing I found proves soundness of the halo2 *proof system* (permutation argument + lookup + multi-open + transcript). What exists:

1. **halo2-formal (Lean 4 + Mathlib)** — part of a six-repository effort on the Zcash Orchard stack (`pasta-formal`, `sinsemilla-formal`, `redpallas-formal`, `poseidon-formal`, `orchard-formal`, `halo2-formal`). Write-up: <https://oxarbitrage.github.io/blog/formally-verifying-the-zcash-orchard-stack/>; repository named there: <https://github.com/oxarbitrage/halo2-formal> (repository itself not opened by me; the following is from the write-up).
   - Proved: gate-level lemmas (`addGate_sound`, `boolGate_sound`), a lookup satisfaction equivalence (`lookupSatisfied_of_witness` and converse — this is the *relation*, not the lookup *argument*), range checks, `transcript_separation`.
   - **Axioms**: `permCheck_sound` ("Schwartz-Zippel soundness of the permutation check"), `ipaCompleteness`, `poseidon_collision_resistant`, `add_ne_zero_of_nonexceptional`, generators `G`, `H`.
   - The write-up lists as "needed Mathlib work": Schwartz–Zippel over symbolic polynomial representations, IPA soundness (rewinding), "a random oracle model framework". All three of those now exist in Mathlib/ArkLib/VCVio (sections 1, 6.1) — the author apparently did not use them.
   - Lesson: the permutation check's soundness was axiomatised rather than proved, and the transcript property rests on a *collision-resistance axiom* rather than a ROM game. This is the pattern to avoid: an `axiom` standing where the hard theorem should be.
2. **Halva + halo2-fv (Nethermind, Lean 4)** — extraction of halo2 *circuits* (gate, copy, permutation and lookup constraints) to Lean, used to verify Scroll's Keccak-256 circuit; found a critical bug ("If `is_final` is set on an arbitrary row … the output … can be set to any value"). The proof system is trusted, not formalised. <https://www.nethermind.io/blog/formal-verification-of-halo2-circuits-in-lean>, repositories <https://github.com/NethermindEth/Halva>, <https://github.com/NethermindEth/halo2-fv>. Lesson: "Arbitrary configuration parameters cannot [stay symbolic], since that would require reasoning about Rust programs in Lean."
3. **SMT-based halo2 circuit analysis** (ePrint 2023/1051) and other circuit-level tools — not proof-system soundness.
4. The halo2 Book's own security analysis is pen-and-paper (<https://zcash.github.io/halo2/design/protocol.html>).

Circuit-level work on other systems (for orientation only): Aleo + Kestrel, snarkVM R1CS gadgets in **ACL2** ("formalized snarkVM's R1CS gadget constructions in the ACL2 theorem prover and proved they match the specifications", preliminary report, <https://eprint.iacr.org/2023/1278>; companion <https://arxiv.org/abs/2311.08858>) — nothing on the Varuna/Marlin verifier found. SP1: "SP1 Lean formalizes the RISC-V chips of Succinct's SP1 zkVM in Lean 4" (<https://reservoir.lean-lang.org/@succinctlabs/sp1-clean-native>) — arithmetisation only.


### 5c-bis. EthLib: additional points checked later

- **MODEXP** (the precompile a BLS12-381 on-chain verifier uses for field inversions/square roots): "`compute_eq_pow_mod` … proves that the output is `BASE ^ EXPONENT mod MODULUS`, or 0 for a zero modulus", with exact success/failure characterisations (`modexp_eq_ok_iff`, `modexp_eq_error_iff`) and gas monotonicity; but "No theorem relates the module to the execution-specs code it follows." (`SOUNDNESS.md`, section "MODEXP").
- **EVM instructions**: arithmetic/comparison/bitwise instructions are proved equal to Lean-core `BitVec` operations; "No theorem relates the definitions to the Yellow Paper." Stack, frame, gas meter and memory are modelled.
- **Not in EthLib** (keyword search of `SOUNDNESS.md` for "Fiat", "hash chain", "PLONK", "Groth", "forking", "Schwartz" returned nothing): no Fiat–Shamir transform for interactive arguments, no SNARK verifier. The only FS-like content is the EIP-4844 challenge hashing inside the KZG batch theorems.
- A discipline worth copying: a generated list of declarations that the kernel cannot unfold (`partial`, `opaque`, "reaches-opaque" — e.g. "`while` compiles to `Loop.forIn`, which reaches `repeatM.impl`, a `partial` definition of Lean core") with a baseline file and a checker `lake exe check-decls`. For target theorem (1) this is directly relevant: an executable Lean verifier written with `while`/`for` over mutable state can silently become unprovable-about.

---

## 5f. zkc (zkcompiler/zkc, Lean 4): a protocol compiler with a Keccak hash-chain Fiat–Shamir suite and a `(Q + budget)·error` theorem

- Repository: <https://github.com/zkcompiler/zkc> — "a compiler for zero-knowledge proof protocols, written in Lean." Apache-2.0; 12 stars; 820 Lean files (~9.4 MB) on `main`; "Both packages pin Lean 4.36.0." Uses VCVio (`simulateQ`) for its probability statements and imports ArkLib's sum-check per-round lemma (PR #108 text).
- Directly relevant because its example scheme is the *same instantiation family* as this project: "`examples/schnorr_example.zkc` declares a non-interactive scheme over the group G1 of BLS12-381. The declaration selects Fiat–Shamir with a suite written in source, a hash chain over Keccak-256 with challenges in the scalar field" (README).
- PR #108, "feat: check projection and lowering and prove multi-round Fiat–Shamir" (merged 2026-10-18, <https://github.com/zkcompiler/zkc/pull/108>): "`FiatShamir.soundness` bounds the acceptance of any validator with a round-by-round certificate by `(Q + budget) · error` for every oracle prover, and covers adaptive statements under a determining binding, reduced challenges and pre-sampled coins." "Controls: the Sumcheck bound is attained on `ZMod 5` and the binding premise is needed … the Sigma compositions are non-vacuous." Axiom closures "stay within `propext`, `Classical.choice` and `Quot.sound`".
- Caveats. (i) `main` has since been restructured: the README says the "historical Schnorr and Sumcheck formal examples" live at commit `10ed903fc` and "still await a full port"; I could not locate `FiatShamir.soundness` in the tree of that commit by file name, so its exact statement is NOT VERIFIED. (ii) Whether the theorem is about an ideal random oracle with the hash chain treated as an encoding of the transcript prefix, or about the Keccak chain itself, is NOT VERIFIED; the PR text says "ideal interpretation". (iii) Small project, no paper found.
- What to take: its **transcript labelling design** (`lean/compiler/Zkc/Core/FiatShamir.lean` at `10ed903fc`): each absorbed/derived value carries a label (statement position, or definition/site/roles), the statement is absorbed first by every transcript role, and "An exchange or a draw between exactly one transcript role and another online role is refused: the other role's message would reach a transcript role without being absorbed" — i.e. a *syntactic* check that nothing the verifier uses escapes the transcript. That is the property whose absence is the classic weak-Fiat–Shamir bug, and it is checkable per protocol.
- Also the habit of **"controls"**: for every bound, a small concrete instance where the bound is attained and a test showing each hypothesis is needed (anti-vacuity).

---

## 8. Verified verifier *implementations* (target theorem 1's neighbours)

| Project | Artefact verified | Property | Prover | Source |
|---|---|---|---|---|
| Nethermind, ZKsync Era PLONK verifier | Solidity/Yul contract | "honesty" (the Yul code refines a high-level EasyCrypt verifier); **no soundness** | EasyCrypt | section 3.1 |
| leanVM `formal/` | Rust verifier → machine-code level `Bridge` proofs + Lean spec + soundness theorem | refinement and FS knowledge soundness of one aggregation step | Lean 4 | section 5b |
| EthLib KZG (EIP-4844) | Lean executable definitions following the consensus specs | functional correctness + binding in AGM/ROM; explicitly "No theorem covers the code that runs, the C boundary, or timing" | Lean 4 | section 5c |
| RISC Zero `risc0-lean4` | executable Lean model of the receipt verifier | executable model only; soundness "meta-theory" pending | Lean 4 | section 6.3 |
| Rust-to-Lean pipeline (Runtime Verification, experience report) | RISC Zero primitives incl. Merkle inclusion verification | functional correctness via Aeneas-style extraction with AI provers | Lean 4 | <https://arxiv.org/abs/2605.30106> |
| Blanc/Jaune | deployed EVM bytecode (WETH9, Uniswap V2, EIP-7002 system contract, Curve), "with exact gas and no added axioms" | functional correctness of bytecode against executable EVM semantics; **no zk verifier** among the case studies | Lean 4 | <https://arxiv.org/abs/2610.19764> |
| `formalizing-groth16` | ZoKrates' Solidity Groth16 `verify` | "A partial formalization"; 4 commits, one `.thy`; property not stated | Isabelle/Solidity (Isabelle2025-2) | <https://github.com/nbAugusta/formalizing-groth16> |
| Verity; powdr Yul compiler | compilers (Lean 4 verified EVM-contract compiler; verified Yul→EVM) | compiler correctness — infrastructure, not a verifier | Lean 4 | as listed in the related-work of <https://arxiv.org/abs/2610.19764> (NOT independently opened) |

The ZKProof "Verified Verifiers" working group (kick-off May 2024; target Groth16 first, "PLONK-based systems are raised as a future question") lists as requirements/lessons: "Model Yul memory states and gas usage", "Use layered low/middle/high specifications", "Be clear about what is verified, since industry needs differ from academic guarantees", and notes that production verifier contracts are "roughly 1,000 to 2,000 lines". <https://zkproof.org/verifier>. I found no published end result of that group beyond the Nethermind/ZKsync EasyCrypt proof (NOT VERIFIED that none exists).

A. Hicks, "Verifying zkEVMs: Making Large Scale Formal Verification Work" (invited talk, FMBC 2026, <https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.FMBC.2026.2>): the abstract describes verifying a stack that is "large, complex, and unstable"; I did not read the full text.

**Conclusion for this topic:** I found no machine-checked proof that a deployed PLONK-family verifier (Solidity/Yul/EVM bytecode or Rust) is *knowledge sound*. The two closest are Nethermind (refinement only, EasyCrypt) and leanVM (hash-based STARK-style system, Lean 4, one recursion step). A Lean 4 theorem chaining "generated Solidity/Yul verifier = executable Lean verifier = abstract verifier" to "abstract verifier is knowledge sound in AGM+ROM" would be the first of its kind for a pairing-based PLONKish system.


### 4.1-bis. Rothmann's knowledge-soundness statement (read from the AFP outline)

- The AGM is implemented as a *restriction on adversary outputs*: `AGM1.restrict A1 ck` returns the commitment together with a coefficient vector `cvec`, and the game asserts `c = fold (λ i acc. acc ⊗ ck!i [^] (cvec!i)) …` (theory `KZG_knowledge_sound`, lemma `ks-imp-eval-bind-asserts`).
- Game shape: adversary outputs `(c, cvec)`; extractor `E (c, cvec)` returns a polynomial `p`; the adversary then outputs an opening `(i, p_i, w)`; it wins if the opening verifies and `p_i ≠ p(i)`.
- Theorem: `spmf (knowledge-soundness-game-AGM A1 A2 E) True ≤ t-SDH.advantage (eval-bind-reduction (knowledge-soundness-reduction E A1 A2))`. So AGM knowledge soundness is reduced to *evaluation binding* by letting the reduction produce the honest opening of the extracted polynomial; the batched variant reduces to t-BSDH (`BatchKZG_eval_bind`: `bind-advantage A ≤ t-BSDH.advantage (reduction …)`).
- This "extract, then any accepted opening that disagrees with the extracted polynomial breaks evaluation binding" pattern is the same one ArkLib uses (`extractExperiment`), and is the right shape for the KZG layer of target theorem (3); the pairing is symmetric in Rothmann, asymmetric in ArkLib.

### 5d-bis. cslib-frontier: checked soundness-failure witnesses (a useful anti-vacuity catalogue)

Read from the module docstrings of `Protocols/Plonk/PermutationArgument.lean`, `Protocols/Plonk/Concrete.lean`, `Protocols/LogUp/BatchedAndSubtable.lean`, `Protocols/Plookup.lean`, `Protocols/BatchVerify.lean` (<https://github.com/cslib-community/cslib-frontier/tree/main/CslibFrontier/Crypto/Protocols>):

- **Permutation argument, general `m` columns** (the halo2 shape, not just 3 wires): completeness error and adaptive soundness bound both `(m·n)/|F|`; and two proved *attacks with advantage exactly 1*: "Colliding coset shifts (`permArg_forged_collidingShifts_advantage_eq_one`)" and "Dropped boundary check `Z 0 = 1` … the identically zero accumulator `Z ≡ 0` passes for every invalid witness and every `(β, γ)`".
- **PLONK + KZG "known-polynomial" games**: sharpness witnesses "refuting concrete soundness/escape/batch-collision bounds when tag injectivity, wire degree, quotient degree, SRS degree bound … or pre-batching commitment (`CommitBeforeBatch`) is dropped". The last one is the formal counterpart of "the batching challenge must be derived after the evaluations are fixed".
- **LogUp**: "Characteristic wraparound on multiplicities … adding `q` to any table entry's multiplicity yields exact `RatFunc` equality and `Game.advantage = 1`"; "placing `q` copies of an out-of-table element against the empty table yields … `Game.advantage = 1`"; and a "Non-`Nodup` table shifted multiplicity" witness. Also: the pole issue — the evaluation game "omits pole checks and relies on Lean's `0⁻¹ = 0` totalization at poles `β = −x`", with a weaker bound `(2·|⋃ f_i ∪ t| − 1)/q` instead of `(|⋃ f_i ∪ t| − 1)/q`.
- **Plookup**: "The table length guard `|t| = d + 2 ≥ 2` is mathematically necessary and sharp".
- **Batch verification** (random linear combination): false-accept probability `≤ 1/q`, exactly `1/q` in a prime-order group — the lemma behind every "batch k claims with powers of / independent random scalars" step.

For this project the list reads as a set of **mandatory side conditions to state explicitly**: column count × domain size `< char F` for LogUp multiplicities and the running sum; distinct coset representatives for permutation columns; the boundary constraints of each running product/sum; `0⁻¹ = 0` at poles (the verifier works with cleared denominators, but the *specification* in `RatFunc` does not); the order in which commitments, evaluations and batching challenges enter the transcript.


---

## 9. Recursion: IVC, PCD, accumulation, folding

**Finding: no machine-checked soundness theorem for an accumulation scheme, for IVC/PCD, or for recursion across more than one level, in any proof assistant.** Searches run 2026-12-24 (queries on Nova, folding scheme, accumulation scheme, incrementally verifiable computation, proof-carrying data, atomic accumulation, deferred pairing, KZG accumulator, combined with Lean/Coq/Isabelle/EasyCrypt) returned only pen-and-paper papers. What exists, ordered by closeness:

| Project | What is machine-checked | What is explicitly not |
|---|---|---|
| leanVM `formal/` (Lean 4), section 5b | knowledge soundness of **one** aggregation step whose relation includes "its children's proofs, and its deferred claim, the batching of its children's" (`NodeRelation`, `BatchingSound`, `StatementDigestBinds`) | "**Recursion composes.** The guest's theorems cover one aggregation step. … the whole tree follows from assumption 1 at every level, not from a theorem." <https://github.com/leanEthereum/leanVM/blob/main/formal/LIMITATIONS.md> |
| cslib-frontier `Protocols/NovaFolding.lean` (Lean 4), section 5d | Nova folding step: completeness for every challenge; deterministic 3-challenge special soundness (valid witnesses **or** a non-trivial discrete-log relation); iterated `N`-step accumulator-folding *completeness* | "does **not** formalize state-transition chaining `z_{i+1} = F(z_i)`, recursive verifier arithmetization, cycle-of-curves instantiation, IVC knowledge soundness, Fiat–Shamir ROM compilation" |
| ArkLib (Lean 4) | sequential composition of (oracle) reductions with RBR knowledge soundness; nothing recursion-specific | roadmap lists "IVC folding" among future directions only; `OracleReduction/Security/Accumulation.lean` is *error accumulation over rounds*, not an accumulation scheme |
| EthLib `verifyKzgProofBatch_ok_iff_root`; cslib-frontier `BatchVerify` | the random-linear-combination lemma for batching several pairing/KZG checks into one ("accept ⇔ the challenge is a root of an explicit error polynomial"; false accept `≤ 1/q`) | no accumulator object, no deferral |

Two pen-and-paper facts from the literature that any formal statement of target theorem (4) must respect (cited so that the gap is stated correctly, not as formalisations):

- Recursion needs the verifier — including its hash — to be expressed as a circuit, which a random oracle is not. Chen, Chiesa, Spooner, "On Succinct Non-Interactive Arguments in Relativized Worlds" (EUROCRYPT 2022, <https://eprint.iacr.org/2022/383>): SNARKs with transparent setup "are known only in the random oracle model (ROM). In applications this oracle must be heuristically instantiated and used in a non-black-box way." Hall-Andersen and Nielsen (<https://eprint.iacr.org/2022/542>) prove, under mild assumptions, that "the standard random-oracle model does not allow incrementally verifiable computation without making computational assumptions". leanVM's "Recursion composes" assumption is exactly this obstacle surfacing in a formalisation.
- The reference theorem "accumulation scheme ⇒ PCD" is Bünz, Chiesa, Mishra, Spooner, "Proof-Carrying Data from Accumulation Schemes" (TCC 2020, <https://eprint.iacr.org/2020/499>); it has no mechanisation that I could find.

**Consequence for target theorem (4).** The realistic machine-checkable content is (i) *deferred-check soundness*: if the final decider's pairing check on the accumulator passes, then (except with a stated probability over the accumulation challenges, in the AGM) every pairing check that was folded into it would have passed — this is a random-linear-combination / "root of an error polynomial" argument for which the EthLib and cslib lemma shapes apply; and (ii) a *conditional* depth-`d` theorem whose hypothesis is the knowledge soundness of the inner proof system *for statements about its own verifier with the hash instantiated* — that hypothesis is an assumption in every existing development, and the honest statement names it as such, as leanVM does. A theorem that claims more would be either in a non-standard oracle model or silently assuming the heuristic.

---

## 10. The algebraic group model in proof assistants (consolidated)

| Development | Prover | How "algebraic" is encoded | What it derives | Efficiency of the reduction? |
|---|---|---|---|---|
| Bailey–Miller (section 2) | Lean (v4.33 now) | prover *is* a coefficient vector; SRS elements are multivariate polynomials in the toxic waste | per-scheme extraction as a polynomial-identity theorem; no probability, no assumption | n/a |
| Rothmann (section 4.1) | Isabelle/CryptHOL | "constraint-programming-inspired" `restrict` on adversary outputs; outputs come with exponent vectors over the seen group elements | KZG and batched-KZG knowledge soundness ≤ t-SDH / t-BSDH advantage; symmetric pairing | CryptHOL reductions are explicit programs; no runtime theorem that I saw (NOT VERIFIED) |
| VCVio `GroupModel` + ArkLib `KZG.AGM` (section 1) | Lean 4.36 | `Explained` outputs with one coefficient vector per output element; `IsAlgebraic` by recursion on the oracle-computation tree; two source sorts (Type 3) | KZG extractability and binding ≤ `(n,1)`-PairingDLog + `1/|F|`; generic-group bounds for DLog/SDH/uber assumptions | header: "Neither that semantic independence condition nor computational efficiency is enforced here." |
| EthLib KZG (section 5c) | Lean 4.36 | adversary "outputs polynomial representations"; "This reading is the algebraic group model, an assumption" | blob/batch binding in AGM + ROM with explicit query-count bound; residual event reduced to recovering the setup secret, then to BSDH | "Root search is noncomputable in the model; no theorem proves the reduction's running time" |
| cslib-frontier `Models/AGM.lean` (section 5d) | Lean 4.38-rc | list representations over received elements, at bit-string ("word") level | algebraic CDH ⇔ DL; adaptive SRS polynomial-relation game ≤ q-SDH, **with explicit `IsPPT` certificates** | yes, claimed ("uniform strict-PPT reduction") — not audited by me |
| Barthe, Cederquist, Tarento, "A Machine-Checked Formalization of the Generic Model and the Random Oracle Model" (IJCAR 2004) | Coq | generic group model (not AGM) | GGM/ROM bounds | historical; <https://rd.springer.com/chapter/10.1007/978-3-540-25984-8_29> (seen only as a search result) |
| EasyCrypt | — | I found no AGM or GGM library in EasyCrypt (NOT VERIFIED that none exists) | | |

Recurring caveat across all of them: the algebraic restriction is on the *syntactic channel* through which group elements reach the adversary. A game that hands the adversary group elements hidden inside "plain data" (a byte string, a hash input, a closure) silently breaks the model. In this project the verifying key, the proof bytes and — for recursion — the accumulator limbs inside public inputs are exactly such channels; the formal game has to list every group element the adversary can see as a typed group input.

---

## 11. Σ-protocols, forking, Fiat–Shamir outside the Lean ecosystem (consolidated)

- **CryptHOL**: Butler, Lochbihler, "Sigma Protocols and Commitment Schemes", AFP 2019 — Schnorr, Chaum–Pedersen, Okamoto, AND/OR compounds, Pedersen and Rivest commitments, commitments from Σ-protocols. No Fiat–Shamir on the AFP page. <https://www.isa-afp.org/entries/Sigma_Commit_Crypto.html>.
- **SSProve (Rocq)**: Σ-protocol zero-knowledge and a commitment scheme from a Σ-protocol, with concrete bounds for Schnorr; ePrint 2021/397 <https://eprint.iacr.org/2021/397>.
- **CertiCrypt (Coq)**: Barthe et al., "A Machine-Checked Formalization of Sigma-Protocols" (CSF 2010) — Schnorr, Guillou–Quisquater, Okamoto, Feige–Fiat–Shamir (seen via <https://core.ac.uk/download/50025291.pdf> in search results; not opened).
- **EasyCrypt**: zero-knowledge and proofs of knowledge with rewinding (Firsov–Unruh, ePrint 2022/926); general forking lemma (Firsov–Janků, ePrint 2025/573); "Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium" (CRYPTO 2023, <https://link.springer.com/chapter/10.1007/978-3-031-38554-4_12>) — a signature-scheme FS proof in the ROM that found and fixed a gap in the paper proof; "A Machine-Checked EUF-CMA Proof for the Hybrid Fiat-Shamir Signature Scheme" (<https://eprint.iacr.org/2026/1086>).
- **Lean, other frameworks**: HOPSCOTCH, "Game Hopping in Lean" (Dziembowski, Fabiański, Micciancio, Stefański, arXiv 2608.06261, <https://arxiv.org/abs/2608.06261>, repository <https://github.com/ravst/Hopscotch>, MIT) — game-hopping proofs as explicit objects with a soundness theorem; case studies are encrypt-then-MAC, ElGamal, GGM PRF; no Fiat–Shamir, AGM or SNARK content.
- **Multi-round Fiat–Shamir in a proof assistant**: only in Lean — ArkLib (SR/RBR route, canonical and duplex-sponge transforms), leanVM (random-permutation model, own probability library), cslib-frontier `FiatShamir/MultiRound`, zkc `FiatShamir.soundness`, and Isabelle/STARK (one concrete protocol, soundness only). I found **no** EasyCrypt, CryptHOL or SSProve mechanisation of multi-round FS, of round-by-round or state-restoration soundness, of the BCS transformation, or of Bulletproofs / inner-product arguments (two targeted searches; NOT VERIFIED that none exists). The pen-and-paper reference for multi-round special soundness is Attema, Fehr, Klooß (J. Cryptology 2026, as surfaced by search: <https://publications.tno.nl/publication/34645897/NpqRHORW/Attema-2026-Fiat-Shamir.pdf>).
- **BCS transformation**: ArkLib has a 2.8 kB stub (`OracleReduction/BCS/Basic.lean`) and lists it under "Directions"; cslib-frontier has a `Protocols/BCS` directory that I did not inspect. Not needed here (KZG-based compilation, not Merkle).

**Route choice this evidence supports for the Fiat–Shamir layer of target theorem (3):** the forking-lemma route (EasyCrypt, VCVio Σ-protocol FS) is well mechanised only for 3-move protocols; for a many-round PIOP every Lean development that got to a theorem used *round-by-round ⇒ state-restoration ⇒ FS in the ROM with a straight-line extractor reading the query log*, with a bound of the form `(Q + k)·ε_rbr` plus a collision term. In the AGM the extractor is straight-line anyway (it reads the coefficient vectors), so rewinding is not needed at all.

---

## 12. Lookup and permutation arguments (consolidated)

| Development | Prover | Scope | Protocol-level soundness? |
|---|---|---|---|
| ArkLib `Data/Polynomial/LogDerivative.lean`, `ProofSystem/ConstraintSystem/LogUp.lean` (main only) | Lean 4.36 | Haböck Lemma 5 and Lemma 3 in `RatFunc`, explicit characteristic hypothesis, proved counter-example without it | no — "A LogUp protocol spec should build on it" |
| ArkLib `Data/Polynomial/PermutationFingerprint.lean` (**at the pin**), `VanishingCheck/Univariate/GrandProduct.lean` (main) | Lean 4.36 | (β,γ) fingerprint: `invariant_iff_fingerprint_eq_zero`, `prob_fingerprint_eq_zero_le`; grand product over a cyclic subgroup as a reusable PIOP stage | yes, for the permutation argument inside the PLONK PIOP (3 wires, one accumulator, plain cyclic domain) |
| StarkWare S-two AIR (Lean 4), arXiv 2606.04311 — see section 12.1 | Lean 4 | LogUp over a degree-4 extension field **with cumulative partial sums** and a wrap-around closing condition; counting bound on an "exceptional set" of challenges; tuple compression by powers of a second challenge | the closest existing result to a running-sum LogUp: a *deterministic* statement "constraints hold ∧ challenge ∉ exceptional set ⇒ lookup relation", plus a cardinality bound on the set; the STARK itself and the Fiat–Shamir sampling are assumed |
| cslib-frontier `LogUp.lean`, `LogUp/BatchedAndSubtable.lean`, `Plookup.lean` (+ `Plookup/SubgroupIOP`), `Plonk/PermutationArgument.lean` | Lean 4.38-rc | single- and multi-column LogUp at a random challenge with pole handling; plookup bivariate identity and a subgroup PIOP layer; `m`-column grand-product permutation argument with attacks when side conditions are dropped | information-theoretic, non-adaptive or one-round adaptive; **no running-sum LogUp protocol with selector**, no commitment, no FS |
| Verified PlonKup (section 3.3) | Lean 4.31 | algebraic invariants, two reported design pitfalls | no |
| halo2-formal (section 7) | Lean 4 | lookup *relation* equivalence; permutation soundness is an **axiom** | no |
| clean (section 3.4) | Lean 4 | lookups as trusted channels in a circuit DSL; "prove lookup protocols end to end" is an open roadmap item | no |

**Not found anywhere:** a machine-checked soundness proof of (i) the halo2 lookup argument (permuted-columns version), (ii) univariate LogUp as a *PIOP* (running sum with selector and multiplicity column over a multiplicative subgroup with blinding rows, adaptive prover, probability statement) — the S-two development of section 12.1 covers the constraint-level core of a running-sum LogUp but in an AIR over a circle domain, as a counting bound, with the proof system assumed, (iii) cq or other KZG-specific lookups, (iv) a multi-chunk permutation argument (several accumulator columns chained across the "last row"), (v) a "trash" argument, (vi) linearisation, (vii) SHPLONK/GWC-style multi-point multi-polynomial KZG opening.


### 12.1 StarkWare S-two: LogUp with cumulative sums in Lean 4 (the closest precedent for a running-sum LogUp)

Source: J. Avigad, A. Ganor, L. Goldberg, D. Levit, O. Nir, Y. Seginer, A. Titelman, arXiv 2606.04311, <https://arxiv.org/abs/2606.04311> (HTML read up to its section 5.4; the remainder was not read). Repository <https://github.com/starkware-libs/formal-proofs> (Apache-2.0, 78 stars, pushed 2026-06-04). Lean version and size: not stated in the part I read (NOT VERIFIED).

- **Algebraic lemma** `count_eq_of_sum_eq'`: if `Σ 1/(X − a(i)) = Σ m(i)/(X − b(i))` as rational functions then, for every `z`, the count of `z` among the `a` equals the sum of the `m(i)` with `b(i) = z` — "in the field", so counts are meaningful only when sums stay below the characteristic.
- **Protocol-level (constraint-level) statement** `inclusion_of_constraints_and_not_exceptionalSet'`: multiplicities are *not* fixed in advance; uses have multiplicity 1; the number of indices is bounded by the characteristic; all cumulative-sum constraints hold for `k = 0..n_s`; the closing condition `psum(n_s + 1) = psum(0)` holds; and the challenge `z` is outside an explicit *exceptional set*. Conclusion: every use value appears among the yield values of the same partition.
- **Bound** `card_exceptionalSet_le`: `|exceptionalSet| ≤ |F|^{n_p}·t + |F|^{n_p}·max_pr_len` (`t` = total number of LogUp values), giving failure probability at most `(t + l)/|F|` for `z`, over a degree-4 extension of M31.
- **Tuples** are compressed with `combine(a) = Σ a(i)·α^i`; the authors had to *restrict* the bad set for `α` because "a quadratic bad set was too large".
- **Assumed**: the circle-STARK guarantees satisfiability of the AIR constraints; the Fiat–Shamir sampling of `z`, `α`; the global bookkeeping that collects lookups (hypotheses `h_use_agree`, `h_yield_agree`, `h_satisfied`, …); primality of the field modulus as a `Fact`.
- **Reported lessons**: "the logup protocol's probabilistic argument is subtle"; the partitioning design changed during the work; a missing check in an early AIR (increase-ap opcode) was found by the verification.

**What transfers.** The decomposition "(a) rational-function identity ⇒ multiset relation, under a characteristic bound; (b) running-sum constraints + closing condition + challenge outside an explicit exceptional set ⇒ rational-function identity *evaluated at the challenge* ⇒ (a) by a root-counting bound on the exceptional set" is exactly the proof plan for a univariate running-sum LogUp. What does not transfer: the domain (circle group vs multiplicative subgroup), the selector/blinding-row layout, and the adaptivity (the prover's multiplicity and running-sum columns must be fixed before `z`; in S-two this ordering is an assumption about the surrounding STARK).


---

## 13. Searched for and not found (so that absence is on record)

Each line is "I searched and found nothing", not "it does not exist".

- A machine-checked soundness or knowledge-soundness theorem for the **halo2** proof system or any fork of it (found: circuit-level tools, and one Lean development that axiomatises permutation soundness — section 7).
- A machine-checked **end-to-end** theorem "PLONK(ish) PIOP + KZG + Fiat–Shamir ⇒ non-interactive knowledge soundness in AGM + ROM" in any prover. Closest: ArkLib has the three ingredients separately (PIOP, KZG-AGM, FS) but no compiler joining them (section 1); cslib-frontier has a "known-polynomial" KZG compilation without AGM or FS (section 5d).
- Any EasyCrypt proof of PLONK *soundness* (Nethermind proved implementation "honesty" only).
- Linea's Vortex / Wizard-IOP in Lean; an Aleo Varuna/Marlin verifier formalisation; an F* SNARK verifier; Coq/Rocq formalisation of halo2 or Plonky3 proof-system soundness (Formal Land's Garden and the zkWasm work are circuit-level).
- A formalisation of SHPLONK / GWC multi-point multi-polynomial KZG opening, of linearisation (Maller's trick), or of a "trash"/vanishing-on-unused-rows argument.
- A Fiat–Shamir soundness theorem for a **hash-chain** transcript (`state' = H(state ‖ message)`, challenge `= H(state ‖ tag)`) as such. Found: canonical ("hash the whole prefix") and duplex-sponge transforms (ArkLib, cslib-frontier), a hash-chain *suite* in zkc with an ideal-interpretation theorem whose exact statement I could not verify, and VCVio's combinatorial `HashChain` extraction lemma.
- Accumulation / IVC / PCD soundness (section 9).
- A verified pairing-based SNARK verifier contract with a soundness theorem (section 8).

---

# Closing sections

## (a) Ranked list: what to reuse directly in Lean 4

Ranking criterion: (value for the four target theorems) × (how little adaptation is needed given Lean v4.36.0 and the project's existing dependency set). "At the pin" means present in the project's `formal/.lake/packages` today.

| # | What | Where | Available | Use for |
|---|---|---|---|---|
| 1 | Probability/oracle substrate: `OracleComp`, `simulateQ`, lazy random oracles with query logs, `Pr[…]` | VCVio | at the pin | the game definitions of theorems (3), (4) |
| 2 | Polynomial facts: `Polynomial.card_roots'`, Mathlib Schwartz–Zippel, `RatFunc`, `Lagrange`; ArkLib `ToMathlib/MvPolynomial/SchwartzZippel`, `ProofSystem/Component/RandomEvaluation` (`prob_answer_eq_zero_le`) | Mathlib, ArkLib | at the pin | every per-challenge soundness step |
| 3 | Permutation fingerprint: `invariant_iff_fingerprint_eq_zero`, `prob_fingerprint_eq_zero_le` | ArkLib `Data/Polynomial/PermutationFingerprint.lean` | at the pin | permutation argument |
| 4 | AGM interaction model: `GroupModel.Interaction` (`Explained`, `IsAlgebraic`, two source sorts) | VCVio `CryptoFoundations/GroupModel` | at the pin (30 files); 69 on `main` | the adversary model of theorem (3) |
| 5 | KZG: correctness, evaluation binding ⇐ t-SDH, function binding ⇐ ARSDH | ArkLib `Commitments/Functional/KZG` | at the pin | KZG layer, non-AGM parts |
| 6 | **KZG in the AGM**: `KZG.AGM.extract_le_pairingDLog` (+ `1/|F|`), binding corollaries | ArkLib `Commitments/Functional/KZG/AGM/` | **`main` only** | KZG layer of theorem (3) |
| 7 | **RBR ⇒ state-restoration ⇒ Fiat–Shamir**: `srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform` (`(Q + k)·e`), `canonicalFiatShamir_soundness`, `canonicalFiatShamir_knowledgeSoundness_of_fixedExtractor` | ArkLib `Interactive/Security/StateRestoration`, `OracleReduction/NARG/FiatShamir/Canonical` | **`main` only** (the pin has a fixed-round SR game, since deleted, and FS completeness only) | FS layer of theorem (3) |
| 8 | PLONK PIOP as five reusable stages (`attachWitness`, `copyFingerprint`, `grandProduct`, `powerBatch`, `zeroTest`) and `VanishingCheck/Univariate/*`, `Batching/*` | ArkLib `ProofSystem/Plonk`, `ProofSystem/VanishingCheck` | **`main` only** in this form (legacy `Plonk/` at the pin) | PIOP layer skeleton; custom gates and lookups must be added |
| 9 | LogUp algebra: Haböck Lemmas 3 and 5 in `RatFunc`, with the characteristic hypothesis and counter-example | ArkLib `Data/Polynomial/LogDerivative.lean` | **`main` only** | LogUp |
| 10 | Byte-level proof serialisation: round trip, canonical acceptance, prefix-freeness, soundness transport | ArkLib `NonInteractiveArgument/Serialization/*` | **`main` only** (the pinned checkout has no `NonInteractiveArgument/` directory) | theorem (1) and the byte-proof form of (3) |
| 11 | Executable ↔ mathematical polynomials (`CPolynomial ≃+* Polynomial`), BLS12-381 scalar field instance, finite-field root finder | CompPoly | at the pin | theorem (1); the root finder is a hypothesis of #6 |
| 12 | **Concrete BLS12-381**: `PairingLaws`/`pairingLaws` (bilinearity, non-degeneracy, group orders), subgroup checks | EthLib `Proofs/Bls/*` | separate repository, same Lean and Mathlib revision, different VCVio/PolyFun revisions; CC0 | discharging the abstract pairing hypotheses for the real curve |
| 13 | **Keccak-256**: FIPS-202 model equality, `keccak256Indifferentiable`, `Indifferentiable.prEvent_le_add` | EthLib `Proofs/Hash/Keccak/*` | as #12 | weakening "transcript hash is a random oracle" to "Keccak-f is a random permutation" |
| 14 | EVM-side specifications: EIP-2537 precompiles (`bls12Pairing_eq_one_iff`, MSM, encodings), MODEXP (`compute_eq_pow_mod`, `modexp_eq_ok_iff`) | EthLib `Execution/Proofs/Evm/Precompiles/*` | as #12 | the precompile boundary of an on-chain verifier in theorem (1) |
| 15 | Statement patterns to port (not dependencies): EthLib `verifyKzgProofBatch_ok_iff_root`, `…_valid_or_root`, `blobBindingAdvantage_le`; cslib-frontier `plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl`, `permArg_*` (m columns), `BatchVerify`, weak/strong FS lemmas; S-two `inclusion_of_constraints_and_not_exceptionalSet'`, `card_exceptionalSet_le` | sections 5c, 5d, 12.1 | read-and-reprove | multi-open, permutation with m columns, running-sum LogUp, sanity theorems |
| 16 | Assurance tooling patterns: prover-free statement scan, axiom-footprint gate, one-screen `Theorems` file, `LIMITATIONS.md` (leanVM); non-unfoldable-declaration check (EthLib `check-decls`); per-bound "controls" (zkc) | sections 5b, 5c-bis, 5f | copy the idea | all four |

Practical notes on #6–#10 (re-pin): ArkLib `main` (`22814e3b`, 2026-12-23) is on Lean v4.36.0 and Mathlib `fc4f59e577` — the same Mathlib revision the project pins — but it pins VCVio `a67dc14a`, CompPoly `ab99722d`, PolyFun `ecbda703` (the project: VCVio `f1e63c78`, CompPoly `afb9b136`, PolyFun `528b3b1f`); EthLib `master` pins yet another VCVio (`de1c84d6`) and PolyFun (`7f64d8b2`). (Manifests fetched 2026-12-24 from the three repositories' `lake-manifest.json`.) So a re-pin is toolchain-neutral but moves three dependencies at once, and ArkLib and EthLib cannot be combined without choosing one VCVio/PolyFun revision. ArkLib also "makes no backward-compatibility guarantees" while its legacy layer is being replaced, and it deleted a whole state-restoration API on 2026-12-12 (section 5e). Depending on EthLib as a Lake package pulls a repository of ≥ 2,700 Lean files; its CC0 licence allows vendoring the few needed files instead.

Not reusable as code: Bailey–Miller (Lean v4.33, no probability), cslib-frontier (Lean v4.38-rc, 660 MB, unaudited), leanVM (own probability library, hash-based system), everything in Isabelle/EasyCrypt/Rocq.

## (b) Proof blueprints for the four target theorems

### Theorem (1): refinement of the executable verifier to an abstract mathematical verifier

Follow the **layered refinement** used by Nethermind (machine words → integers → field/group; section 3.1) and by leanVM (`Spec` vs `Bridge`; section 5b), with the EthLib discipline about what the kernel can unfold (section 5c-bis):

1. *Decoding layer*: bytes/limbs → canonical field elements and curve points, with explicit canonicity and subgroup predicates; prove decoding is a partial injection and that rejection of non-canonical input is part of the specification (ArkLib `Serialization`: round trip, "canonical acceptance", prefix-freeness; EthLib EIP-2537 encoding theorems).
2. *Arithmetic layer*: executable polynomial/field routines (Lagrange evaluations, vanishing polynomial, batched inversions) ↔ Mathlib objects, via CompPoly's equivalences.
3. *Transcript layer*: the executable Keccak hash chain ↔ an abstract transcript that is a function of the *list of absorbed messages*; this needs an injectivity (framing) lemma for the absorb encoding (cslib-frontier `encodeTranscriptFrame_injective`, `encodeOp_prefix_free` show the statement shape) and, if Keccak itself is in scope, EthLib's `keccak256_eq`.
4. *Check layer*: the final MSM/pairing equation ↔ the abstract predicate; state it as an **iff** (EthLib style: `…_ok_iff_…`), not as an implication, so that it serves both theorem (2) and theorem (3).

Deliver the result as one equation `execVerify vk bytes = abstractVerify (decode vk) (decode bytes)` on the well-formed domain plus "ill-formed ⇒ reject". Nethermind's lesson: keep rejection (`None`/revert) distinct from failure throughout (ArkLib's legacy `OptionT` conflated them).

### Theorem (2): prover-free verifier-side completeness

There is no direct precedent under that name; two patterns combine into it:

- *Acceptance characterisation* (EthLib: `verifyKzgProofBatch_ok_iff_root`, `bls12Pairing_eq_one_iff`, `modexp_eq_ok_iff`): prove `abstractVerify accepts ⇔ P(transcript)` for an explicit algebraic predicate `P`.
- *Existence of accepting transcripts without a prover program*: for every witness satisfying the constraint system and every choice of challenges, exhibit polynomials (quotient, accumulators) such that `P` holds — this is the algebraic half of ArkLib's `Plonk.plonk_completeness` and cslib-frontier's `plonkPIOP_complete`. Both show where the only genuine completeness error lives: vanishing denominators in grand products / log-derivative sums (ArkLib: error `3N/|F|`; cslib: "nonzero grand-product denominators" hypothesis). A prover-free statement should make this explicit — either as a hypothesis on the challenges or as a counted exceptional set.
- Enforce "prover-free" mechanically, as leanVM does for its soundness statements with a statement scan.

### Theorem (3): non-interactive knowledge soundness in AGM + ROM, in three layers

*PIOP layer (information-theoretic).* Use ArkLib's D20 "seam table" as the template: one stage per challenge, each with a bad event and a per-round error, composed by round-by-round knowledge soundness.
- Custom gates + quotient: ArkLib `powerBatch` (α) + `zeroTest` (ζ); errors from root counting.
- Permutation: `PermutationFingerprint` + `grandProduct`; generalise to `m` columns and several accumulator chunks (cslib-frontier's `m`-column statement and its two failure witnesses give the side conditions: disjoint coset shifts, boundary constraint).
- LogUp: ArkLib `LogDerivative` (Haböck Lemma 5, characteristic hypothesis) for the algebra; the S-two plan (section 12.1) for the running sum: constraints + closing condition + challenge outside an exceptional set ⇒ identity ⇒ multiset relation; cslib-frontier's pole and wrap-around witnesses for the guards.
- Trash argument, linearisation: no precedent; linearisation is best treated as a *verifier-side rewriting* proved equivalent to opening every polynomial (a theorem-(1)-style equality), so that it does not enter the soundness proof.

*KZG layer.* Model: VCVio `GroupModel.Interaction`; single-commitment extraction: ArkLib `extract_le_pairingDLog`; structure of the argument: Rothmann's "extract from the coefficient vector at commitment time, then any accepted opening that disagrees breaks evaluation binding" (section 4.1-bis). For the batched multi-point opening follow EthLib's three steps — `accept ⇔ batching challenge is a root of an explicit error polynomial`; `valid-or-root`; ROM query counting for the hashed challenge (`blobBindingAdvantage_le`) — and cslib-frontier's trichotomy `PIOP check ∨ extract trapdoor ∨ batching collision`. Pure ideal-membership goals: Bailey–Miller's recipe (`integral_domain_tactic` + `polyrith`/`linear_combination`).

*Fiat–Shamir layer.* Route: RBR knowledge soundness ⇒ state-restoration knowledge soundness ⇒ NARG knowledge soundness in the ROM (ArkLib `main`), bound `(Q + k)·ε` plus a collision term. The hash chain is the part without precedent: prove a separate lemma "except with probability `≈ Q²/2^256`, the chain state determines the absorbed prefix" (leanVM's bound has exactly such a term, `(Q + 2^14)²/2^255`; VCVio's `HashChain/Extraction` is the combinatorial core), then reduce to the canonical transform. Optional strengthening: replace the random oracle by Keccak over a random permutation with EthLib's indifferentiability theorem. Experiment and extractor shape: leanVM's — adversary adaptively outputs statement and proof, the *real verifier* runs over the same oracle, the straight-line extractor reads only the query log (here: plus the AGM coefficient vectors).

*Gluing the layers.* No existing development composes "AGM-extracted polynomials" with "PIOP soundness" with "FS". ArkLib's own notes warn that its legacy sequential-composition theorem "cannot justify a second-stage bound that relies on the prover not knowing the sampled oracle state, for example a hidden trapdoor". Plan the composition at the level of games (a short sequence of hybrids with explicit bad events), not by instantiating a generic compiler that does not yet exist.

### Theorem (4): deferred-check soundness of the accumulator; depth-bounded recursion

- Deferred-check soundness: a random-linear-combination argument — EthLib `verifyKzgProofBatch_ok_iff_root` / `multiproof_batching`, cslib-frontier `BatchVerify` (false accept `≤ 1/q`) — lifted to "the decider's single pairing check accepts ⇒ every deferred pairing check holds, except with probability `≤ (#checks)/|F|` per accumulation step", in the AGM.
- One recursion step: leanVM `GuestSoundness` (`NodeRelation` including the children's proofs and "its deferred claim, the batching of its children's"; `BatchingSound`; `StatementDigestBinds`).
- Depth `d`: no precedent. State it conditionally, with the hypothesis that leanVM writes down as "Recursion composes" made explicit (section 9), and with the error accumulating additively over levels.

## (c) Gaps: where this work would be first

1. A machine-checked soundness theorem for any **halo2-family** proof system.
2. An **end-to-end** PLONKish theorem joining PIOP soundness, KZG in the AGM and Fiat–Shamir in the ROM with concrete bounds (the three exist separately in ArkLib; nobody has joined them).
3. A **PIOP-to-argument compilation with KZG** (ArkLib lists commitment compilation under "Directions"; cslib-frontier's is "known-polynomial" only).
4. **Univariate running-sum LogUp with selector** as a PIOP stage with an adaptive-prover probability bound (existing: algebra in ArkLib; constraint-level counting bound in S-two; one-shot challenge games in cslib-frontier).
5. **Custom gates beyond vanilla selectors, multi-chunk permutation accumulators, the trash argument, linearisation**.
6. **Multi-point, multi-polynomial batched KZG opening** (SHPLONK/GWC-style) with extraction.
7. **Hash-chain Fiat–Shamir** soundness (and its combination with a real Keccak model).
8. **Accumulator deferred-check soundness and any recursion-depth theorem**; and, with it, an explicit formal statement of the recursion heuristic.
9. **A verified pairing-based verifier implementation with a soundness theorem attached** (refinement *and* knowledge soundness of the same object). Precedents have one or the other: Nethermind (refinement), leanVM (both, but hash-based and Rust tested rather than proved).
10. A **prover-free completeness** theorem for a SNARK verifier, as a named deliverable.

## (d) Lessons these projects report

*Definitions that are vacuous or too weak*
- **Unbounded extractors collapse knowledge soundness to soundness.** ArkLib proves it (`knowledgeSoundness_iff_relationSoundness`) and repairs it by naming the extractor and attaching a measured cost; leanVM states KS "for the extractor a cost-machine program computes"; VCVio warns its RBR notion "carries no … runtime bound … on the extractor"; EthLib says "no theorem proves the reduction's running time". Decide early whether the theorem names a concrete extractor/reduction and what is claimed about its cost.
- **The AGM restriction is syntactic.** VCVio: "Games must not hide unlisted group inputs in plain data, closures, or auxiliary advice." EthLib: "nothing restricts how the adversary computes its representations."
- **Sub-distributions can hide failure**: lost probability mass in `OptionT`/partial interpreters can make a bad event look rarer (ArkLib 03a).
- **Parameter vacuity**: ArkLib's roadmap says of its Hachi lattice commitment: "At the formalized parameter profile the inner Module-SIS target is trivially solvable, so the weak-binding reduction gives no concrete binding guarantee there" (<https://github.com/Verified-zkEVM/ArkLib/blob/main/ROADMAP.md>). A reduction theorem can be true and say nothing at the deployed parameters; bounds must be evaluated at concrete parameters. zkc and cslib-frontier institutionalise this as "controls" / "sharpness witnesses".
- **Axioms in place of theorems**: halo2-formal axiomatises `permCheck_sound` and Poseidon collision resistance (section 7).

*Modelling mistakes*
- **LPZK**: an EasyCrypt-checked implementation had "critical security vulnerabilities" because "the EasyCrypt soundness proof was incorrectly done" and it "inherited a deficient model of zero knowledge" (ePrint 2025/1835). A checked proof is only as good as its statement.
- **Weak Fiat–Shamir**: omitting the statement from the transcript gives advantage 1 (cslib-frontier `weakFiatShamir_missingStatement_advantage_one`); zkc refuses protocols where a message reaches a transcript role "without being absorbed". For this project: verifying key, public inputs and accumulator must be shown to be absorbed.
- **Batching without independent randomness**: PlonKup's merged grand products allow cross-cancellation; cslib-frontier's `CommitBeforeBatch` witness shows the bound fails if openings are chosen after the batching challenge.
- **LogUp**: characteristic wrap-around (ArkLib counter-example; cslib-frontier advantage-1 witnesses; S-two "counts are only valid if sums stay below the field characteristic"), poles and `0⁻¹ = 0`, duplicate table entries, and a bad set that had to be restricted (S-two).
- **Permutation**: dropping `Z(1) = 1` or using colliding coset shifts gives advantage 1 (cslib-frontier).
- **Composition**: a second-stage bound that depends on a hidden trapdoor or an eagerly sampled random function is not justified by a naive sequential-composition theorem (ArkLib).
- **Type-level guarantees must be discharged by the commitment** — for KZG, the degree bound of every oracle (ArkLib 04).
- **Paper proofs do not transfer verbatim**: Rothmann had to change the KZG hiding reduction; Palak–Haines report "clarifying various issues in the original claims"; Bailey–Miller found published soundness arguments "misleading" in places; the Dilithium EasyCrypt work fixed a gap in the paper proof.
- **Symmetric vs asymmetric pairings**: Rothmann's result is for symmetric pairings; BLS12-381 needs the two-source-group model (ArkLib/VCVio).

*Trust boundaries*
- "The model is the trust boundary" (EthLib on Keccak); "No theorem covers the code that runs, the C boundary, or timing" (EthLib KZG); Nethermind trusts a hand-written Yul model, precompile models and a transpiler, with no gas; leanVM: "The Rust verifier and prover are tested against the Lean, not proved equal to it" and "Recursion composes" is an assumption. Each project that is taken seriously ships an explicit list of such gaps.
- Lean-specific: definitions using `partial`/`while` are opaque to the kernel and cannot be reasoned about (EthLib `check-decls`).

*What took longest / what hurt*
- Nethermind: "roughly 2.5 months" for the refinement proof alone, including learning the tool and building the Yul model.
- Bailey–Miller: the Lean 3 → Lean 4 transition stalled the project; proof scripts "at least several seconds" each because of Gröbner bases.
- Rust-to-Lean pipeline (arXiv 2605.30106): "Lean 4 toolchain drift and Aeneas/Hax extraction limits".
- ArkLib: API churn (legacy layer being deleted; SR game replaced within weeks) — pin deliberately and budget for re-pins.
- S-two: the LogUp "probabilistic argument is subtle"; the partitioning design was redone.
- Halva: configuration parameters of halo2 circuits cannot stay symbolic without reasoning about Rust.
- Otherwise, effort figures were not reported by the projects I read.
