# Security of the Reference verifier: specification

Status: draft for review. Base: `41295e8a`. Companion documents: the plan
([SECURITY-PLAN.md](SECURITY-PLAN.md)), the per-layer chapters in [security/](security/), the
research reports in [security/research/](security/research/), and the compiled skeleton in
[../security/](../security/).

This document says **what is to be proved about the Reference verifier as a proof system**, in
words and in Lean 4, and what each statement rests on. The existing [SPEC.md](SPEC.md) proves that
the deployed contract decides as the Reference verifier does. Nothing in it says that the
Reference verifier is a sound verifier of anything. This document fills that gap.

## 0. How to read this document

| You want | Read |
|---|---|
| The claims in one page | §1 |
| What you decided, and what I decided for you to veto | §2 |
| The verifier as a protocol: messages, challenges, checks | §3 |
| What is assumed, and what stays trusted | §4 |
| The definitions every statement uses (circuit, relation, key, bad sets) | §5 |
| How the theorems fit together | §6 |
| The headline statements in Lean | §7 |
| One argument in detail (statements, proof sketch, error) | the chapter of [security/](security/) named in §6.2 |
| Whether a statement can be vacuous | §8 |
| Which check of the verifier is covered by which lemma | §9 |
| What the research found that you should know about the verifier | §10 |

Three marks are used on Lean text:

- **[compiled]**: the text is copied from the skeleton and type-checks against the Reference
  verifier at `41295e8a`. Its proof is `sorry` unless marked **[proved]**.
- **[sketch]**: not yet compiled; the names and the shape are fixed, the binders may move.
- **[proved]**: checked by Lean with no `sorry` in its closure.

A term in **bold** at first use is defined in §11 (to be added to [../GLOSSARY.md](../GLOSSARY.md)).

## 1. What is to be proved

The object of every theorem is the executable Lean function
`Midfall.Reference.verify E H F params vk inst π : Except Fault Unit`
(`Midfall/Reference/Verdict.lean:88`), the port of the Rust verifier. It is not a model written
for the purpose.

| # | Claim, in words | Kind |
|---|---|---|
| T1 | **Refinement.** `Reference.verify` returns `ok` exactly when the proof bytes decode to the scheduled messages and an **abstract verifier**, stated on field and group elements only, accepts those messages with the challenges the hash chain derives. | exact equivalence, every hash |
| T2 | **Verifier-side completeness.** For any polynomials that satisfy the protocol's identities, with commitments and evaluations computed from them, every check of `Reference.verify` passes. No prover is modelled. | implication, every hash; the guard against "the verifier rejects everything" |
| T3 | **Deterministic soundness core.** If `Reference.verify` accepts a proof whose group elements come with coefficients over the setup, then the table read off those coefficients satisfies the circuit, or one of eleven named challenges lies in a small set fixed before that challenge was derived, or the setup's secret is a root of an explicit non-zero polynomial. | implication, every hash, every setup secret; no probability |
| T4 | **Knowledge soundness.** In the algebraic group model with the hash as a random oracle, an adversary making `Q` hash queries makes `Reference.verify` accept a statement whose extracted witness is wrong with probability at most an explicit bound. | probability bound with a named reduction |
| T4′ | **Plain corollary.** For a key with no user challenge, T4 is knowledge soundness for an NP relation. | corollary |
| T5 | **Deferred-check soundness of the accumulator.** If a folded accumulator passes the final pairing check, every folded claim passes its own, except when the folding scalar lies in a small set. | counting, then probability |
| T6 | **Depth-bounded recursion.** If each level's circuit enforces "the accumulator is the fold of the inner claims" and each level's proof system is knowledge sound, then an accepted depth-`d` chain unrolls to `d` valid steps, with error the sum of the per-level errors. | conditional; hypotheses named |
| T7 | **Contract corollary.** If the deployed contract returns `true`, then T3's conclusion holds for the public inputs the calldata carries, or two failing pairing checks cancel (the existing exclusion A3). | composition with [SPEC.md](SPEC.md) |
| T8 | **Non-vacuity.** A toy circuit, key, setup and proof on which `Reference.verify` returns `ok`, checked by Lean's kernel; and for each hypothesis a counterexample showing the theorem fails without it. | examples |

Per-argument lemmas, each a count of bad challenges, sit under T3: custom gates, the trash
argument, the permutation argument, the LogUp lookup argument, the combination by powers of `y`,
the quotient check at `x`, the linearisation, and the four challenges of the multi-point opening.

**Out of scope, by your decision:** completeness of the prover and zero knowledge. They are
properties of the prover. T2 is kept because without it T3 and T4 are true of a verifier that
rejects everything.

**Not claimed:** security against an adversary that is not algebraic; security when the setup
secret is known; anything about the Rust code beyond what the port audit already covers; that
Keccak-256 behaves as a random oracle; that the recursion heuristic of T6 holds.

## 2. Decisions

### 2.1 Yours

| # | Question | Your answer |
|---|---|---|
| U1 | Object of the theorems | `Reference.verify` itself, with an abstract protocol underneath and a refinement theorem |
| U2 | Soundness notion | Non-interactive knowledge soundness, algebraic group model and random oracle, concrete bound, in layers |
| U3 | Prover completeness, zero knowledge | Out |
| U4 | Guard against vacuity | Verifier-side completeness, plus accepted proofs |
| U5 | Accumulator | In scope: deferred-check soundness and a depth-bounded recursion theorem, with the hash-in-circuit heuristic and "the outer circuit enforces the fold" as named hypotheses |
| U6 | Challenges read by gates | The general relation, plus the plain NP corollary for keys with none |
| U7 | Link from key to circuit | A predicate `KeyOf`, no port of key generation; shown satisfiable on a toy circuit |
| U8 | Libraries | ArkLib and VCVio notions; no theorem whose proof closure contains `sorry`; a pin bump is allowed if it buys proved theorems |
| U9 | Deliverable | This specification, the plan, and a Lean skeleton whose statements type-check against the real Reference verifier |

### 2.2 Mine, for you to overturn

Each is logged in [SECURITY-PLAN.md](SECURITY-PLAN.md) §3 with its reason.

| # | Decision | Why |
|---|---|---|
| S1 | The skeleton is its own Lake package, `formal/security/`, on the pattern of `formal/extraction/lean`. | `tools/gates.py` forbids `sorry` under `formal/Midfall` and fingerprints `Midfall/Spec` and `Midfall/Reference`. |
| S2 | Soundness is split into a deterministic core (T3) and a probability wrapper (T4). | Every existing statement is "for every hash". T3 keeps that form and composes with the contract theorems by modus ponens. It also puts all of the mathematics where no probability library is needed. |
| S3 | Every per-round error is a **count** of bad challenge values, never a probability. | Challenges are a 256-bit digest reduced modulo `r` (not uniform) and some are cut to 128 bits. A count holds for any distribution; one lemma turns counts into probabilities. |
| S4 | T3 is proved for the zero-safe verifier and `Reference.verify` gets it as a corollary. | The contract accepts some calls on which the Rust verifier panics (exclusion A1). `SoundDespiteFailuresZeroSafe` is the statement the existing work tells you to rely on. |
| S5 | The truncated batching weights enter the bound as a **defined number** `batchErr`, not as a hypothesis. | See §10.1. No proof is known that the number is small for three or more terms. A defined number cannot make a theorem vacuous; an unproved hypothesis can. |
| S6 | The hardness term is the advantage of a named reduction in a root-finding game on the setup, stated as an inequality. | ArkLib proves its hardness assumptions false when quantified over all adversaries. An inequality with an explicit reduction has no such defect. |
| S7 | The extractor is straight-line: it reads coefficients and evaluates. No rewinding, no forking lemma. | This is what the algebraic group model permits. It removes expected-time machines from the formalisation. |
| S8 | The Fiat-Shamir step is proved locally for the hash chain this verifier uses. | No published theorem and no ArkLib theorem covers a single-hash chain with no labels (§10.3). |
| S9 | The pin of ArkLib stays at `608f550b` for the skeleton. Moving it is a gated task of the plan. | Upstream has since proved KZG extraction in the algebraic group model and a Fiat-Shamir theorem, but for uniform challenges and whole-prefix hashing, and it gives no compatibility guarantee. |
| S10 | T6 is conditional on per-level soundness errors given as hypotheses, not derived from T4. | An adversary built from an extractor is not algebraic, so T4 does not apply below the top level. No paper proves recursion in the algebraic group model. GT20 §7: when a statement contains group elements the prover did not produce, extraction in the algebraic group model needed one rewinding and lost a square root. |
| S11 | `Features` stay a parameter where the proof does not fork. Two named profiles get corollaries: the deployed one (truncated challenges on) and the untruncated one. | The Nightfall build enables truncation; the untruncated profile is the one with a complete proof. |
| S12 | `E.dummyQueries = false` and `F.committedInstances = true` are hypotheses. | They are the deployed values and each changes the protocol. |
| S13 | The unused `VerifyingKey.WellFormed` is not used. `KeyOf` is new. | Its field `singlePhase` forbids user challenges, against U6, and no theorem uses it. |

## 3. The verifier as a protocol

The full walk, with file and line for every step in Lean and in Rust, is
[security/research/01-protocol-walk.md](security/research/01-protocol-walk.md). This section
keeps what the statements need.

### 3.1 The function

```lean
-- Midfall/Reference/Verdict.lean:88   [compiled: quoted]
def Reference.verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit
```

It is generic in the prime `p`, in three groups of order `p` with a bilinear map
(`AdmissiblePairing G₁ G₂ Gₜ`), in the point codec (`E.g1`) and in the hash
(`H : Bytes → H256`). It returns `ok` when three things hold: the walk over the proof finishes
with no error and no panic; no proof byte is left; the final pairing check passes.

It hard-codes one proof, one committed instance column whose commitment is the identity, and one
column of public inputs `inst`. So every accepting run has `vk.cs.numInstanceColumns = 2`.

**What is a free input in Lean and fixed in deployment.** `params` is three unrelated `G₂`
points; the domain record of the key is fourteen unrelated fields; `E.delta`, `E.field` and the
codec are parameters; `vk.transcriptRepr` is a field never recomputed. Each becomes a hypothesis
(§5.5, §5.6). The setup's `G₁` powers are not an input of the verifier at all: their number `N`
is a parameter of the security statements, and every degree bound uses `N`, since the verifier
checks no degree.

### 3.2 Messages and challenges

`P` is the number of advice phases. A row is one round: the prover's message, then the
challenge the verifier derives.

| Round | Prover sends | Verifier derives |
|---|---|---|
| 1 to `P` | advice commitments of the phase | the user challenges of the phase |
| `P`+1 | nothing | `θ` |
| `P`+2 | one multiplicity commitment per lookup | `β`, then `γ` |
| `P`+3 | permutation products; per lookup the helper commitments and the accumulator | the trash challenge |
| `P`+4 | one commitment per trash argument | `y` |
| `P`+5 | quotient pieces | `x` |
| `P`+6 | every evaluation | `x1`, then `x2` |
| `P`+7 | `f_com` | `x3` |
| `P`+8 | one evaluation per point set | `x4` |
| `P`+9 | the opening point `pi` | nothing |

### 3.3 The hash chain

The transcript keeps a byte string. Absorbing appends a fixed-width encoding (32 bytes for a
scalar, 128 for a point). Deriving a challenge hashes the string, replaces the string by the
32-byte digest, and returns the digest reduced modulo `p`. So, with `A_k` the bytes absorbed
before challenge `k`:

    d_0 = empty,    d_k = H(d_(k-1) ‖ A_k),    c_k = d_k mod p.

Three consequences shape the statements.

1. **It is a chain, not a hash of the prefix.** Challenge `k` depends on earlier messages only
   through 32 bytes. There is no label, no domain separator and no round counter. Two challenges
   with nothing absorbed between them (`β` then `γ`; `x1` then `x2`) give `d_(k+1) = H(d_k)`.
2. **Challenges are not uniform.** For BLS12-381, each field element has two or three digests
   mapping to it, so its probability is at most `3 / 2^256`, about `1.36 / r`.
3. **Some values are cut to 128 bits** when `F.truncatedChallenges` is on (it is, in the
   deployed build): `x3` itself, and each batching weight derived from `x1` and from `x4`
   (§10.1). `x2`, `θ`, `β`, `γ`, the trash challenge, `y`, `x` and the user challenges are
   never cut.

### 3.4 The checks

All polynomial identities are folded into one opening claim. The proof carries no evaluation of
the quotient. The verifier builds one commitment, the linearisation,

    Lin = (1 - x^n) · Σ_i (x^(n-1))^i · [h_i]  +  Σ_c a_c · [fixed_c],

and claims that it opens at `x` to a value computed from the evaluations it read. That claim
joins the list of opening claims, and the multi-point opening reduces the whole list to one
pairing equation. So **the only equation the verifier checks is the final pairing equation**;
everything else is arithmetic that prepares its two sides, and panics or errors on malformed
input.

## 4. Model, assumptions, and what stays trusted

### 4.1 The model

| Item | Choice | Where it enters |
|---|---|---|
| Groups | Any `G₁ G₂ Gₜ` of prime order `p` with `AdmissiblePairing`. BLS12-381 is one instance; a toy instance where a group element is a scalar is another. | every statement |
| Setup | A secret `τ`. The setup is `[τ^i]₁` for `i < N`, `[1]₂` and `[τ]₂`. `params` must be `ofParams [1]₂ [τ]₂`. | T2 to T6 |
| Algebraic adversary | Each `G₁` element the adversary outputs, in the proof or inside a hash query, comes with coefficients over the `N` setup elements. This is the asymmetric algebraic model of GWC19 §2.2 for a type-3 pairing: a `G₁` output is represented over `G₁` elements only. The key's `G₁` elements are commitments to public polynomials (`KeyOf`), so the setup is enough as a basis (FKL Definition 2.1; GT20 Figure 3). | T3 takes the coefficients as data; T4 puts them in the adversary's type |
| Hash | T1, T2, T3, T5: any function `Bytes → H256`. T4: a uniformly random function, queried at most `Q` times. | T4 |
| Hardness | The adversary is given the setup and must output a non-zero polynomial of degree at most `N` that vanishes at `τ`. Root finding turns a win into `τ`, so the game is no easier than the discrete-logarithm problem given `N` powers in `G₁` and `[τ]₂` (GWC19 Lemma 2.2, proof; FKL Theorem 7.2, proof). The reduction is randomised, cited, not formalised. GT20's two-sided `q`-dl is a different problem and is not the one meant. | T4 only |

### 4.2 What stays trusted after all proofs

| Trusted | Why it cannot be proved here |
|---|---|
| The algebraic group model | It is a restriction on adversaries. It is stated in the type of the adversary, so a reader can see exactly what it grants. It is the asymmetric form, which needs a type-3 pairing (BLS12-381 is one). FKL state the model for one group; with a symmetric pairing the basis would include `G₂` elements (GT20 footnote 6). |
| The random-oracle model for Keccak-256 | A property of a concrete hash function. |
| Hardness of the root game on BLS12-381 | A computational assumption. It appears as an advantage term, never as a hypothesis that could be false. |
| That the setup secret is unknown and the setup well formed | A property of a ceremony. T8 shows that with a known secret a forgery is one division. |
| That the port is the Rust verifier | The existing port audit ([port-audit.md](port-audit.md)) and corpus tests. |
| `KeyOf circuit vk` for the deployed key | No port of key generation (U7). It is a hypothesis; T8 shows it can hold. |
| The value of `batchErr` for three or more terms | Open mathematics (§10.1). The theorems hold with the number as it is; only the numeric bound for the deployed profile depends on it. |
| T6's two hypotheses | Stated as hypotheses (U5, S10). |

## 5. The definitions every statement uses

These live in `security/MidfallSecurity/Core/`. They are the trusted part of the skeleton: a
wrong definition here makes a true theorem say the wrong thing. Each has a decidable or proved
example in `Core/Examples.lean`.

### 5.1 Counting bad challenges

```lean
/-- `bad` holds of at most `d` values. Every per-round lemma has this form (decision S3). -/
def AtMost {α : Type*} (bad : Set α) (d : ℕ) : Prop := bad.encard ≤ d          -- [sketch]
```

A lemma of the form `AtMost (badθ prefix) d` says: once the prefix is fixed, at most `d` values
of the challenge help a cheating prover. `prefix` is an argument of `badθ`, so a bad set cannot
depend on anything derived later. That is the round-by-round structure, enforced by types.

### 5.2 The challenge sampler

```lean
/-- The most digests that map to one field element: `⌈2^256 / p⌉`. Three for BLS12-381. -/
def digestMult (p : ℕ) : ℕ := (2 ^ 256 + p - 1) / p                               -- [sketch]
theorem card_frOfDigest_fibre_le (c : Fr p) :
    AtMost {d : H256 | frOfDigest d = c} (digestMult p)                            -- [sketch]
/-- From a count to a probability: a uniform digest lands in `bad` with probability at most
    `d · digestMult p / 2^256`. -/
theorem prob_digest_mem_le {bad : Set (Fr p)} {d : ℕ} (h : AtMost bad d) : …      -- [sketch]
```

### 5.3 The batching weights and `batchErr`

```lean
/-- The weights with which the opening batches `n` claims under challenge `c`: the powers of
    `c`, each cut to 128 bits when the feature is on. -/
def batchWeights (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) : Array (Fr p)
/-- The largest number of challenges that send one non-zero vector of errors to zero.
    A defined number, not a hypothesis (decision S5). -/
noncomputable def batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ) : ℕ :=
  ⨆ e : {e : Fin n → Fr p // e ≠ 0},
    Set.ncard {c : Fr p | ∑ j, (batchWeights F fc c n).getD j 0 * e.1 j = 0}
theorem batchErr_powers (h : F.truncatedChallenges = false) : batchErr F fc n ≤ n - 1
theorem batchErr_two (h : F.truncatedChallenges = true) :
    batchErr F fc 2 ≤ (p + 2 ^ 128 - 1) / 2 ^ 128                                 -- [sketch]
```

### 5.4 Circuit, assignment, relation

A **circuit** is the constraint system of the key together with the data that the key only
commits to: the fixed columns and the permutation.

```lean
structure Circuit (F : Type) where                                                -- [sketch]
  cs    : ConstraintSystem F          -- gates, queries, lookups, trash arguments, column counts
  k     : ℕ                           -- the table has n = 2^k rows
  ω     : F                           -- a primitive n-th root of unity
  δ     : F                           -- separates the columns of the permutation argument
  fixed : ℕ → ℕ → F                   -- fixed column, row; selectors included
  σ     : ℕ × ℕ → ℕ × ℕ               -- (permutation column, row) ↦ the cell it must equal

structure Assignment (F : Type) where
  advice : ℕ → ℕ → F                  -- advice column, row
```

Rows are taken modulo `n`. The **usable rows** are `0 .. n - (b + 1) - 1` with
`b = cs.blindingFactors`; the last usable row is excluded from lookups and copy constraints
exactly as the Rust does (the earlier attempt on `formal/baseline` had this off by one, see
§10.6).

```lean
/-- The value of an expression on row `i`: queries read the table at the rotated row, a
    challenge node reads `chal`, the public-input column reads `inst` on its first rows and
    zero after, the committed instance column reads zero. -/
def Circuit.denote (C : Circuit F) (chal : Array F) (inst : Array F) (w : Assignment F)
    (i : ℕ) : Expression F → F

structure Circuit.Satisfied (C : Circuit F) (chal inst : Array F) (w : Assignment F) : Prop where
  gates  : ∀ g ∈ C.cs.gates, ∀ P ∈ g.polys, ∀ i < C.n, C.denote chal inst w i P = 0
  copies : ∀ c, c ∈ C.permCells → C.cell inst w (C.σ c) = C.cell inst w c
  lookup : ∀ L ∈ C.cs.lookups, ∀ i < C.usable, C.denote chal inst w i L.selector = 1 →
             ∀ ins ∈ L.inputExpressions, ∃ j < C.usable,
               ins.map (C.denote chal inst w i) = L.tableExpressions.map (C.denote chal inst w j)
  trash  : ∀ T ∈ C.cs.trashcans, ∀ i < C.n, C.denote chal inst w i T.selector = 1 →
             ∀ e ∈ T.constraintExpressions, C.denote chal inst w i e = 0
```

The number of public inputs is **not** part of the relation. The verifier does not bound it, and
more than `n` inputs alias modulo `n` (§10.7). So `inst.size ≤ C.n` is a hypothesis of T3 and T4
on the statement, never a conclusion.

Four points a reviewer should check here, each the subject of a finding in §10:

- gates and trash constraints hold on **all** `n` rows, copies and lookups on the usable rows;
- a lookup row counts only when its selector equals `1`, and a trash row only when its selector
  equals `1`: other values leave the row free;
- `chal` holds the values the transcript derived. The relation is "satisfied at these
  challenge values" (U6). With `cs.numChallenges = 0` it does not mention `chal`: that is the
  plain NP relation of T4′;
- the witness is the advice table only. Fixed columns and the permutation belong to the circuit.

### 5.5 The key: `KeyOf`

```lean
/-- `vk` is the key of circuit `C` under the setup secret `τ`. -/
structure KeyOf (C : Circuit (Fr p)) (τ : Fr p) (N : ℕ) (vk : VerifyingKey (Fr p) G₁) : Prop where
  cs        : vk.cs = C.cs
  domain    : DomainOk vk.domain C.k C.ω            -- n = 2^k, ω of exact order n, the inverses
  degree    : vk.csDegree = C.cs.degree
  fixed     : ∀ c, vk.fixedCommitments[c]? = some (commit τ (C.fixedPoly c)) …
  sigma     : ∀ j, vk.permutation.commitments[j]? = some (commit τ (C.sigmaPoly j)) …
  fits      : every committed polynomial has degree < N
  shape     : KeyShape vk                            -- sizes agree, indices in range (below)
  selectors : SelectorsLinear C                      -- §10.2
  queries   : QueriesConsistent C.cs                 -- a query's index names its column and rotation
  boolean   : LookupSelectorsBoolean C               -- §10.4
  perm      : PermutationOk C                        -- σ is a permutation of the usable cells;
                                                     -- δ ≠ 0 and the cosets δ^j·H are disjoint;
                                                     -- no permutation column is a simple selector
  char      : C.usable * maxLookupInputs C < p       -- LogUp's characteristic bound
```

`commit τ f` is `[f(τ)]₁`. `KeyOf` depends on `τ` because a commitment does. It does not
constrain `vk.transcriptRepr`: for a fixed key that value is a constant prefix of the first hash
input and soundness does not use it. No statement here claims that the key is bound by the
transcript (§10.5).

### 5.6 The environment and the setup

```lean
structure EnvOk (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) : Prop where
  small     : p ≤ 2 ^ 256
  codec     : Midfall.Assumptions.G1CodecLaws E.g1
  dummy     : E.dummyQueries = false
  committed : F.committedInstances = true
def SrsOf (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) : Prop :=
  params = ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)
```

### 5.7 Coefficients: the data the algebraic model supplies

```lean
/-- Coefficients for one `G₁` element over the setup `[τ^i]₁, i < N`. -/
structure Rep (τ : Fr p) (N : ℕ) (Q : G₁) where
  poly : (Fr p)[X]
  deg  : poly.natDegree < N
  eq   : Q = commit τ poly
/-- Coefficients for every `G₁` message of a proof. -/
def Reps (τ : Fr p) (N : ℕ) (ms : List (Msg (Fr p) G₁)) : Type
/-- The extractor: the advice polynomials, read on the domain. Straight-line (decision S7). -/
def extract (C : Circuit (Fr p)) (vk) (ms) (ρ : Reps τ N ms) : Assignment (Fr p)
```

### 5.8 The challenges of a run

```lean
structure Challenges (F : Type) where
  user : Array F
  θ β γ trash y x x1 x2 x3 x4 : F
/-- The challenges the hash chain derives from the public inputs and the messages. -/
def Abs.challenges (H : Hash) (E) (F : Features) (vk) (inst) (ms) : Challenges (Fr p)
```

## 6. Architecture

### 6.1 The chain of theorems

```
                      bytes π                      Reference.verify … = .ok ()
                         │ T1 refinement (exact, every H)                │
                         ▼                                               │ T2 completeness
   messages ms, challenges = Abs.challenges H …, Abs.Accepts            ◄┘ (polynomials ⟹ accept)
                         │ coefficients ρ (algebraic model)
                         ▼
   pairing step:   final equation in G₁  ⟹  polynomial identity, or τ is a root of E ≠ 0
                         │
   opening layer:  x4, x3, x2, x1 not bad  ⟹  every claimed evaluation is the true one
                         │
   quotient layer: x, y not bad            ⟹  every identity vanishes on the domain
                         │
   arguments:      trash, γ, β, θ not bad  ⟹  gates, copies, lookups, trash hold on the rows
                         ▼
   T3:  Satisfied (extract ρ)  ∨  some challenge in its bad set  ∨  E(τ) = 0, E ≠ 0
                         │ random oracle, Q queries, hash-chain bookkeeping, root game
                         ▼
   T4:  Pr[accept ∧ ¬Satisfied]  ≤  (Q + k)·ε  +  chain(Q, k)  +  Adv_root(B)
```

### 6.2 Layers, files, chapters

| Layer | Skeleton directory | Chapter | Research |
|---|---|---|---|
| Core definitions (§5) | `Core/` | this document | 13 |
| A. Abstract verifier and refinement (T1) | `Abstract/` | [security/A-refinement.md](security/A-refinement.md) | 01 |
| B. Gates, trash, `y`, quotient at `x`, linearisation | `Piop/Vanishing/` | [security/B-gates-trash-quotient.md](security/B-gates-trash-quotient.md) | 04 |
| C. Permutation argument | `Piop/Permutation/` | [security/C-permutation.md](security/C-permutation.md) | 02 |
| D. LogUp lookup argument | `Piop/Logup/` | [security/D-logup.md](security/D-logup.md) | 03 |
| E. Multi-point opening and the pairing step | `Opening/` | [security/E-opening.md](security/E-opening.md) | 05 |
| F. Assembly: T2 and T3 | `Core/`, `Sound/`, `Complete/` | [security/F-assembly.md](security/F-assembly.md) | 01, 11 |
| G. Games: T4 | `Game/` | [security/G-games.md](security/G-games.md) | 07, 11 |
| H. Accumulator and recursion: T5, T6 | `Accumulator/` | [security/H-accumulator.md](security/H-accumulator.md) | 06 |
| I. Non-vacuity: T8 | `Witness/` | [security/I-nonvacuity.md](security/I-nonvacuity.md) | 13, 12 |

Each chapter has the same seven parts: what the verifier computes (file and line); the relation
or predicate at stake; the statements in Lean; the proof in prose with the error term; the proof
sketch in Lean; what the statement needs from `KeyOf`; the checks against vacuity.

### 6.3 The bad sets, in the order of the rounds

Each row is one disjunct of T3. "Fixed before" is what the bad set may depend on; the type of the
bad-set function enforces it. `N` is the setup length, `n` the number of rows, `u` the number of
usable rows, `m` the number of identities. Counts are the ones the research derived; each chapter
states and proves its own, and §7.3 uses the chapter's.

| Challenge | Bad when | Fixed before | Count (to be confirmed by the chapter) | Chapter |
|---|---|---|---|---|
| `θ` | two different tuples of a lookup compress to the same value on a violating row | advice, fixed columns | `(w - 1)·u` per lookup, `w` the tuple width | D |
| `β` | LogUp: a pole, or a root of the numerator polynomial of a violated lookup. Permutation: the polynomial in `γ` vanishes identically | advice, multiplicities | LogUp `2·u·(K + 1) - 1` per lookup, `K` inputs per row; permutation `M·u - 1` (`Piop.Permutation.atMost_badBeta`) | C, D |
| `γ` | root of the permutation polynomial for this `β` | advice, `β` | at most `2·M·u - 1`, `M` permutation columns | C |
| trash | root of `Σ r^(k-1-i)·C_i(row)` for a violating selected row | advice | `k - 1` per trash argument | B |
| `y` | root of the fold of the identities at a violated row | everything committed before the quotient | `m - 1` | B |
| `x` | in the domain, or a root of `Σ y^(m-1-j)·I_j - (X^n - 1)·h` | quotient pieces | `n` plus the degree bound in `N` | B |
| `x1` | a wrong claim inside a point set is cancelled by the batching weights | all evaluations | `(sets × points)·batchErr` | E |
| `x2` | wrong claims in different point sets cancel | all evaluations | `sets - 1` for one chosen witness point (BDFG Claim 3.2; GWC19 Claim 4.6(2)); the compiled `Opening.atMost_bad2` now proves `sets - 1` (`bad2` on the chosen witness `Opening.Grouped.witness2`, proposal C1 in `security/statement-changes.md`, applied). T4 does not move: its per-round term uses the largest count (`x3`) | E |
| `x3` | root of the opening identity; counted on the raw challenge before the 128-bit cut | `f_com` | `(N + t)·⌈p / 2^128⌉` when cut, `N + t` otherwise | E |
| `x4` | the final batch cancels a wrong value | the evaluations at `x3` | `batchErr (sets + 1)` | E |
| setup secret | `E(τ) = 0` for the explicit `E ≠ 0` of degree at most `N` | nothing: this is the hardness term | reduction to the root game | E, G |

## 7. The headline statements

These are in `security/MidfallSecurity/Statements.lean` as definitions of propositions, in the
house form: every binder explicit, no proof in the file. Until the skeleton's assembly layer
compiles they are marked **[sketch]**; the compiled text replaces them.

**Compiled, crude form (2026-12-24).** `Statements.lean` compiles against the real Reference.
It states T1 (`Statements.Refinement`), T2 (`VerifierComplete`), T3 on the zero-safe verifier and
on `Reference.verify` (`SoundCore`, `SoundCoreReference`), T4 and T4′ (`KnowledgeSound`,
`KnowledgeSoundPlain`), T5 (`DeferredCheckSound`), T6 (`IvcDepthBounded`), T7
(`ContractSoundCore`, from `ZeroSafe.Accepts`) and T8 (`JointWitness`, `KnownSecretForgery`).
Core's definitions are used directly: `Circuit`, `Assignment`, `Circuit.n`,
`Circuit.Satisfied`, `Circuit.ChallengeFree`, `KeyOf C F τ N vk`, `EnvOk`, `DeltaOf`, `SrsOf`,
`Reps`, `extract`, `Challenges`. The notions of the layers above Core (the derived challenges,
the abstract verifier, the bad sets, `errPoly`, the honest polynomials of T2, the games) are the
fields of one record, `Layers`, so these parts say nothing about the real definitions until
`Layers.ofLayers` fills every field: that is the first task of the assembly. Two changes from
§5 came with Core: `KeyOf` takes the features, and the hypothesis `DeltaOf E C`
(`E.delta = C.δ`) is new, since nothing else tied the verifier's `δ` to the circuit's. T5 already uses no field: it is stated on `KzgAcc.accumulate` and
`KzgAcc.check` of the Reference. T6 is still only a shape: its level relation and hypotheses
are parameters.

### 7.1 T1: refinement

```lean
/-- **In words.** The Reference verifier returns `ok` on proof bytes `π` exactly when `π` is the
    wire form of a list of messages with the kinds the key prescribes, and the abstract verifier
    accepts those messages under the challenges the hash chain derives.
    **Does not say** that the abstract verifier is sound: that is T3. -/
def Statements.Refinement : Prop :=                                              -- [sketch]
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params) (vk) (τ : Fr p),
    EnvOk E F → SrsOf τ params → KeyShape vk F → DomainOk vk.domain →
    ∀ (inst : Array (Fr p)) (π : Bytes), inst.size < 2 ^ 31 →
      (Reference.verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
        ∃ ms, π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
          Abs.Accepts E F vk τ (Abs.challenges H E F vk inst ms) inst ms)
```

There is no excluded event. The verifier's own conditions on proof data (no zero lookup
denominator, `x3` not an opening point, no repeated query) are conjuncts of `Abs.Accepts`.
Soundness drops them; completeness assumes them. The same statement holds for the zero-safe
verifier with the first conjunct removed.

### 7.2 T2: verifier-side completeness

```lean
/-- **In words.** Take any polynomials for the advice columns and the argument columns, and a
    quotient, such that every identity of the protocol holds as a polynomial identity at the
    challenges the chain derives. Build the proof from them: commitments `[f(τ)]₁`, true
    evaluations, the opening polynomials. Then the Reference verifier returns `ok`, provided the
    challenges avoid the verifier's own failure points.
    **Does not say** that such polynomials exist for a satisfying assignment (that is the
    prover's completeness, out of scope), except for the toy circuit of T8. -/
def Statements.VerifierComplete : Prop :=                                        -- [sketch]
  ∀ E H F params vk τ N (C : Circuit (Fr p)) inst (hp : HonestPolys C N),
    EnvOk E F → SrsOf τ params → KeyOf C τ N vk →
    let ms := hp.messages τ
    let ch := Abs.challenges H E F vk inst ms
    hp.IdentitiesHold ch inst → NoFailurePoint C ch hp →
      Reference.verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok ()
```

`NoFailurePoint` is `x^n ≠ 1`, no zero lookup denominator, `x3` outside the opening points. The
statement is for every hash, and its hypotheses are satisfiable for every hash on the toy
circuit, so it cannot be vacuous for lack of a suitable hash.

### 7.3 T3: the deterministic soundness core

```lean
/-- **In words.** Fix a circuit, a setup secret and the key of the circuit under that setup. Take
    any hash, any public inputs, any proof whose `G₁` elements come with coefficients over the
    setup. If the verifier accepts, then the advice table read off the coefficients satisfies the
    circuit at the challenge values the chain derived; or one of the challenges lies in its bad
    set; or the setup secret is a root of the explicit non-zero polynomial `errPoly`.
    **Does not say** how likely the last two cases are: T4 does. -/
def Statements.SoundCore : Prop :=                                               -- [sketch]
  ∀ E H F params vk τ N (C : Circuit (Fr p)),
    EnvOk E F → SrsOf τ params → KeyOf C τ N vk →
    ∀ inst ms (ρ : Reps τ N ms), inst.size ≤ C.n →
      ZeroSafe.verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () →
        let ch := Abs.challenges H E F vk inst ms
        C.Satisfied ch.user inst (extract C vk ms ρ)
        ∨ BadChallenge C F N inst (polysOf ρ) ch
        ∨ (errPoly C F vk inst ms ρ ch ≠ 0 ∧ (errPoly C F vk inst ms ρ ch).eval τ = 0)

/-- Some challenge lies in the bad set that the earlier rounds determine. -/
inductive BadChallenge … : Prop
  | theta | beta | gamma | trash | y | x | x1 | x2 | x3 | x4      -- one constructor per row of §6.3

/-- Each bad set is small: the counts of §6.3. -/
def Statements.BadSetsSmall : Prop := …
```

Corollary for `Reference.verify` on bytes, by T1's wire lemma and
`zeroSafe_accepts_of_accepts`: the same conclusion from
`Reference.verify E H F params vk inst π = .ok ()`.

Why the statement is not vacuous, and not trivially true:

- It holds for every `τ`, including a known one. With a known `τ` a forger makes the third
  disjunct true (T8 exhibits it). So the third disjunct is necessary.
- The first disjunct names the extracted table. It is not "some table exists".
- The bad sets are functions of the prefix and are small by `BadSetsSmall`. A bad set equal to the
  whole field would make T3 trivial; the counts forbid that.
- The hypotheses hold together on the toy instance of T8, where the verifier accepts.

### 7.4 T4: knowledge soundness

```lean
/-- **In words.** Sample the setup secret and a random oracle. Give an algebraic adversary the
    setup and the key, and at most `Q` oracle queries. The probability that it outputs public
    inputs and a proof that the Reference verifier accepts while the table extracted from its
    coefficients does not satisfy the circuit is at most the bound.
    **Does not say** anything about an adversary that is not algebraic, nor that the root game
    is hard. -/
def Statements.KnowledgeSound : Prop :=                                          -- [sketch]
  ∀ (C : Circuit (Fr p)) (N Q : ℕ) (vkOf : Fr p → VerifyingKey (Fr p) G₁) E F,
    EnvOk E F → (∀ τ, KeyOf C τ N (vkOf τ)) →
    ∀ A : AlgebraicProver C N Q,
      Pr[ksExperiment C N E F vkOf A]
        ≤ (Q + rounds C) * roundError C F N + chainError Q (rounds C) + Pr[rootGame N (reduce A)]
```

with

    roundError = digestMult p · (largest count of §6.3) / 2^256,
    chainError = c · (Q + k)² / 2^256      (collisions among chain digests; `c` fixed in chapter G).

`Pr[rootGame N (reduce A)]` is the probability that the named reduction, which runs `A` once
and reads its coefficients, outputs a non-zero polynomial of degree at most `N` vanishing at the
secret. T4′ is T4 for `C.cs.numChallenges = 0`, where `Satisfied` does not read the challenges.

A sharper form charges each query its own round's count instead of the largest. Chapter G gives
both and evaluates them for the deployed key.

### 7.5 T5, T6: the accumulator

```lean
/-- **In words.** If the fold of some accumulators with the Reference's weights passes the
    pairing check, then each of them passes, unless the folding scalar lies in a set of at most
    `batchErr` values fixed before the scalar was derived. No algebraic model, no hardness. -/
def Statements.DeferredCheckSound : Prop := …                                    -- [sketch]

/-- **In words.** Suppose each level's circuit enforces "my accumulator is the fold of the claims
    I verified", and each level's proof system is knowledge sound with error `ε_i`. If the final
    proof and the final accumulator are accepted, then a chain of `d` valid steps exists, except
    with probability at most `Σ ε_i + Σ fold errors`.
    **Does not say** that the hypotheses hold for the deployed circuits, nor that `ε_i` follows
    from T4 below the top level (decision S10). -/
def Statements.IvcDepthBounded : Prop := …                                       -- [sketch]
```

### 7.6 T7: the contract corollary

```lean
def Statements.ContractSoundCore (gen : Generator) : Prop :=                     -- [sketch]
  ∀ (S : Setting) (H) (I) (A) (fmp) (W) (P) (call) (C : Circuit (Fr r)) (τ) (N),
    gen H I = .ok A → Linked A W → S.Faithful I P → KeyOf C τ N S.vk → SrsOf τ S.params →
    ¬ S.ZeroSafeAccPairingCancels H I call.calldata →
    Contract.AcceptsDespiteFailures A fmp W P H call →
      ∃ π inst, inst.size = I.ni ∧ … repack … = some call.calldata ∧
        ∀ ms (ρ : Reps τ N ms), π = msgsWire S.E ms → (Satisfied … ∨ BadChallenge … ∨ root …)
```

It is `SoundDespiteFailuresZeroSafe` followed by T3. The exclusion A3 that remains is a count of
one value of the contract's batching scalar (`a3_atMostOne`); chapter H turns it into a term of
the bound.

### 7.7 T8: non-vacuity

Stated in chapter I. The mandatory items are in §8.

### 7.8 T9 to T12: four properties of the code (added 2026-12-27)

Added at your request after the first review of the findings. They are about the verifier's
code and the deployed key, not about the argument, and are compiled in `Statements.lean`
(`Statements.Code` collects them; `Statements.All` is unchanged).

| Claim | Lean | In words | Why |
|---|---|---|---|
| T9 | `KeyCheckSound check`, `KeyCheckAccepts check C` | A Boolean checker proved to imply the four conditions of `KeyOf` about the circuit alone (`SelectorsLinear`, `QueriesConsistent`, `LookupSelectorsBoolean`, `PermutationOk`), and a run of that checker on the deployed circuit that answers `true`. | Soundness of the deployed circuits is conditional on these (§10.2, §10.4). The second half needs the fixed-column values, which the verifying key does not carry: they come from key generation. The run is a compiled check like `test/corpus/DeployedKey.lean`, or a kernel check on a literal. |
| T10 | `NoPanic` | For a well-formed key, no public inputs and no proof bytes make `verify` stop at a branch that panics in Rust. | Denial of service by a crafted proof. Stated with no bound on the number of public inputs, on purpose: if it fails there, that is a finding (§10.7). |
| T11 | `CanonicalProof` | An accepted proof has the length the key fixes, and two accepted proofs carrying the same messages are the same bytes. | Malleability at the byte level. Not simulation extractability, which is out of scope. |
| T12 | `InputsBound digests` | Two runs with the same number of public inputs and the same chain digests have the same inputs and messages, or the hash has a collision. | A challenge cannot be reused for other public inputs. Whether different sizes can align in the unlabelled chain (§10.3) is an open question, not assumed. |

## 8. Checks against vacuity

The earlier attempt on `formal/baseline` left 17 false statements, 17 vacuous ones and 7 hidden
hypotheses on record ([security/research/12-baseline-mining.md](security/research/12-baseline-mining.md)
§3). The rules below come from that list. The review of this specification (§12) checks each.

| # | Rule | How it is met |
|---|---|---|
| V1 | One joint witness: all hypotheses of the headline theorems hold together on one instance, and on that instance the verifier accepts. | T8: toy circuit with a gate, a copy constraint, a lookup and a trash argument; `KeyOf`, `EnvOk`, `SrsOf` proved; an accepted proof checked by the kernel. |
| V2 | Each loop of the verifier runs at least twice on the witness (two gates, two lookups, two chunks, two point sets, two phases where possible). | T8 sizes; chapter I says which dimensions are covered and which are only tested on BLS12-381. |
| V3 | A falsifier per hypothesis: dropping it makes the theorem false, shown by an example. | Each chapter's part 6. Mandatory: `SelectorsLinear`, boolean lookup selector, the characteristic bound, `SrsOf`, `inst.size ≤ n`, coset disjointness. |
| V4 | The abstract verifier is not defined by calling the Reference verifier. | `Abs.Accepts` is a structure of equations on field and group elements (chapter A). |
| V5 | No free field: every field of `vk`, `E`, `params` that `verify` reads is pinned by a hypothesis or shown irrelevant. | Table in chapter A; `transcriptRepr` shown irrelevant for a fixed key. |
| V6 | Bad sets come from the code paths: every inversion, every degenerate Lagrange value, every `zip`. | §9. |
| V7 | A toy pairing or a known secret never supports a hardness claim. | T8's forgery lemma; the corpus's setup secret is public (§10.9). |
| V8 | An extractor is named. | `extract` (§5.7). ArkLib proves that knowledge soundness with an existential extractor is soundness. |
| V9 | Hardness is an advantage term with a named reduction. | `reduce A` in T4. |
| V10 | A count is not a disguised hypothesis. | `batchErr` is a definition; the bound for three or more cut terms is stated open, not assumed. |
| V11 | Every bound is non-trivial at the deployed sizes. | Chapter G evaluates the bound; a bound above 1 is reported as such. |
| V12 | No statement about `∀ adversary` hardness; no `axiom`. | Gate of the package (`Checks.lean`: `#print axioms` of every headline). |
| V13 | A root disjunct ("`τ` is a root of a non-zero polynomial") names a polynomial built from data fixed before `τ` is used, never an existential and never a function of `τ`. Otherwise `X − τ` makes it true for every run. | Found on 2026-12-27 in layer E's `opening_sound` (proved vacuous) and in the type of `Layers.errPoly`; proposals C2, C3 in [security/statement-changes.md](security/statement-changes.md). |
| V14 | A headline about data the adversary shapes (accumulators, key arrays) states the well-formedness that the deployment guarantees, instead of quantifying over every value of the type. A bare `∀ accs` let ill-sized inputs fold into a passing accumulator. | Found on 2026-12-27 by layer H in T5 (proposal C5). |

## 9. Coverage: every check of the verifier, and every property asked for

### 9.1 Properties requested

| Requested | Where |
|---|---|
| Plonk/halo2 properties of the Reference verifier | T1 to T4 |
| Completeness | T2 (verifier side; the prover's is out by U3) |
| Soundness | T3, T4, T4′ |
| Zero knowledge | out by U3 |
| Permutation argument | chapter C |
| Lookups (LogUp) | chapter D |
| Custom gates | chapter B |
| Trash argument | chapter B |
| Accumulator | chapter H: T5, T6 |
| Statements in Lean against the Reference, with proof sketches | every chapter, parts 3 and 5; the skeleton |
| No vacuous statement | §8 and the review |

### 9.2 Checks of the verifier

One row per step of the schedule of §3 and per failure site. "Sound" is the lemma that uses the
step in T3; "Complete" the lemma that discharges it in T2.

| Step of `Reference.verify` | Refinement (A) | Sound | Complete |
|---|---|---|---|
| Shape checks, instance column count | M0 | `KeyOf.shape` | `KeyOf.shape` |
| Read and absorb each message; derive each challenge | M0, M1 | chain lemma (G) | M1 |
| Lagrange values; public-input evaluation | M2 | `x` bad set contains the domain (B) | `x^n ≠ 1` |
| Gate values | M3 | gates (B) | B |
| Permutation values | M4 | permutation (C) | C |
| LogUp values; zero denominator panic | M5 | LogUp, zero-safe form (D) | D, no zero denominator |
| Trash values | M6 | trash (B) | B |
| Fold by powers of `y`; linearisation commitment and value | M7 | `y`, `x`, linearisation (B) | B |
| Query list | M8 | E | E |
| Grouping into point sets; duplicate query error | M9a | E | no repeated query |
| Batching in a set (`x1`) | M9b | `x1` (E) | E |
| `f` at `x3`; `x3` an opening point panics | M9c | `x2`, `x3` (E) | `x3` outside the points |
| Final commitment and value (`x4`) | M9d | `x4` (E) | E |
| No byte left | M0 | not needed | wire form |
| Pairing check | M9e | pairing step (E), root game (G) | E |
| Accumulator check | H | T5 | H |

## 10. What the research found about the verifier

These are findings for you, not only inputs to the proofs. Each says how it was found. "Read"
means found by reading code and not confirmed by running anything.

### 10.1 The batching weights are powers cut one by one

With `truncatedChallenges` on, which the deployed build sets, the opening batches claims with
`lo128(x1^j)` and `lo128(x4^j)`: each power is reduced modulo `r` and then cut to its low 128
bits (`Exec/Arith.lean:319-344`, used at `Exec/Kzg/MultiOpen.lean:186,240,250`; Rust
`proofs/src/utils/arithmetic.rs:247-257`). The accumulator's folds do the same.

These weights are not the powers of one field element, so the usual argument (a non-zero
polynomial of degree `k` has at most `k` roots) does not apply. They are not independent either.

- For two terms the bound is elementary and proved: at most `⌈r / 2^128⌉` challenges.
- For three or more terms **no proof is known to me and none was found in the literature**. A
  numeric check at toy sizes is consistent with the natural conjecture (about `2^-128` per
  attempt) and shows nothing at cryptographic size.
- The opening batches up to 65 claims in a set and 9 at the end in the deployed key. Every fold
  in the repository has two inputs, so the accumulator is on the proved side.

Consequence: T3 and T4 hold as stated for every profile, because `batchErr` is a defined number.
For the **untruncated** profile the bound is fully explicit. For the **deployed** profile the
numeric bound is conditional on the value of `batchErr`, and this document says so wherever a
number is given. This is not evidence of an attack. It is the one step of the argument for which
there is no proof.

*Found by:* deriving the error of the `x1` and `x4` rounds. Four research passes hit it
independently (protocol walk, library facts, the opening, the argument-level papers).

A second, smaller point: `x3` is a 128-bit challenge, so the opening's dominant term is about
`Q · 1.36 · N / 2^128`: roughly `128 - log2 Q - log2 N` bits. The Rust comment on `truncate`
already warns that 128 bits "may not be enough entropy depending on the application".

### 10.2 A gate is attached to its first simple selector

The verifier evaluates a gate as (the evaluation of the gate's first simple selector) times (the
gate polynomial with every simple-selector query read as 1) (`Exec/Verifier.lean:359-365`,
`:737-751`). That equals the gate polynomial only when each polynomial of the gate is that one
selector times something free of simple selectors. Nothing checks this at the pinned revision:
`create_gate` (`proofs/src/plonk/circuit.rs:2124-2156`) accepts a gate `[s1·A, s2·B]` or
`[s·A, B]`, and the verifier then checks a different constraint. Upstream added the check later
and then removed the linearisation.

Consequence: `KeyOf` carries `SelectorsLinear`. It is decidable, so it can be checked on the
deployed key. **Until it is checked on your circuits, soundness for them is conditional on it.**

*Found by:* writing the denotation of the verifier's gate value and comparing it with the gate
polynomial (read).

### 10.3 The transcript is an unlabelled hash chain

See §3.3. No published Fiat-Shamir theorem covers a single-hash chain with no labels and
challenges equal to the chaining digest. The proof needs: the encoding of each round's messages
is injective for a fixed key; a chain digest determines the prefix outside collisions. Both are
provable; neither exists in the repository or in ArkLib.

*Found by:* matching the transcript code against the hypotheses of the published theorems.

### 10.4 A lookup selector must be 0 or 1

The LogUp argument proves membership only on rows where the selector is exactly 1. The type of
the selector is an arbitrary expression. With a selector value other than 0 and 1 a prover can
cancel a non-member. Key generation produces boolean selectors; the predicate is in `KeyOf`.

*Found by:* the LogUp soundness proof needs it at the partial-fraction step (read).

### 10.5 The key digest is trusted and binds less than the key

`vk.transcriptRepr` is computed at key generation and never recomputed by the verifier, in Rust
or in Lean. It does not cover the selector flags or a gate's queried selectors, which do change
what the verifier computes. For one fixed key this does not matter. It matters wherever several
keys meet (recursion): there the digest's collision resistance and coverage are an extra
hypothesis, listed in chapter H.

*Found by:* following the first absorbed scalar back to `VerifyingKey::from_parts` (read).

### 10.6 Two defects in the earlier attempt's relation

On `formal/baseline`, the usable rows included the `l_last` row (Rust uses `n - (b + 1)`), and
lookup containment ignored the selector. Either makes knowledge soundness against that relation
false. Neither was in the baseline's own reviews. §5.4 has both right; T8 tests both.

*Found by:* comparing the baseline's `Relation.lean` with the Rust row ranges (read, confirmed in
both checkouts).

### 10.7 The number of public inputs is not bounded

The pinned verifier accepts any number of public inputs and indexes rows modulo `n`, so more
than `n` inputs alias. Upstream added an `InstanceTooLarge` check after the pin. The contract
fixes the number, so the deployed path is safe when that number is at most `n`. T3 and T4 carry
`inst.size ≤ n`.

*Found by:* the instance evaluation's index arithmetic (read).

### 10.7a A crafted proof makes the Rust verifier panic (added 2026-12-27)

T10 as written (`Statements.NoPanic`) is false. Of the 78 panic sites on the call graph of
`verify`, three are reachable with a well-formed key ([research/15-panic-sites.md](security/research/15-panic-sites.md)).

| Site | Chosen by | How | Cost | Rust at the pin |
|---|---|---|---|---|
| `plonk/logup.rs:460` | the proof | `β` is squeezed before the evaluations are read, so the prover writes one lookup input evaluation as `−β − rest` (for an input that is one advice column, `a(x) := −β`). The inversion of `f(x) + β` is `invert().unwrap()` on zero. | one transcript replay | panics, debug and release |
| `plonk/verifier.rs:370` | the public inputs | `inst.size ≥ 2^31`: `max_instance_len as i32` wraps, the Lagrange window is empty or short, and the slice panics. Every key with public inputs. | `2^31` inputs, 64 GiB | panics |
| `poly/kzg/mod.rs:479` | the hash outputs | `x3` equal to one of the opening points; the inversion of `x3 − point` panics. Shown with a constant hash; with Keccak it needs about `2^128` work. | infeasible | panics |

The first is the known exclusion A1 (`Spec/Exclusions.lean`, `LookupZeroDenominator`). What is
new is the reading: the proof is rejected, so soundness is not at stake, but any Rust caller
that runs `verify_proof` on untrusted bytes can be made to panic at the cost of one transcript
replay. A caller that does not catch panics (no `catch_unwind`, or `panic = "abort"`) stops.
The contract is not affected in this way: it computes inverses with a zero-safe exponentiation
(S4). The Rust code is not changed by this track; this is for the owner to report upstream.

21 further sites fire only for keys the planner rejects; `KeyShape` as written does not exclude
them, Core's key conditions (`QueriesConsistent`, the query and fixed-commitment bounds,
`permQueried`) do. Proposal C7 in [security/statement-changes.md](security/statement-changes.md)
restates T10 with those conditions, `inst.size < 2^31`, and the first and third sites named as
the only panics that remain.

*Found by:* a survey of every `Fault.panic` site reachable from `verify`, each read against the
Rust line it models and classified; the first and third confirmed by runs of `Reference.verify`
on the toy lookup key (an honest proof with its 8th message replaced by `−β`; a constant hash).

### 10.8 Smaller items

| Item | Effect | Found by |
|---|---|---|
| At `x^n = 1` the verifier computes every Lagrange value as 0 and continues (existing exclusion A2). | The domain is in the bad set of `x`. | read |
| The verifier reads `numFixedColumns - numSimpleSelectors` fixed evaluations; the prover writes one per non-simple fixed query. They agree only if the counts coincide. | A completeness condition in `KeyOf.shape`. | read, not run |
| The permutation argument's end rule is `z² = z`, not `z = 1`. | Its error is about twice Plonk's; the honest prover is not perfectly complete. | deriving the bound |
| `delta` is a free parameter of the Reference; nothing in the tree proves its order. | A field of `PermutationOk`; provable for BLS12-381. | read |
| `Reference.Accepts` checks neither `inst[0] = vk.transcriptRepr` nor the decider; Rust's `IvcVerifier` checks both. | Premises of T6. | read |
| `from_dual_msm` overwrites a repeated label where the circuit adds. | Avoided by a semantic hypothesis in T6. | read |
| PLONK's own permutation argument has the same zero-denominator issue as halo2's (GWC19 footnote 9, p. 20); its Lemma 5.2 puts it in the bad event without a count. | None for us: the exclusion is counted here. | reading the paper (report 14) |

### 10.9 About the evidence that exists today

- Every recorded proof uses a public test setup whose secret is in `params.json`. With a known
  secret a forgery is one division. The corpus is evidence of conformance, never of soundness.
- No pinned circuit uses a user challenge; no recorded proof combines an accumulator with
  lookups, permutation or trash; there is no recursion data in the repository.
- No theorem checked by Lean's kernel says that `Reference.verify` returns `ok` on anything.
  Accepted runs exist only as compiled tests. T8 closes this.
- I found no machine-checked soundness theorem for any system of the halo2 family, and none that
  joins a polynomial protocol, KZG in the algebraic group model and Fiat-Shamir. This is a
  negative search result, not a proof of absence.

## 11. Terms

| Term | Meaning |
|---|---|
| **Abstract verifier** | The predicate `Abs.Accepts` on messages and challenges: the verifier's checks as equations on field and group elements, with no bytes, no monad and no error type. |
| **Circuit** | A constraint system together with its fixed columns and its permutation. |
| **Assignment** | The advice table: the witness. |
| **Usable rows** | Rows `0` to `n - (b + 1) - 1`, where `b` is the number of blinding rows. |
| **Bad set** | For one challenge, the values that let a cheating prover continue, as a function of what was fixed before the challenge. |
| **Deterministic core** | T3: soundness as an implication for every hash, with bad sets and a root event in the conclusion. |
| **Coefficients** | For a `G₁` element, a polynomial of degree below `N` whose commitment it is. What the algebraic model supplies. |
| **Root game** | Given the setup, output a non-zero polynomial of degree at most `N` vanishing at the secret. |
| **Verifier-side completeness** | T2: polynomials satisfying the identities make the verifier accept. |
| **Deferred check** | A pairing check that is not run but folded into an accumulator and run later. |
| **Profile** | A value of `Features` with the environment switches: the deployed one, or the untruncated one. |

## 12. Review record

Filled by the review pass: for each rule of §8 and each row of §9, who checked it and what was
found.
