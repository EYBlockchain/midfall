# 11 — The cryptographic compilation layer: papers, statements, bounds, and the proof route to mechanise

> **Checked against the papers on 2026-12-27.** The five primary PDFs (GWC19 2019/953, Haböck 2022/1530, BDFG 2020/081, FKL 2017/620, GT20 2020/1351) were later read in full: see [14-paper-check.md](14-paper-check.md). Where this report's [M], [S] or NOT VERIFIED statements about those papers differ from report 14, report 14 is right; its §8 lists every correction to this report. Main ones: GWC19 has no Definition 4.2 (Remark 4.2) and no Lemma 3.2 (Remark 3.2); Claim 4.6 item 2 is proved at (k−1)/|F| and needs distinct linear factors; Lemma 4.7 is for a public-coin protocol with one identity and has no constant; the acknowledgements record two soundness-relevant corrections (an early permutation argument, public inputs missing from Fiat-Shamir); BDFG has two challenges, not four; GT20 Theorem 1 assumes uniform challenges.

Status of this file: complete. It was written section by section during the research, so the sections
are in the order in which the sources were read, not in topic order. Reading guide:

| Topic of the brief | Sections |
|---|---|
| 1. KZG: binding, extractability in the AGM, degree bound | 1a (KZG), 1d (PLONK §2–3), 1e (thesis: direct AGM bounds), 2a (Marlin App. A/B), 5c (extractability from evaluation binding) |
| 2. PIOP + extractable PC ⇒ interactive argument | 2a (Marlin), 1d/2c (PLONK Lemma 4.7), 1e (collected bound) |
| 3. Fiat–Shamir for multi-round protocols | 3d (Ghoshal–Tessaro), 3a (Chiesa–Yogev book), 3c (Attema–Fehr–Klooß), 3e (Chiesa–Orrù, ArkLib) |
| 4. FS knowledge soundness of PLONK/Marlin-like SNARKs | 4a (GKKNZ), 4b (FFKR), 4c (FFR), 4d (LPS), 4e (CGKY) |
| 5. AGM + ROM modelling | 5 |
| 6. Truncated and non-uniform challenges | 6 (**contains the main open proof obligation, 6c**) |
| 7. Transcript design | 7 |
| Recommendation, chain of lemmas, final bound, delicate points | 8 |
| What could not be verified | 9 |

Conventions used throughout.

- `F` is the scalar field of the pairing groups, `p = |F|`; `G1, G2, GT` the pairing groups; `[x]_1 = x·g1`.
- `S ⊆ F` is the challenge set (the truncated-challenge case is `|S| = 2^128`, full-field is `|S| = p`).
- `Q` (or `q` when quoting a paper) is the number of random-oracle queries of the adversary.
- `D` is the SRS degree (the SRS holds `[τ^0]_1 … [τ^D]_1, [1]_2, [τ]_2`).
- "VERIFIED" means I read the statement in the fetched document. "NOT VERIFIED" means I could not fetch the
  text and the item is from memory or from a secondary source; such items must be re-checked before they
  are cited in a spec.
- Access note. `eprint.iacr.org` refused automated fetching (HTTP 403) for the whole session, for both the
  abstract pages and the PDFs. Every paper marked VERIFIED was therefore read from another copy (NSF
  public-access repository, university repositories, institutional publication pages, a GitHub
  release). The copy that was actually read is named in each section, and it is sometimes the
  proceedings version rather than the full ePrint version; where theorem numbers may differ between the
  two, this is said. Papers for which no other copy was found are listed in Section 9.
- Sections 6b, 6c, 7b and 7c are not literature: they report what the verifier in the repository does
  (files are named) and my own analysis of it.

---

## 3d. Ghoshal–Tessaro, "Tight state-restoration soundness in the algebraic group model" (ePrint 2020/1351, CRYPTO 2021)

Copy read: the CRYPTO 2021 proceedings version (30 pages), from the NSF public-access repository,
<https://par.nsf.gov/servlets/purl/10299144>. The ePrint full version <https://eprint.iacr.org/2020/1351>
(cited in the text as "[34]") could not be fetched; the proofs of Theorems 1, 2, 6, 7 and the description of
Sonic are only in the full version and are NOT VERIFIED here. All statements below are VERIFIED against the
proceedings version.

### Definitions

**State-restoration soundness game `SRS` (Section 3, Figure 2).** Public-coin interactive proof
`IP = (Setup, P, V)` with `r` challenges, the `i`-th uniform in a set `Ch_i`. The game samples `pp`, lets the
prover output `(x, st)`, then runs the prover with an oracle `O_ext`. A query is `(τ, a_i)` where
`τ = (a_1, c_1, …, a_{i-1}, c_{i-1})` is a partial transcript that is already in the log `tr`. If `i ≤ r` the
oracle samples `c_i ← Ch_i`, logs `(τ, a_i, c_i)` and returns `c_i`; if `i = r+1` it runs `V(pp, x, τ‖a_i)` and
sets `win` when `V` accepts. `Adv^srs_IP(P) = Pr[win]`. The prover therefore builds an execution *tree*; it
wins if some root-to-leaf path is accepting. The game does not restrict `x` to false statements; the
classical notion is recovered by restricting to provers that output `x` with no witness.

**Algebraic algorithm (Section 4).** Every group element `X` output by the algorithm comes with a vector
`(x_{A_1}, …, x_{A_k})` such that `X = Π A_i^{x_{A_i}}`, where `A_1..A_k` are all group elements previously
input to or output by the algorithm. `[X]` denotes `X` with its representation. The paper remarks that the
representation "can be thought, without loss of generality, as being in terms of all group elements
contained in pp".

**Online srs-wee (Section 4, Figure 3, equation (3)).** Two games. `WEE-1`: the state-restoration game above,
with the log `tr` handed to a distinguisher `D` at the end; output `D`'s bit. `WEE-0`: the same, but the
challenges are produced by a stateful extractor `E` which receives the *extended* query `[(τ, a_i)]` (with
representations); at the end `E` outputs `w`; the game outputs `(b = 1) ∧ (Acc(tr) ⇒ (pp, x, w) ∈ R)`, where
`Acc(tr)` says that `tr` contains an accepting path. The advantage is
`Adv^{sr-wee}_{IP,R}(P_alg, D, E) = Pr[WEE-1] − Pr[WEE-0]`.
"Online" means that `E` never rewinds the prover: it sees one execution (a tree, because of the oracle) and
the representations.

**Path extractor, bad challenges, `p_fail` (Section 4.1).** An extended transcript is
`[τ] = (pp, [x], [a_1], c_1, …, [a_r], c_r, [a_{r+1}])`. One fixes

- a function `e` on accepting extended transcripts (the candidate witness), and
- for every partial extended transcript `[τ']` ending in a prover message, a set `BadCh(τ') ⊆ Ch_i`.

`T_BadCh` is the set of extended transcripts containing at least one bad challenge; `T_correct` those on
which `e` returns a valid witness; `T_fail = T_Acc \ (T_correct ∪ T_BadCh)`. `p_fail(IP, P_alg, e, R)` is the
probability that the execution tree of `P_alg` in the `SRS` game contains a path in `T_fail`.

### Theorems

**Theorem 1 (Master Theorem, Section 4.1).** If `|BadCh(τ')| / |Ch_i| ≤ ε` for every `i` and every partial
transcript, then there is an extractor `E` (built from `e`) such that for every algebraic prover making at
most `q` oracle queries and every (unbounded) distinguisher,

    Adv^{sr-wee}_{IP,R}(P_alg, D, E)  ≤  q·ε + p_fail(IP, P_alg, e, R).

`E` runs in time `O(q·t_V + t_e)`. The proof is in the full version (the proceedings call it
"straightforward").

**Fiat–Shamir transform (Section 4.2).** The proof is `π = (a_1, c_1, …, a_r, c_r, a_{r+1})` with
`c_i = H(pp, x, a_1, c_1, …, a_{i-1}, c_{i-1}, a_i)[: cLen_i]`: each challenge is the hash of the *whole
prefix*, including the public parameters and the statement, truncated to `cLen_i` bits, with
`sLen ≤ cLen_i ≤ hLen`.

**fs-ext-1 (Figure 4)**: the prover outputs `[x]` first, then gets the random oracle, then outputs `[π]`; the
extractor `E(pp, [x], [π])` must output a witness whenever the proof verifies. **fs-ext-2 (Figure 5)**: the
prover has the oracle from the start and outputs `([x], [π])` together (fully adaptive statement). In both,
the advantage is `Pr[accept ∧ (pp, x, w) ∉ R]`, and the extractor is given only the final statement and
proof with their representations: it is straight-line and does not even see the query log.

**Theorem 2 (Section 4.2), sr-wee ⇒ fs-ext-1.** For an `r`-challenge public-coin protocol and an extractor
`E` for it, there is an extractor `E*` for `FS^RO[IP]` such that for every algebraic `P*_alg` making `q` RO
queries there are an algebraic `P_alg` (at most `q` oracle queries, nearly as efficient) and `D` with

    Adv^{fs-ext-1}_{FS^RO[IP],R}(P*_alg, E*)  ≤  Adv^{sr-wee}_{IP,R}(P_alg, D, E) + (q+1) / 2^{sLen}.

The paper notes that for non-bitstring challenge sets the denominator becomes "the size of smallest set
from which the challenges are sampled", e.g. `(q+1)/(p−1)` for challenges in `F*`. The loss is *additive*
and *independent of the number of rounds*. Proof deferred to the full version.

**Theorem 3 (Section 4.2), direct bound for fs-ext-2.** With `BadCh`, `e` as above and `p_fail,FS` the
probability that the FS prover outputs `([x],[π])` that verifies, contains no bad challenge, and on which
`e` fails:

    Adv^{fs-ext-2}_{FS^RO[IP],R}(P*_alg, E*)  ≤  q·ε + p_fail,FS(FS^RO[IP], P*_alg, e, R).

The proof "is similar to Theorem 1 and has been omitted" (so: not written out even in the paper).

**Theorem 7 (Section 6), Sonic.** For the Sonic interactive argument for arithmetic-circuit satisfiability
with `n` multiplication gates, there is an extractor such that for every algebraic prover with `q` oracle
queries there are adversaries `F_1, F_2, F_3` with

    Adv^{sr-wee}_{Sonic,R}  ≤  18·n·q/(p−1) + Adv^{4n-dl}_G(F_1) + Adv^{dl}_G(F_2) + Adv^{dl}_G(F_3),

all of running time `O(q·n)`. The `q-dl` game used (Figure 1) gives the adversary `{g^{x^d}}` for
`d = −q..q` (the Sonic-style two-sided version, flagged by the authors as not equivalent to other
problems called q-DLOG). The Fiat–Shamir corollary is stated only in the full version. For Bulletproofs
(Theorems 4 and 6): `(14n+8)q/(p−1) + Adv^dl + 1/p`, and after Theorem 2 (Corollary 1)
`((14n+9)q + 1)/(p−1) + Adv^dl + 1/p`. Theorem 5 shows the `n·q/p` term is tight.

**PLONK is not analysed.** The paper lists "pairing-based instantiations of IOPs" (citing Marlin and
PLONK) as future work (Section 1).

### What the paper says about modelling (Section 1 "AGM and composition", "The issue with prior AGM analyses", Remark 1)

- AGM extraction does *not* compose: an extractor for a sub-protocol assumes representations over that
  sub-protocol's basis, whereas a prover against the whole protocol gives representations over the whole
  protocol's basis. The authors' analyses are therefore monolithic per protocol.
- Prior analyses that prove a polynomial commitment extractable in the AGM and then use the extractor
  inside a standard-model proof (Sonic, Marlin are cited) are called a "heuristic validation": they
  "do not give a full-fledged proof in the AGM". The authors add that for pairing-based polynomial
  commitments "the basis elements are generally the same" (the SRS), so that this "can likely be made
  rigorous fairly easily".
- Adaptive vs non-adaptive statements: when the statement contains group elements, the adaptive case is
  *easier* in the AGM because the prover hands over a representation of the statement; the non-adaptive
  case needed one rewinding in their range-proof analysis and lost a square root.
- Online extraction is "only meaningful in ideal models or using knowledge assumptions".

### Consequences for the target theorem

1. The shape of the final statement to mechanise is exactly `fs-ext-2` (Theorem 3): adaptive statement,
   straight-line extractor that reads the representations in `(x, π)`.
2. The whole proof obligation is split into (i) a *combinatorial* bound `ε` on the density of bad
   challenges per round, defined on single (non-rewound) extended transcripts, and (ii) a *reduction* that
   turns an accepting, bad-challenge-free transcript on which `e` fails into a solution of the hard problem.
   Neither needs rewinding, forking, or expected-time reasoning.
3. The hash in Theorem 2/3 is applied to the entire prefix. A hash *chain* is not covered by the letter of
   the theorem; see Section 7 of this report.
4. The theorems are stated for one challenge per round sampled from `Ch_i`; a round that derives several
   challenges, or challenges derived by squeezing twice, must be modelled as several rounds with empty
   prover messages (or one round whose challenge set is a product).


---

## 1a. Kate–Zaverucha–Goldberg, "Polynomial Commitments" (ASIACRYPT 2010; full version CACR 2010-10)

Copy read: the full version, University of Waterloo CACR technical report 2010-10,
<https://cacr.uwaterloo.ca/techreports/2010/cacr2010-10.pdf> (dated December 01, 2010). VERIFIED.

**Setting.** Symmetric (type 1) pairing `e : G × G → GT`, prime order `p`. `Setup(1^κ, t)` samples
`α ∈ Z_p^*` and publishes `PK = (g, g^α, …, g^{α^t})`. `Commit(φ) = g^{φ(α)}` for `deg φ ≤ t`.
`CreateWitness(φ, i) = g^{ψ_i(α)}` with `ψ_i = (φ − φ(i))/(x − i)`. `VerifyEval` checks
`e(C, g) = e(w_i, g^α / g^i) · e(g, g)^{φ(i)}` (Section 3.2).

**Assumptions (Section 2).**

- Definition 2.3, `t`-SDH: given `(g, g^α, …, g^{α^t})`, output `(c, g^{1/(α+c)})` for any `c ≠ −α`.
- Definition 2.4, `t`-BSDH: same input, output `(c, e(g,g)^{1/(α+c)})`.
- Definition 2.2, `t`-polyDH: same input, output `(φ, g^{φ(α)})` with `2^κ > deg φ > t`.

**Security definition (Definition 3.1).** Correctness; *polynomial binding* (no two distinct polynomials
both accepted by `VerifyPoly` for one `C`); *evaluation binding* (no `C, i` and two accepted openings
`(φ(i), w_i)`, `(φ(i)', w_i')` with `φ(i) ≠ φ(i)'`); hiding.

**Theorem 3.2.** `PolyCommit_DL` is secure in the sense of Definition 3.1 if DL and `t`-SDH hold.
Evaluation binding proof (Appendix C.1): from two accepting openings at the same `i`,
`(w_i / w_i')^{1/(φ(i)' − φ(i))} = g^{1/(α − i)}`, which with `c = −i` is a `t`-SDH solution. The reduction is
*tight*: the paper states that the success probability "is the same as the success probability of A".
So `Adv^{eval-bind}(A) ≤ Adv^{t-SDH}(B)` with `B` as fast as `A` plus a constant.

**Theorem 3.4 (batch opening).** For the batch opening of several points `B ⊂ Z_p` of *one* commitment
(witness `g^{ψ_B(α)}`, `ψ_B = (φ − r)/Π_{i∈B}(x − i)`, check
`e(C, g) = e(g^{Π(α−i)}, w_B) · e(g, g^{r(α)})`), binding against a conflicting single opening holds under
`t`-BSDH. Note that this check needs `g^{Π_{i∈B}(α−i)}`, i.e. higher powers on the "verifier side"; in a
type-3 setting with only `[1]_2, [τ]_2` this exact check is not available, which is why PLONK/BDFG/halo2
use random-linear-combination batching instead (see 1d, 1e).

**Theorem 3.5 (strong correctness)** uses `t`-polyDH: informally, one cannot commit to a polynomial of
degree greater than `t`.

**What KZG'10 does *not* give.** There is no extractability / knowledge-soundness statement: evaluation
binding says that a commitment cannot be opened to two values at one point, not that the committer
"knows" a polynomial of degree `≤ t` consistent with all its openings. That gap is exactly what the AGM
statements in 1b–1e fill, and it is the reason a PLONK proof cannot be built from Theorem 3.2 alone
(Marlin makes this point explicitly, see 2a).

**How the degree bound arises from the SRS size.** In KZG'10 the bound is `t` because the public key stops
at `g^{α^t}`: an honest committer cannot form `g^{φ(α)}` for `deg φ > t`, and for a dishonest one the
statement is the `t`-polyDH-based Theorem 3.5. In the AGM the same fact becomes *definitional plus one
reduction*: an algebraic adversary's commitment is `Σ_{j≤D} a_j [τ^j]_1`, so the extracted polynomial
`Σ a_j X^j` has degree `≤ D` by construction; what must be *proved* is that this particular polynomial is
the one the openings are consistent with (1c, 1d).

---

## 2a. Marlin (Chiesa, Hu, Maller, Mishra, Vesely, Ward; ePrint 2019/1047, EUROCRYPT 2020)

Copy read: UC Berkeley technical report UCB/EECS-2021-99 (the Marlin paper submitted as a master's report),
<https://www2.eecs.berkeley.edu/Pubs/TechRpts/2021/EECS-2021-99.pdf>. Section/theorem numbers below are
those of this copy; they agree with the ePrint full version as far as I can tell, but I could not open
the ePrint PDF to confirm. VERIFIED against the report.

### Polynomial commitment extractability (Section 6, Definition 6.2)

For every degree bound `D` and efficient adversary `A` *there exists* an efficient extractor `E` (so: a
non-black-box, per-adversary extractor) such that for every round bound `r`, public-coin challenger `C`,
query sampler `Q` and adversary `B = (B_1, B_2)`: in the game where, round by round, `A` outputs
commitments and degree bounds `(c_i, d_i)` on the challenges so far and `E` (on the same input) outputs
polynomials `p_i`; then `Q` outputs a query set, `B_1` outputs claimed values `v`, an opening challenge
`ξ` is sampled, and `B_2` outputs a proof `π`; the event

    PC.Check accepts  ⇒  (deg p ≤ d ≤ D  and  v = p(Q))

holds with probability negligibly close to 1. Asymptotic; no concrete bound is given.

**Admissible query samplers (Definition 6.5, Theorem 6.6).** The constructions are proved extractable only
against samplers that evaluate "each polynomial … at a point sampled uniformly at random from a
super-polynomially large subset of the field" (plus arbitrary other points). This matters for a truncated
challenge set: `|S| = 2^128` is fine asymptotically, and the concrete loss is a Schwartz–Zippel term
`D/|S|` (see Section 6 of this report).

### AGM instantiation (Appendix A.4, B.3)

- **Definition A.7 (algebraic algorithm).** `L` is the list of group elements the algorithm has been
  *given*; every output group element comes with coefficients over `L`. Footnote 12: outputting
  obliviously sampled group elements is forbidden; such sampling must go through an oracle whose outputs
  are added to `L`, and "integrating the ROM and AGM indeed works for this reason that any outputs from
  random oracles are added to the list L". Footnote 13: non-group inputs "must not depend on group
  elements" (to exclude a string that encodes a group element).
- **Assumption 1 (SDH), Appendix A.2.** Given `({β^i G}_{i=0..d}, H, βH)`, output `(c, (1/(β+c))·G)`.
- **Theorem B.12 / Lemma B.14.** Under SDH against algebraic adversaries, the single-degree-bound scheme
  is extractable against algebraic adversaries. The extractor reads the representation of each
  commitment over the SRS and outputs the corresponding polynomial; the paper says this "makes the
  extractability proof straightforward". Failure of the extractor is reduced to *evaluation binding*
  (Lemma B.13, under SDH) by the same argument as in the knowledge-assumption proof (Lemma B.10).
- Multiple degree bounds are enforced with shifted polynomials (Appendix C, Theorem C.6) and multiple
  query points by a generic transformation (Appendix D, Theorem D.1).
- Appendix A.5 notes that the powers in the SRS give a Cheon-type "polynomial speedup" for discrete log
  (`O(√(q/i) + √i)` when `i | q − 1`), to be "taken into account in practice". This is a concrete-security
  remark relevant to any q-type assumption used in the final bound.

### Compiler theorem (Section 8)

**Theorem 8.1.** AHP with negligible soundness error + PC scheme (Section 6) ⇒ the construction of
Section 8.1 is a preprocessing argument with universal SRS, `k + 2` rounds.
**Theorem 8.3.** If the AHP has negligible *knowledge* soundness error then the argument is knowledge
sound.

**Error accounting (proof, Section 8.2).** From a prover `P̃` for the argument one builds (i) an adversary
`A_PC` for PC extractability and, using its extractor, (ii) an AHP prover that sends the extracted
polynomials; then

    Pr[P̃ convinces V on a false statement]  ≤  Pr[AHP prover convinces AHP verifier] + ε_PC.

So the *interactive* soundness error is `ε_AHP + ε_PC`, both only asserted negligible.

**Limits, for our purpose.**

1. The theorem is about the *interactive* argument. The non-interactive version is obtained by "applying
   Fiat–Shamir" with no multi-round analysis (constant rounds, so polynomial loss `Q^{k+2}` by the folklore
   bound).
2. The extractor of Definition 6.2 is per-adversary and the argument's extractor is built by running the
   PC extractor inside an AHP prover. Ghoshal–Tessaro (3d above) single out exactly this pattern as not
   being a "full-fledged proof in the AGM".
3. Remark 8.6: index (key) commitments only need evaluation binding because they are honestly generated.
   This is the same observation as "the key's commitments are combinations of SRS elements" (Section 5).

---

## 3a. Chiesa–Yogev, "Building Cryptographic Proofs from Hash Functions" (book)

Copy read: Version 1.2 dated March 25, 2026,
<https://raw.githubusercontent.com/hash-based-snargs-book/hash-based-snargs-book/main/snargs-book.pdf>
(linked from <https://snargsbook.org/>). VERIFIED. The book is about information-theoretic proofs (IPs,
PCPs, IOPs) compiled with random oracles; there is no SRS and no group. Its Fiat–Shamir chapters are
nevertheless the cleanest *game-to-game* statements available, and they are fully proved with explicit
trace translations, which is what a mechanisation needs.

### State-restoration game for IPs (Definition 13.2.1)

Parameters: salt size `s`, random functions `rnd = (rnd_i)_{i∈[k]}`, `rnd_i` uniform into `R_i` (the round-`i`
challenge set). The prover repeatedly outputs *moves* `(x, (α_1..α_i), (σ_1..σ_i))` (instance, prover
messages, salts) and receives `ρ_i := rnd_i(x, (α_1..α_i), (σ_1..σ_i))`. At the end it outputs a full
`(x, (α_i), (σ_i))`, and the game *recomputes* all `ρ_i` from `rnd` (so the final transcript need not have
been queried). A prover is `t`-move if it makes at most `t` moves. Note that the instance `x` is inside
every move: the game is adaptive in the statement.

- **Definition 13.2.2**: state-restoration soundness error `ε^sr_IP(s, n, t)`.
- **Definition 13.2.3**: *straightline* state-restoration knowledge soundness error `κ^sr_IP(s, n, t)`: there
  is an extractor that, given the game output and the move-response trace `tr^sr` only (no access to the
  prover), outputs a witness except with probability `κ^sr`.
- **Definition 13.2.5**: *rewinding* variant: the extractor also gets black-box access to the prover, the
  error may depend on the prover's failure probability, and the running time is *expected*.

**Lemma 13.2.7.** For a `k`-round public-coin IP with soundness error `ε`,
`⌊t/k⌋·ε − C(⌊t/k⌋, 2)·ε² ≤ ε^sr(s, n, t) ≤ C(t+k, k)·ε`. The upper bound is the folklore `≈ t^k` loss.

### Fiat–Shamir for multi-round IPs (Chapter 14)

**Construction 14.1.1.** `ρ_i := f_i(x, (α_1..α_i), (τ_1..τ_i))`: the *whole prefix*, including the instance, is
hashed in every round, with a *separate oracle per round* `f_i : {0,1}^* → R_i`.

**Theorem 14.3.1 (soundness).** `ε_ARG(λ, n, t) ≤ ε^sr_IP(s, n, t)`. No additive term: every query of the
argument prover is one move of the state-restoration prover (Construction 14.3.2), and the final check
re-derives the challenges.

**Theorem 14.4.1 (knowledge soundness).** Rewinding: `κ_ARG(λ, n, t, δ) ≤ κ^sr_IP(s, n, t, δ)`. And:
"if the IP state-restoration extractor is straightline … then the NARG extractor is also straightline",
with `κ_ARG(λ, n, t) ≤ κ^sr_IP(s, n, t)` and extraction time `et^sr_IP + O(r_max · t)`.

### The hash-chain variant (Chapter 15, 16) — directly relevant to a Keccak hash-chain transcript

**Construction 15.1.1.** `ρ_1 := f_1(x, α_1, τ_1)`, and for `i > 1`, `ρ_i := f_i(ρ_{i−1}, α_i, τ_i)`: the previous
*challenge* is the chaining value. Standing assumption: `min_i log|R_i| ≥ λ`.

**Theorem 15.2.1 (soundness).** `ε_ARG(λ, n, t) ≤ ε^sr_IP(s, n, t) + t² / 2^λ`.

**Theorem 16.1.1 (knowledge soundness).** `κ_ARG(λ, n, t, δ) ≤ κ^sr_IP(s, n, t, δ') + t²/2^λ` with
`δ' = δ + t²/2^λ`; and in the straightline case `κ_ARG(λ, n, t) ≤ κ^sr_IP(s, n, t) + t²/2^λ`, extraction time
`et^sr_IP + O(r_max · k · t · log t)`.

**Proof technique (Section 15.2).** A reduction from the hash-chain construction to Construction 14.1.1:
a procedure `HCFS.Backtrack(i, ρ, tr)` recovers from the query trace the *unique* chain of queries ending
in the chaining value `ρ` (Definition 15.2.2); `H2BAlgo` answers each hash-chain query by backtracking and
querying the "basic" oracle on the reconstructed full prefix (Construction 15.2.3). Two bad events on the
trace: `E_col` (two distinct queries to the same `f_i` with the same answer) and `E_inv` (a query
`(ρ_{i−1}, …)` to `f_i` made *before* `ρ_{i−1}` appeared as an answer of `f_{i−1}`). Claim 15.2.5: conditioned
on neither event, the two experiments are identically distributed. Lemma 15.2.7: the distributions are
`t²/2^λ`-close. This is a pure query-bookkeeping argument (no indifferentiability framework).

**Remark 15.1.2 (single-oracle variant).** Using one oracle `f` for all rounds "incurs ambiguities": the
adversary can build a long chain and decide afterwards which segment of `k` hashes to use; the book
states the soundness error is "(roughly) k times larger". Footnote 1 of Section 15.2: two oracles
suffice (one for round 1, one for the rest). **This is the precise place where domain separation, or
an identifiable first block, earns its keep.** The transcript of this verifier has a single hash and
no tags; Section 7c explains why its first block (which starts with the verifying key's digest) can
play the role of the "round 1 oracle".

### Round-by-round soundness (Chapter 31)

- **Definition 31.1.1/31.1.2**: a state function `RBRState(x, trc) ∈ {0,1}` on partial transcripts with
  three properties: the empty transcript is in state 0; if the state is 0 after a verifier message, no
  prover message changes it; a complete transcript in state 0 is rejected by the verifier. The
  round-by-round soundness error `ε^rbr_i` bounds, for `x ∉ L`, the probability that the verifier's `i`-th
  message moves the state from 0 to 1. (VERIFIED against the text. Note the book's convention: state 0
  is the state in which the prover is going to lose, and the book's prose calls the move to state 1
  "doomed", the opposite of the usage in Canetti et al.)
- **Definition 31.1.6**: round-by-round *knowledge* soundness with errors `κ^rbr_i`: there is an extractor
  that takes only the prover's messages, such that whenever the state flips with probability above the
  error, the extractor outputs a witness.
- **Theorem 31.2.1**: `ε^sr(s, n, t) ≤ (t + k) · ε^rbr(n)`.
- **Theorem 31.3.1**: `κ^sr(s, n, t) ≤ (t + k) · κ^rbr(n)`, and the resulting state-restoration extractor is
  *straightline*.

### Special soundness (Chapter 30)

- **Definition 30.1.5**: `(a_1..a_k)`-special soundness: a deterministic extractor from any
  `(a_1..a_k)`-tree of accepting transcripts.
- **Theorem 30.4.1**: interactive rewinding knowledge error `≤ 1 − Π(1 − (a_i − 1)/|R_i|) ≤ Σ (a_i − 1)/|R_i|`,
  expected time `Π a_i · τ + …`.
- **Theorem 30.5.1**: rewinding *state-restoration* knowledge error `≤ (t + 1) · Σ_i (a_i − 1)/|R_i|`, expected
  extraction time `(t + 1) · Π a_i · τ + …`. The book describes the proof as "technical" (it occupies about
  25 pages: Definitions 30.5.5–30.5.21), because each rerun of a state-restoration prover may produce a
  different instance.

### What the book gives us and what it does not

- Gives: exact, proved statements of FS (whole-prefix and hash-chain), straightline preservation, RBR ⇒ SR.
- Does not give: anything with a structured reference string, groups, or computational assumptions. Its
  SR games are for *proofs* (unbounded provers); for an *argument* the same reductions go through
  verbatim (they are black-box game hops on the oracle), but the SR notion must be the computational,
  AGM one of Ghoshal–Tessaro or of Chiesa–Guan–Knabenhans–Yu (3f).

### Addendum to 3a: oracle settings and attributions in the book (Chapter 7 and Bibliographic notes)

- **Section 7.2–7.3.** A `(D_1, D_2)`-construction `C` emulates oracle distribution `D_1` from `D_2`
  (Definition 7.2.1). *Extraction-friendly indifferentiability* (Definition 7.2.3) adds a trace translator
  `T_1` that maps the adversary's query traces in the `D_2` world to traces in the `D_1` world. Section 7.3:
  if `(P_1, V_1)` has straightline knowledge soundness error `κ_ARG(λ, n, t)` in the `D_1` setting then
  `(P_1^C, V_1^C)` has straightline knowledge soundness error `κ_ARG(λ, n, b_M(t)) + ε_EF(λ, n, q_V, t)` in the
  `D_2` setting (`b_M` the simulator's query blow-up).
- **Section 7.4.** One random oracle with `σ`-bit output gives `k` independent random oracles with output
  sizes `ℓ_i` by domain separation (`f_i(x) := f((i, x))`) and by *truncation* (if `ℓ_i < σ`) or
  concatenation (`ℓ_i > σ`). Lemma 7.4.3: this construction is EF-indifferentiable with error `ε_EF = 0`.
  **Consequence:** a 128-bit challenge obtained by truncating a 256-bit hash of a domain-separated input
  is, in the ROM, *exactly* a random oracle with a 128-bit range; no loss is incurred by the truncation
  itself. The loss from truncation is entirely in the Schwartz–Zippel terms of the protocol.
- **Bibliographic notes (p. 445–447).** (i) State-restoration soundness was "introduced in [BCS16] for
  IOPs". (ii) The multi-round Fiat–Shamir of Chapter 14 is "a folklore generalization"; the hash-chain
  optimisation of Chapter 15 "is also folklore", and the book states that it contributes "the first
  analysis of the optimization in Chapter 15". (iii) Special soundness ⇒ Fiat–Shamir knowledge soundness
  "was proved by [PS96; BN06] for SPs and by [AFK22] for public-coin IPs". (iv) Round-by-round soundness
  "was introduced for IPs in [CCHLRR18], and for IOPs in [CMS19]"; round-by-round *knowledge* soundness
  "was introduced in [CMS19]"; the book's variant is "a mild strengthening" (the extractor does not see
  verifier randomness). (v) "State-restoration soundness implies, in certain parameter settings,
  round-by-round soundness [Hol19]." (vi) EF-indifferentiability "is adapted from [CO25]" (Chiesa–Orrù).

  I could not open BCS16 (ePrint 2016/116), CCHLRR18 (ePrint 2018/1004) or Holmgren (ePrint 2019/1261)
  themselves; the statements about them in this report are these attributions by Chiesa–Yogev and are
  otherwise NOT VERIFIED against the originals.

---

## 3c. Attema–Fehr–Klooß, "Fiat–Shamir transformation of multi-round interactive proofs" (ePrint 2021/1377; TCC 2022; J. Cryptology 36:36, 2023)

Copy read: the extended (journal) version from the CWI repository, <https://ir.cwi.nl/pub/33324/33324.pdf>.
VERIFIED.

- **Definition 7** (`(k_1..k_μ)`-out-of-`(N_1..N_μ)` special soundness): a polynomial-time algorithm that
  outputs a witness from any `(k_1..k_μ)`-tree of accepting transcripts of a `(2μ+1)`-move public-coin
  proof whose `i`-th challenge set has size `N_i`.
- **Interactive knowledge error (equation (1), from Attema–Cramer–Kohl):**
  `Er(k; N) = 1 − Π_i (1 − (k_i − 1)/N_i)`.
- **Definition 9 / 10 (knowledge soundness of a non-interactive random oracle proof, static / adaptive):**
  there is an extractor with black-box (rewinding) access to the `Q`-query prover, *expected* polynomial
  time, that "implements RO … can arbitrarily program RO", with success probability at least
  `(ε(P*) − κ(|x|, Q)) / q(|x|)` for a polynomial `q`.
- **Definition 11 (Fiat–Shamir):** `c_i = RO_i(a_1, …, a_i)` (static) or `c_i = RO_i(x, a_1, …, a_i)`
  (adaptive), one oracle per round. The paper says that "appropriately adjusted versions" of the results
  apply to chained variants such as `c_i = RO_i(x, i, c_{i−1}, a_i)` "by means of reducing" to Definition 11;
  no bound is stated for the chained variant.
- **Theorem 2 / 3 / 4.** The (adaptive) Fiat–Shamir transformation of a `k`-out-of-`N` special-sound proof is
  (adaptively) knowledge sound with knowledge error `κ_fs(Q) = (Q + 1) · Er(k; N)`.
- **Proposition 2 (extractor cost).** With `K = Π k_i`, the extractor makes an expected number of at most
  `K + Q·(K − 1)` calls to the prover and succeeds with probability at least
  `(ε − (Q+1)·κ) / (1 − κ)`.
- **Theorem 5 (attack on parallel repetition).** For the `t`-fold parallel repetition of a `(2μ+1)`-move
  special-sound protocol there is a `Q`-query prover with success probability
  `≥ (1/2) · Q^μ / μ^{t+μ} · Er(k; N)^t`: the generic `Q^μ` loss is real for some natural protocols.
- **Section 2.4 (arguments).** For *computationally* special-sound protocols (the tree extractor outputs
  either a witness or a solution to a hard problem, e.g. a commitment-binding break) the paper notes
  that the results carry over by enlarging the relation to an "or" relation (Example 1, Bulletproofs).

**Relevance.** This is route (c). The bound is good (`(Q+1)·Σ(k_i − 1)/N_i`), but the extractor is a rewinding,
RO-programming, expected-time machine, and the proof is a multi-level induction over an abstract
sampling game with the negative hypergeometric distribution (Lemmas 1–5, Propositions 1–2). For PLONK
the arities are large: extracting a degree-`< n` polynomial from KZG openings by interpolation needs
`k_i ≈ n + 1` distinct evaluation challenges, so `K = Π k_i` is polynomial only because there are
constantly many rounds; the tree has `≈ n^c` leaves.

---

## 1d / 2c. PLONK (Gabizon, Williamson, Ciobotaru; ePrint 2019/953)

Copy read: the version dated December 11, 2019 hosted by Protocol Labs,
<https://research.protocol.ai/publications/plonk-permutations-over-lagrange-bases-for-oecumenical-noninteractive-arguments-of-knowledge/gabizon2019a.pdf>.
The ePrint record <https://eprint.iacr.org/2019/953> has later revisions (the search engine reports the
last one as 2024) that I could not open; numbering below is that of the December 2019 copy (it matches
the numbering used by the 2023 thesis in 1e: Lemma 2.2, Section 3.1, Lemma 4.7). VERIFIED against that copy.

### Section 2.2: AGM conventions

- **Algebraic adversary**: for `i ∈ {1,2}`, whenever it outputs `A ∈ G_i` it also outputs `v` with
  `A = <v, srs_i>`. *The basis is the SRS only* (both groups).
- **Definition 2.1 (Q-DLOG)**: given `[1]_1, [x]_1, …, [x^Q]_1, [1]_2, [x]_2, …, [x^Q]_2`, output `x`. Note the
  *symmetric* form: `Q` powers in **both** groups, although the protocol's SRS has only `[1]_2, [x]_2`.
- **"Real pairing check" vs "ideal check"**: a real check is `(a·T_1)·(T_2·b) = 0` on the discrete logs of
  the adversary's outputs; the ideal check is the polynomial identity `(R_1·T_1)·(T_2·R_2) ≡ 0` on the
  polynomials given by the representations.
- **Lemma 2.2**: under Q-DLOG, for an algebraic adversary in a protocol with a degree-`Q` SRS, "the
  probability of any real pairing check passing is larger by at most an additive negl(λ) factor than
  the probability the corresponding ideal check holds". Proof: if real passes and ideal fails, the
  non-zero polynomial `R = (R_1·T_1)(T_2·R_2) ∈ F_{<2Q}[X]` has root `x`; factor it. The reduction is
  *tight* (advantage `γ` exactly), so the concrete form is
  `Pr[real passes ∧ ideal fails] ≤ Adv^{Q-DLOG}`.
- **Knowledge soundness in the AGM** (end of Section 2.2): there is an efficient `E` that, "given access
  to all of A's messages during the protocol (including the coefficients of the linear combinations)",
  outputs `ω`; `A` wins if `V` accepts and `(x, ω) ∉ R`. Straight-line, single execution, interactive.

### Section 3: batched KZG (Definition 3.1, Lemma 3.2)

- `gen(d)`: `srs = ([1]_1, …, [x^{d−1}]_1, [1]_2, [x]_2)`. `com(f) = [f(x)]_1`.
- **Knowledge soundness game of Definition 3.1**: (1) `A` outputs commitments `cm_1..cm_t`; (2) `E`, seeing
  `A`'s messages *of that step*, outputs `f_1..f_t ∈ F_{<d}[X]`; (3) `A` outputs points `z_i` and values `s_i`;
  (4) `A` plays the prover of `open`; `A` wins if the verifier accepts and `s_i ≠ f_i(z_i)` for some `i`.
  So extraction is **from the commitment alone, before any opening** — the pattern that Lipmaa–Parisella–Siim
  later single out (Section 5 of this report).
- **Single point**: verifier sends `γ`; prover sends `W = [h(x)]_1`,
  `h = Σ γ^i (f_i − f_i(z))/(X − z)`; check `e(F − v, [1]_2)·e(−W, [x − z]_2) = 1`. Soundness: "e.w.p. t/|F|"
  the combined claim is false, then the ideal check `f(X) − s ≡ H(X)(X − z)` fails, then Lemma 2.2.
- **Two points**: prover sends `W, W'`; verifier samples a further `r, r'` and checks
  `e(F + r z·W + r' z'·W', [1]_2) · e(−r·W − r'·W', [x]_2) = 1`. The soundness of this second batching step
  is described as "a generic method for batch randomized evaluation of pairing equations" and not
  analysed separately.

### Section 4: polynomial protocols and the compiler (Definitions 4.1, 4.3; Lemmas 4.5, 4.7)

- **Definition 4.1** (`(d, D, t, ℓ)`-polynomial protocol): prover sends polynomials of degree `< d` to an
  ideal party `I`; the verifier finally asks `I` whether identities
  `F(X) := G(X, h_1(v_1(X)), …, h_M(v_M(X))) ≡ 0` hold, `deg F < D`.
- **Definition 4.3** knowledge soundness of a polynomial protocol: an efficient `E` that sees the
  prover's messages to `I`; the probability that `V_poly` accepts and `(x, ω) ∉ R` is negligible.
  Information-theoretic ("for any strategy of P_poly"), straight-line.
- **Lemma 4.5 / Claim 4.6**: an `S`-ranged protocol becomes a polynomial protocol with one more prover
  polynomial (the quotient), at the cost of `1/|F|` (independent random `a_i`) or `k/|F|` (powers of one
  `a`).
- **Lemma 4.7**: a public-coin polynomial protocol with one identity compiles into a protocol "with
  knowledge soundness in the Algebraic Group Model under 2d-DLOG". Proof: the extractor feeds the
  commitments to the PCS extractor and the resulting polynomials to the polynomial-protocol extractor;
  events `A` (identity holds, witness bad: negl by Definition 4.3), `B` (some opening wrong but `open`
  accepts: negl by Definition 3.1), and otherwise `F ≢ 0` but `F(x) = 0` ("happens w.p. negl(λ)").
- **Linearisation ("an optimization by Mary Maller")**: described after Lemma 4.7 with the sentence
  "We claim that the reduction of Lemma 4.7 can be changed"; no proof is given.

### What is missing or informal, for our purpose

1. Every statement is asymptotic; the explicit error terms (`t/|F|`, `k/|F|`, `D/|F|`) are in the proofs,
   never collected. A collected interactive bound is in the thesis of 1e.
2. Fiat–Shamir is not analysed: Section 2.1 says only that "we implicitly assume we can get" the
   non-interactive protocol "using the Fiat-Shamir transform/a random oracle".
3. Lemma 2.2 is a statement about "any real pairing check" in "a protocol", with no fixed game. The
   2023 thesis (1e) calls it "a powerful, but informally stated" lemma and replaces it by direct
   reductions.
4. The linearisation step has no proof in the paper (see 4c, 4d, 5b for what was later shown).
5. The extractor composes a PCS extractor with a PIOP extractor — the composition pattern criticised by
   Ghoshal–Tessaro (3d); here it is harmless because the representation basis is the SRS throughout.

---

## 1e. Sefranek, "How to Simulate PLONK" (TU Wien diploma thesis, 2023, supervised by G. Fuchsbauer)

Copy read: <https://repositum.tuwien.at/bitstream/20.500.12708/188597/1/Sefranek%20Marek%20-%202023%20-%20How%20to%20Simulate%20PLONK%20A%20Formal%20Security%20Analysis%20of%20a...pdf>.
VERIFIED. A thesis, not a peer-reviewed paper; but it is the only place I found where the *interactive*
AGM knowledge-soundness bound of PLONK is written out term by term, with direct reductions.

- **Definition 2.2 (d-DLog)**: given `g_1^{α^i}` and `g_2^{α^i}` for `i ≤ d` (both groups), output `α`.
- **Section 2.9**: "the only group elements given to an adversary will be the ones contained in the
  structured reference string", hence a commitment output by an algebraic adversary "implicitly"
  defines a polynomial of degree `≤ d`.
- **Section 4.2.2 (single-point batched KZG opening, `k` polynomials)**:

      Pr[accept ∧ ∃i: y_i ≠ f_i(x)]  ≤  (k − 1)/p + ε_{d-DLog}            (equations (4.9)–(4.10))

  Proof: split on whether `F(X) := Σ α^{i−1}(f_i(X) − y_i) ≡ Q(X)(X − x)`. If yes, `α` is a root of a
  non-zero polynomial of degree `k − 1`. If no and the pairing check passes, `F(X) − Q(X)(X − x)` is
  non-zero of degree `≤ d + 1` with root `τ`; factor it. The thesis says explicitly that this replaces
  PLONK's Lemma 2.2 by "a direct reduction to the d-DLog assumption in the AGM".
- **Section 4.3 (ℓ evaluation points, random combination of the ℓ pairing equations)**:

      Pr[accept ∧ ∃i,j: y_{i,j} ≠ f_j(x_i)]  ≤  (k − 1)/p + (ℓ − 1)/p + ε_{d-DLog}        (equation (4.20))

- **Section 5.1.1 (compiler)**: `Pr[V accepts ∧ F ≢ 0] ≤ ε_Open + deg F / p` (equations (5.7)–(5.8)).
- **Section 7.3 (PLONK, interactive)**, with `n` gates and an SRS of degree `n + 2`:

      ε_PLONK  ≤  3n/p + 2·(max(4(n+2), 2n+2) + 2)/p + 6/p + 1/p + ε_{(n+2)-DLog}  =  (11n + 27)/p + ε_{(n+2)-DLog}
                                                                                        (equations (7.8)–(7.9))

  "with a linear dependence on the circuit size n". The thesis stresses that the bound "is obtained in
  the algebraic group model" and holds only against adversaries that derive group elements "as linear
  combinations of the group elements contained in PLONK's structured reference string".
- Fiat–Shamir: only described (Section 7.3: hash of SRS, preprocessed input, public inputs and all
  previous proof elements; the thesis cites the "Frozen Heart" class of attacks as the reason to
  include all of them). No non-interactive bound.

**Use for us.** The template `(Schwartz–Zippel terms)/|S| + ε_{D-DLog}` with every term attributed to a
protocol step is exactly what the per-round `BadCh` sets of route (a) need. For a challenge set `S` the
denominators `p` become `|S|` (Section 6).

---

## 4a. Ganesh, Khoshakhlagh, Kohlweiss, Nitulescu, Zając, "What makes Fiat–Shamir zkSNARKs (updatable SRS) simulation extractable?" (ePrint 2021/511, SCN 2022)

Copy read: <https://research.protocol.ai/publications/what-makes-fiatshamir-zksnarks-updatable-srs-simulation-extractable/ganesh2022.pdf>.
VERIFIED.

- **Model**: AGM + ROM + updatable SRS; rewinding extractor.
- **Fiat–Shamir (Section 2.2)**: `c_i = H(π̃[0..i])` with `π̃[0..j] = (x, a_1, c_1, …, a_{j−1}, c_{j−1}, a_j)`:
  whole prefix, statement included.
- **Definition 5 (rewinding-based knowledge soundness, RBKS)**: an expected-PPT tree builder `T` that
  outputs an `(n_1..n_μ)`-tree of accepting transcripts (each accepting "with respect to a local
  programming of the random oracle") and a PPT extractor on trees; security loss `ε_ks(λ, acc, q)`.
- **Lemma 4** restates Attema–Fehr–Klooß Proposition 2 (tree builder succeeds with probability
  `(acc − (q+1)ε_err)/(1 − ε_err)`, expected `N + q(N − 1)` runs). Footnote 11: an earlier version "had its
  own forking lemma generalization".
- **Definition 6 (`(q_1, q_2)`-dlog)**: powers `[χ^i]_1, i ≤ q_1` and `[χ^i]_2, i ≤ q_2`; asymmetric, so the
  assumption can be matched to the actual SRS (`q_2 = 1`). Lemma 3: it implies the updatable variant.
- **Lemma 6 (PLONK)**: `P_FS` is `(3, 3n + 6)`-rewinding-based knowledge sound against algebraic adversaries
  making `q` random-oracle queries, with

      ε_ks(λ, acc, q)  ≤  1 − (acc − (q + 1)(3n + 5)/p) / (1 − (3n + 5)/p)  +  (3n + 6)·ε_udlog(λ),

  `ε_udlog` for the `(n + 5, 1)`-udlog assumption. Technique: build a tree that branches only after the
  third prover message (on the evaluation challenge), use the AGM to replace each real verifier by the
  ideal verifier (one dlog reduction per transcript, hence the factor `3n + 6`), then **interpolate**
  the committed polynomials from `3n + 6` evaluations.
- **Theorem 1**: unique response + trapdoor-less ZK + RBKS ⇒ simulation extractability with
  `ε_se(λ, acc, q) ≤ ε_ks(λ, acc − ε_ur, q)`.

**Observations (mine, not the paper's).** (i) Even in the AGM this proof extracts by rewinding and
interpolation; the AGM is used only for the real-to-ideal verifier step. (ii) The "Conclusion"
paragraph of Lemma 6 infers validity of the witness from a tree that branches only on the evaluation
challenge, with `β, γ, α` fixed across the tree; the dependence of the copy-constraint argument on
`β, γ` being unpredictable is not discussed in that paragraph. I did not find the missing step
elsewhere in the paper; later work (4e) treats PLONK as special-sound with branching in every round.
(iii) The loss has the unusual shape "1 − (…)": it is a bound on failure given acceptance probability
`acc`, not an additive knowledge error.

---

## 4b. Faonio, Fiore, Kohlweiss, Russo, Zając, "From polynomial IOP and commitments to non-malleable zkSNARKs" (ePrint 2023/067, TCC 2023)

Copy read: the TCC proceedings version from EURECOM,
<https://www.eurecom.fr/publication/7419/download/sec-publi-7419.pdf>. VERIFIED for what is quoted; the
compiler theorem is only stated informally in this version ("refer the reader to [24]", the full
version, which I could not open).

- **Definition 1 (algebraic algorithm)**: representation "relative to all previously received group
  elements", including elements returned by oracles.
- **Definition 6 (d-DL)**: powers up to `d` in both groups.
- **Theorem 1**: KZG evaluation proofs are policy-based simulation-extractable in the AGM (with a random
  oracle), with advantage `O(ε_{(Q_x+d+1)-DL}) + O(ε_{Aff-MDH}) + poly(λ)·deg(h)/q`. The policy requires
  that the evaluation point of the forgery was obtained from the random oracle *after* querying it on
  the commitment ("hashing check").
- **Section 5, Theorem 2 (informal)**: a PIOP that is "state-restoration straight-line extractable",
  bounded zero-knowledge and "compiler-safe" (Definition 15), compiled with a compilation-ready
  CP-SNARK, gives a simulation-extractable universal zkSNARK. Footnote 16: classical knowledge
  extractability implies the state-restoration notion "through complexity leveraging". Footnote 17: one
  CP-SNARK is assumed for both statement kinds because of "the security guarantees when we compose
  protocols in the AGM".

**Relevance.** This is the first of two papers (with 4c) that phrase the PIOP requirement exactly as
*state-restoration straight-line knowledge soundness of the PIOP*, i.e. the information-theoretic half
of routes (a)/(b). Asymptotic only.

---

## 4c. Faonio, Fiore, Russo, "Real-world universal zkSNARKs are non-malleable" (ePrint 2024/721, ACM CCS 2024)

Copy read: <https://www.eurecom.fr/publication/7667/download/sec-publi-7667.pdf>. VERIFIED.

- **The linearisation trick is not sound in general** (Introduction, "On the (in)security of the
  linearization trick"): PLONK's "general recipe is not always sound". Counter-example (attributed to
  Lipmaa–Parisella–Siim 2023): with an *obliviously sampled* group element `c` (no known representation),
  set `(c_A, c_B, c_C) = (c, [b]_1, −b·c)`; the linearisation commitment for `A(x)·B(x) + C(x)` is then `[0]_1`
  for every `x`, so the adversary opens it without knowing `A` or `C`. Generalisation: the attack works
  "whenever the polynomials A_i are linearly dependent". The paper states that linear independence
  "holds for the subset of polynomials chosen for this optimization in PLONK".
- **Corollary 1**: "PLONK and Marlin are knowledge-sound in the AGMOS."
- **Definition 23**: state-restoration (straight-line) proof of knowledge for a PIOP (game in Fig. 3:
  the prover may return to any previously seen verifier state; the extractor gets the oracle
  polynomials of the final transcript).
- **Theorem 4**: a compiler-safe PIOP that is state-restoration straight-line extractable (and bounded
  ZK, with simulation-friendly oracles), compiled *with* the linearisation trick over KZG, is zero-knowledge
  and strong simulation-extractable in the AGM (non-programmable random oracle; the introduction adds:
  "assuming the one-more" discrete-log-type assumption for the SE part).

**Relevance.** (i) In the *plain* AGM, where every prover commitment has a representation over the SRS,
the linearisation step is unproblematic: the linearised commitment has the representation obtained by
linearity, and the argument is the ordinary real-to-ideal step. The counter-example needs group
elements without representation. (ii) A verifier whose linearisation differs from PLONK's (halo2-style
verifiers typically open all columns and do *not* linearise with scalar evaluations multiplying
commitments, or do so in a different pattern) must have its own independence condition checked if one
wants the stronger AGMOS statement.

---

## 4d. Lipmaa, Parisella, Siim: Plonk from falsifiable assumptions (ePrint 2024/994, CRYPTO 2025; ePrint 2024/173, Eurocrypt 2024; ePrint 2023/1504, TCC 2023)

**Access.** NOT VERIFIED against the papers: `eprint.iacr.org` refuses automated fetches and the author's
publication page (<https://kodu.ut.ee/~lipmaa/papers/>) links only to ePrint and Springer. What follows
is from (i) the authors' seminar slides "Plonk is sound and your money is safe" (May 2025),
<https://crypto.cs.ut.ee/uploads/Seminars/Parisella.May.2025.pdf>, which I read in full, and (ii) the
abstract of 2024/994 as returned by a search engine. Treat every statement as a pointer, not a citation.

- **The claimed gap in AGM proofs of KZG-based SNARKs** (slides, "The bug: KZG Extractability [LPS 2023]"):
  the AGM extractor outputs the polynomial "from the commitment alone", without an opening; the slides
  say the Plonk and Lunar proofs rely on this, and that in the AGM *with oblivious sampling* (AGMOS,
  2023/1504: the adversary can sample group elements without knowing a representation, e.g. by
  hashing to the curve) it fails. Their repair: KZG is "special-sound" and black-box extractable only
  *after* openings at `deg + 1` points (interpolation), under the **ARSDH** assumption (adaptive rational
  strong Diffie–Hellman: given the commitment key, output a set `S` of `n + 1` points, a non-zero `[g]_1`
  and `[φ]_1` with `e([g]_1, [1]_2) = e([φ]_1, [Z_S(σ)]_2)`).
- **Result for Plonk** (slides; abstract of 2024/994): *interactive* Plonk has computational special
  soundness under ARSDH and a second falsifiable assumption, SplitRSDH (needed for the linearisation
  step; two small protocol modifications need only ARSDH plus a simpler variant). Fiat–Shamir then
  gives knowledge soundness in the ROM, with no AGM. The abstract adds that earlier work of this line
  "did not consider various batching optimizations".
- **On the security loss** (slides): Fiat–Shamir from (multi-round) knowledge soundness loses `Q^μ`;
  from special soundness it loses `Q` (the Attema–Fehr–Klooß theorem, 3c). The slides' headline is
  "Plonk is tightly knowledge-sound in the ROM"; I could not check in what sense "tightly" is meant
  (the AFK extractor is expected-time and rewinding; see 3c).
- **Linearisation** (slides): "Secure in AGM / Insecure in the plain model"; knowledge-sound in AGMOS
  under conditions (the result of 4c); "cannot be special-sound" in general, while Plonk's variant is
  handled by SplitRSDH.
- Follow-ups (titles and abstracts only, NOT VERIFIED): Lipmaa, "Plonk is simulation extractable in
  ROM under falsifiable assumptions" (ePrint 2025/1759, TCC 2025); Külaots, Lipmaa, Parisella, Siim,
  "Special soundness and binding properties: a framework for tightly secure zk-SNARKs" (ePrint
  2026/326, Eurocrypt 2026), whose abstract says KZG batching optimisations are added to the compiler
  and shown to preserve computational special soundness.

**Relevance.** This line is the state of the art for route (c) and avoids the AGM altogether, at the
price of (i) new assumptions (ARSDH, SplitRSDH), (ii) a tree extractor with rewinding and expected
running time, (iii) protocol-specific special-soundness arguments for every sub-argument. It also
supplies the sharpest criticism of route (a): the straight-line AGM extractor is an artefact of the
model.

## 4e. Chiesa, Guan, Knabenhans, Yu, "On the Fiat–Shamir security of succinct arguments from functional commitments" (ePrint 2025/902, CRYPTO 2026)

**Access.** NOT VERIFIED: no accessible copy (ePrint blocked; Springer behind login; author pages 404).
From the abstract as returned by search engines: a functional IOP with *state-restoration* security,
compiled with a functional commitment scheme with a state-restoration variant of *function binding*,
then Fiat–Shamir, is secure in the ROM; the paper includes a "modular security proof of Plonk" in the
ROM from falsifiable Diffie–Hellman-type assumptions (one talk description names ARSDH). This is the
only work I found that gives a *generic* theorem of the shape "state-restoration PIOP + commitment
property ⇒ Fiat–Shamir security" without the AGM. Its exact bound must be read before relying on it.

---

## 3e. Chiesa, Orrù, "A Fiat–Shamir transformation from duplex sponges" (ePrint 2025/536, TCC 2025) and its Lean formalisation

**Access.** Paper NOT VERIFIED (ePrint blocked). Read instead: the authors' slides,
<https://permutationbasedcrypto.org/2025/files/Michele_Orru.pdf> (VERIFIED as slides), and the IETF
draft that implements it (Section 7 below).

- The slides distinguish three transformations: **canonical** (`ρ_i = f_i(x, α_1, …, α_i)`, one oracle per
  round, whole prefix), **hash-chain** (`ρ_1 = f_1(x, α_1)`, `ρ_i = f_i(ρ_{i−1}, α_i)`), and **duplex sponge**
  (absorb prover messages, squeeze verifier messages, over an ideal permutation). They state "Neither
  canonical nor hash-chain is used in practice" and "There's no rigorous analysis of any of these"
  (meaning the deployed ad-hoc transcripts).
- Bound on the slides: (knowledge) soundness of the duplex-sponge transformation is
  `ε_sr + O(t² / |Σ|^c)` (state-restoration error of the IP plus a term quadratic in the number `t` of
  permutation queries over the capacity); a generic indifferentiability argument would give a cubic term.
- Proof strategy on the slides: duplex-sponge FS → canonical FS (their "main lemma": a reduction that
  maps the adversary and its query trace, additive error `O(t²/|Σ|^c)`) → state-restoration soundness
  of the IP → (round-by-round soundness, or special soundness via Attema–Fehr–Klooß).

**Lean status (decision-relevant).** ArkLib pull request #1552, "prove canonical Fiat–Shamir security and
add the duplex-sponge construction", <https://github.com/Verified-zkEVM/ArkLib/pull/1552>, merged
4 December 2026. As described on the PR page (read through a summarising fetch; NOT checked against
the code):
- `canonicalFiatShamir_soundness` mirrors CO25 Theorem 3.18: adaptive soundness of the canonical
  (whole-prefix, salted) Fiat–Shamir argument from state-restoration soundness, "with the same error
  and query budget";
- `CanonicalFS.knowledgeSoundness_of_srKnowledgeSoundnessWithExtractor`: *straight-line* knowledge
  soundness from state-restoration knowledge soundness, "adapted from" CO25 Theorem 3.19 (the extractor
  may use private randomness and reads the query log);
- reported axiom check: only `propext`, `Classical.choice`, `Quot.sound`;
- **not** done: quantitative soundness of the duplex-sponge construction (follow-up work); nothing on
  the hash-chain construction; no rewinding extractor.
An earlier attempt at the duplex-sponge theorems (PR #848,
<https://github.com/Verified-zkEVM/ArkLib/pull/848>) was closed unmerged, conditional on an unproved
"key lemma".

So the generic step "state-restoration (knowledge) soundness ⇒ canonical Fiat–Shamir (knowledge)
soundness" already exists sorry-free in the library the project depends on, for the *whole-prefix,
per-round-oracle* transformation. What does not exist anywhere in Lean is the bridge from the
canonical transformation to a *single-hash chain* transcript such as the one used here.

---

## 5. AGM + ROM modelling

### 5a. What the algebraic adversary must output, and over which basis

- Fuchsbauer–Kiltz–Loss (ePrint 2017/620, CRYPTO 2018). NOT VERIFIED against the paper (no accessible
  copy). The definition as restated by three papers I did read, consistently: an algorithm is algebraic
  if for every group element it outputs it also outputs a representation over the group elements it
  has received so far (GKKNZ Section 5.1; FFKR Definition 1, "relative to all previously received
  group elements", including oracle answers; thesis of 5c, Definition 2.1).
- In a KZG-based SNARK with a universal SRS and no other group-element inputs, the basis is the SRS:
  PLONK Section 2.2 and the thesis of 1e Section 2.9 say so explicitly. Elements of the verifying key
  (fixed/selector/permutation commitments) are themselves SRS combinations *if the key is honestly
  derived from a circuit*; with a key that is only assumed to satisfy a predicate, the predicate must
  supply the polynomials behind the key commitments (they are then constants of the game, not
  adversary outputs).
- Two-group subtlety: PLONK's Q-DLOG (Definition 2.1) gives `Q` powers in both groups, which is stronger
  than what the SRS provides (`[1]_2, [τ]_2`). GKKNZ Definition 6 uses the asymmetric `(q_1, q_2)`-dlog,
  which matches the SRS; a formal statement should use the asymmetric form.

### 5b. Random-oracle queries that contain group elements

- Ghoshal–Tessaro (3d): the algebraic prover's representations are available to the extractor at the
  time of each oracle query (the extractor is "online": it sees the query transcript with
  representations). This is what makes extraction straight-line in the Fiat–Shamir setting: every
  commitment that appears in a hash query that matters comes with its SRS representation.
- What must be stipulated in a formal game: the adversary's *oracle queries* are byte strings, not
  group elements. Either (i) the game requires a representation only for group elements in the final
  output (statement and proof), and the extractor works from those — this suffices for a straight-line
  extractor that runs after the fact, since the proof contains all commitments; or (ii) the game
  requires representations at query time (GT's online extraction). Option (i) is simpler and enough for
  the "BadCh" analysis as long as the bad-challenge sets are defined from the *final* representations and
  one argues over the query that produced each challenge of the final proof. The delicate point is
  that the adversary may choose its representations after seeing challenges; the standard remedy is
  that the represented polynomial is determined by the group element up to a `q`-DLOG break (two
  different representations of one element give a non-zero polynomial vanishing at `τ`). This "uniqueness
  of representation" lemma is needed explicitly and is usually left implicit.
- Marlin's footnotes 12–13 (Section 2a of this report) already note that the random oracle is
  modelled as returning field elements, so that the adversary receives no group elements from it.
  With a hash-to-field oracle (as here: Keccak digest reduced modulo `r`), oracle answers add nothing
  to the basis, and the oblivious-sampling issue of 5c does not enter *through the oracle*.

### 5c. Criticisms of the AGM that bear on the statement

- **Oblivious sampling** (Lipmaa–Parisella–Siim 2023/1504; NOT VERIFIED directly; via 4c, 4d and the
  thesis below): on elliptic curves one can produce group elements with no known representation (hash
  to curve, or simply choosing an `x`-coordinate). A real adversary is therefore not algebraic in the
  FKL sense. In AGMOS the representation may involve such sampled elements, and "extract from the
  commitment alone" is no longer justified.
- **Stejskal, "On the power of algebraic group models"** (master thesis, Charles University, 2025,
  supervised by P. Hubáček), <https://dspace.cuni.cz/bitstream/handle/20.500.11956/199269/120507061.pdf>.
  VERIFIED. Theorem 2.9: in the AGM, any PCS that is evaluation binding, "AGM-clear" (the representation
  of a commitment reveals a polynomial of the right degree committing to it) and whose honest proofs
  can be algebraically explained, *is extractable*, by a universal extractor that reads only the
  commitment's representation. Proof: run the revealer, open honestly, and any discrepancy with the
  adversary's opening breaks evaluation binding. The thesis reads this as evidence that "the AGM may
  not be suitable for proving extractability". Section 3.4 shows that the AGM proof of KZG
  extractability (after an opening) lifts to AGMOS under the FPR and TOFR assumptions (Corollary 3.6).
  A related ePrint by Belohorec and Hubáček (2026/201, title only, NOT VERIFIED) is about lifting AGM
  security to AGMOS.
  **This theorem is useful to us in the other direction**: it is the shortest formal route to KZG
  extractability in the AGM — *evaluation binding (a standard-model property, reducible to q-SDH by KZG
  Theorem 3.2, Section 1a) plus reading the representation*. It needs a representation only for the
  commitment, not for the opening proof.
- **Zhandry, "To label, or not to label (in generic groups)"** (ePrint 2022/226) and **Katz, Zhang,
  Zhou, "An analysis of the algebraic group model"** (ePrint 2022/210, Asiacrypt 2022). NOT VERIFIED
  (no accessible copy; NSF PAR returned HTTP 500 twice). From memory, marked as such: both argue that
  the AGM is not formally "between" the standard model and the generic group model as originally
  claimed, and that the AGM as a restriction on adversaries is hard to define rigorously for
  adversaries that receive group elements inside other data. Check before citing.
- **Non-composability** (Ghoshal–Tessaro, 3d): AGM extractability of a sub-protocol does not compose
  into AGM extractability of the whole, because the basis of the outer adversary differs. A formal
  development should therefore *not* prove "KZG is AGM-extractable" as a black box and then compose;
  it should prove the real-to-ideal step directly for the whole verifier's pairing equation.

### 5d. Consequences for the statement to formalise

1. State the model as an explicit hypothesis of the theorem: the adversary returns, with its proof,
   for every G1 element of the proof a coefficient vector over the G1 part of the SRS. Nothing is
   required of oracle queries.
2. State the algebraic assumption in asymmetric form (`(N, 1)`-DLOG, or `N`-SDH if the route through
   evaluation binding is taken).
3. Say in the documentation that the theorem does not cover adversaries that hash to the curve or
   sample points obliviously; cite 4c (Corollary 1: PLONK and Marlin are knowledge-sound in AGMOS, with
   a linear-independence condition on the linearisation) as the reason to believe the restriction is
   benign, and note that this verifier's own linearisation pattern would need that condition checked
   for an AGMOS statement.

---

## 6. Challenges that are not uniform field elements

### 6a. What the literature gives

- **Challenge from a subset `S ⊆ F`.** Ghoshal–Tessaro Lemma 1 (3d) is Schwartz–Zippel over a subset:
  a non-zero polynomial of total degree `d` vanishes on a uniform point of `S^n` with probability at
  most `d/|S|`. Every "bad challenge" term of the form `deg/|F|` in PLONK, in Marlin and in the thesis
  of 1e becomes `deg/|S|`.
- **Fiat–Shamir term.** Ghoshal–Tessaro Theorem 2 has the additive term `(q + 1)/2^{sLen}`, where the
  denominator is the size of the smallest challenge set; Theorem 3 (fully adaptive, proof omitted in
  the proceedings version) has the form `q·ε + p_fail` with `ε` the largest bad-challenge density.
- **Truncating an oracle's output** is lossless in the random-oracle model (Chiesa–Yogev Section 7.4,
  Lemma 7.4.3: domain separation and truncation give independent oracles with error 0). So "128 bits
  of a 256-bit digest" is a uniform 128-bit string.
- **Bias from reduction modulo the field order.** The IETF draft of Section 7 asks for `Ns + 16` bytes
  per scalar so that the reduced value is within `2^-128` of uniform (draft-04, Section 3.2/A.1 as
  summarised by the fetch tool).
- **Short independent coefficients for batching** (the "small exponents test" of Bellare, Garay and
  Rabin, Eurocrypt 1998; from memory, NOT VERIFIED): a random linear combination with independent
  uniform `ℓ`-bit coefficients catches a false claim except with probability `2^-ℓ` in a prime-order
  group. Marlin's "admissible query sampler" (Definition 6.5, 2a) is the hook for non-uniform
  evaluation points.
- I found **no** paper that analyses coefficients of the form "low bits of the successive powers of one
  challenge". Searches for literature on truncated challenge powers returned nothing relevant.

### 6b. What this verifier actually does (read from the repository, not from a paper)

Sources: `formal/Midfall/Reference/Exec/Transcript.lean` (`squeezeChallenge`), `Common/Codec.lean`
(`frOfDigest`), `Exec/Arith.lean` (`truncate`, `truncatedPowers`), `Exec/Kzg/MultiOpen.lean`
(`buildQ`, `phaseB`, `finalCom`, `vCalc`), and the Rust they port (`proofs/src/utils/arithmetic.rs`,
`truncate` and `truncated_powers`).

1. **Every challenge is `digest mod r`**, with a 256-bit digest and `r ≈ 0.4528·2^256` (BLS12-381 scalar
   field). The result is *not* close to uniform on `F` in statistical distance (each residue has 2 or 3
   preimages; no extra bytes are squeezed). For soundness this does not matter: what is needed is a
   bound on point probabilities. In the random-oracle model each field element is hit with
   probability at most `3/2^256`, so for any set `B ⊆ F`

       Pr[challenge ∈ B]  ≤  3·|B| / 2^256   ( ≈ 1.36·|B|/r ).

   The formal development should therefore carry a *max-probability* parameter for the challenge
   distribution (not a statistical distance to uniform, and not `1/|F|`).
2. **`x3` (the evaluation point of the multi-open quotient) is `truncate(x3raw)`**: the low 16 bytes of
   the reduced challenge. This is a challenge from `S = [0, 2^128)`, slightly non-uniform; a point of `S`
   has probability at most `3·⌈r/2^128⌉/2^256 ≈ 1.36·2^-128`. Schwartz–Zippel terms at `x3` become
   `≈ 1.36·deg/2^128`. This is the case the literature covers.
3. **The batching coefficients for `x1` (within a point set) and `x4` (final combination) are
   `truncate(x^j)` for `j = 0, 1, 2, …`**, i.e. the low 128 bits of each *power* of an untruncated
   challenge (`truncated_powers(base) = powers(base).map(truncate)`), with `truncate(x^0) = 1`. These
   coefficients are not a polynomial function of `x`, so the usual argument for batching by powers
   (a non-zero polynomial of degree `n − 1` in the challenge) does **not** apply, and they are not
   independent, so the small-exponents argument does not apply either.
4. `x2`, and all PIOP challenges (`θ, β, γ`, the trash challenge, `y`, `x`), are not truncated.

### 6c. The proof obligation created by item 3

Let `T : F → F` be "low 128 bits of the canonical representative". The batching steps are sound if
the following holds, for the relevant numbers `n` of combined claims:

    (TP_n, δ)   for every non-zero e ∈ F^n :   Pr_x [ Σ_{j<n} T(x^j)·e_j = 0 ]  ≤  δ,

where `x` has the challenge distribution of item 1. In the AGM analysis `e_j` is the difference
between the claimed and the true value of the `j`-th combined item at one point, fixed before `x` is
derived; `n` is the number of commitments in a point set (for `x1`) or the number of point sets plus
one (for `x4`).

- `n ≤ 2`: elementary. The condition fixes `T(x)`, and at most `⌈r/2^128⌉` field elements share their
  low 128 bits, so `δ ≤ 3·⌈r/2^128⌉/2^256 ≈ 1.36·2^-128`.
- `n ≥ 3`: I know of no proof and found none. The statement is a joint-distribution property of the low
  bits of `x, x², …` modulo `r`; the intervals involved have length about `√r`, which is the range where
  the standard character-sum estimates give nothing. The natural conjecture is `δ = O(2^-128)`.
- **Numerical sanity check (toy sizes only, my own experiment, not evidence at cryptographic size).**
  For primes `r` of 12 to 16 bits and `T` = low 6 to 8 bits, I computed exhaustively the largest number
  of `x` on any line `e_0 + T(x)e_1 + T(x²)e_2 = 0`, and sampled 20 000 random planes for three powers.
  The maximum stayed within a factor 1.17 to 1.31 of the baseline `r/2^{bits}` (the count for the line
  `T(x) = a`), the factor decreasing as `r` grows:

  | `r` | kept bits | baseline | max over all lines (2 powers) | max over sampled planes (3 powers) |
  |---|---|---|---|---|
  | 3769 | 6 | 59 | 77 | 81 |
  | 7537 | 7 | 59 | 75 | 70 |
  | 14843 | 7 | 116 | 150 | 150 |
  | 29443 | 8 | 116 | 142 | 153 |
  | 59359 | 8 | 232 | 272 | 272 |

  Program: `/private/tmp/claude-501/s/138256459595/scratchpad/research/proto11/truncpow.c`. Consistent
  with the conjecture, no more.

**Recommendation for the spec.** Do not hide this inside a Schwartz–Zippel lemma. Make `(TP_n, δ_TP)` an
explicit, named hypothesis of the final theorem (a property of the field and of `T`, independent of
groups, hashes and adversaries), prove the case `n ≤ 2`, and let the final bound carry `δ_TP`
symbolically. The alternative, a theorem only for the feature flag off, would not cover the deployed
configuration. The documentation should say plainly that this is the one step of the argument for
which no published analysis was found.

### 6d. Effect on each term of the bound (128-bit configuration)

| Step | Challenge | Term |
|---|---|---|
| PIOP rounds (`θ, β, γ`, trash, `y`, `x`) | `digest mod r` | `3·|Bad|/2^256` each, `|Bad|` a degree |
| `x2` (across point sets, by powers) | `digest mod r` | `3·(#sets − 1)/2^256` |
| `x1` (within a point set) | truncated powers | `(#sets × #points)·δ_TP` |
| `x3` (evaluation point) | 128-bit | `≈ 1.36·deg/2^128` |
| `x4` (final combination) | truncated powers | `δ_TP` |
| hash-chain bookkeeping (Section 7) | 256-bit digests | `O(Q²/2^256)` |
| algebraic step | — | `Adv^{(N,1)-DLOG}` (or `N`-SDH) |

After Fiat–Shamir each per-round term is multiplied by the number of oracle queries (Section 8), so
the dominant terms are `Q·1.36·deg/2^128` and `Q·(…)·δ_TP`: about `128 − log2(Q) − log2(deg)` bits. The
Rust source's own comment on `truncate` already warns that 128 bits "may not be enough entropy
depending on the application".

---

## 7. Transcript design

### 7a. Requirements stated in the literature

- **Bind everything public.** The thesis of 1e (Section 7.3) and the weak-Fiat–Shamir literature it
  cites require the hash input to include the SRS (or a key derived from it), the preprocessed input
  and the public inputs. Chiesa–Yogev Remark 15.2.10: in the hash-chain construction "it suffices for
  the hash chain to start with the instance" to get adaptive soundness, with no extra factor `t`.
- **Unambiguous encoding.** IETF draft `draft-irtf-cfrg-fiat-shamir-04`
  (<https://www.ietf.org/archive/id/draft-irtf-cfrg-fiat-shamir-04.txt>; read through a summarising
  fetch, so section numbers are lightly verified): prover messages are encoded with prefix-free
  encodings that have an efficiently computable left inverse (the extractor uses it); the instance
  encoding is non-empty and prefix-free; canonical deserialisation, trailing bytes rejected; a 32-byte
  session identifier derived with a domain separator; scalars obtained by squeezing `Ns + 16` bytes;
  the hash must be "extraction-friendly and simulation-friendly indifferentiable" in the sense of
  Chiesa–Orrù; knowledge soundness is claimed from state-restoration knowledge soundness with a loss
  quadratic in the number of queries. The draft covers duplex sponges (SHAKE128, TurboSHAKE128); it
  does not treat Merkle–Damgård or digest-chaining transcripts.
- **One oracle per round, or an identifiable start of the chain.** Chiesa–Yogev Remark 15.1.2: with a
  single oracle, queries of different rounds may have the same format; the adversary "can create a
  long hash chain and after that decide which segment" to use, and the soundness error is "(roughly)
  k times larger". Per-round oracles avoid this because first-round queries "determine the start of
  a hash chain". Section 7.4 of the book: per-round oracles can be obtained from one oracle by domain
  separation at no cost.

### 7b. The transcript of this verifier (read from `formal/Midfall/Reference/Exec/Transcript.lean` and `Exec/Verifier.lean`)

- State = the bytes absorbed since the last squeeze. Squeeze: `d = H(state)`; `state := d` (the 32-byte
  digest); the challenge is `d mod r`. Two squeezes in a row give `d' = H(d)`.
- So with prover messages `m_0, m_1, …` (each the concatenation of fixed-width encodings):
  `d_1 = H(m_0)`, `d_{i+1} = H(d_i ‖ m_i)`. This is the book's hash-chain construction with three
  differences: (i) **one** hash for all rounds, no domain separation, no salt; (ii) the chain value is
  the 256-bit digest while the challenge is a non-injective function of it (`mod r`, and for `x3` also a
  128-bit truncation); (iii) the first block is `vk.transcriptRepr ‖ committed instances ‖ (length, values)
  per instance column ‖ first-round commitments`.
- The verifying key enters as a single scalar `transcriptRepr`, which the Lean port imports rather
  than recomputes (the port's own docstring says this makes the key binding "an assumption about the
  importer").
- `read` absorbs a re-encoding of the *decoded* value, and decoding rejects non-canonical scalars; so
  the absorbed string is an injective function of the decoded proof, given a fixed read schedule.
- There are no length prefixes or tags between items; the parse of an absorbed block is determined by
  the read schedule, which is a function of the verifying key (and of the number of proofs).
- Rounds with an empty prover message exist (`β` then `γ`; `x1` then `x2`).

### 7c. Is there a theorem that covers it? No; what has to be proved

The book's Theorem 15.2.1 / 16.1.1 (`ε^sr + t²/2^λ`, straight-line knowledge soundness preserved) is
for per-round oracles and for chain values that *are* the challenges; Ghoshal–Tessaro and the ArkLib
theorem are for whole-prefix hashing. For this transcript a **query-bookkeeping lemma** is needed,
in the style of the book's `Backtrack` argument (Section 15.2: events `E_col`, `E_inv`, Claim 15.2.5,
Lemma 15.2.7). Sketch of the statement and of its proof, for a fixed verifying key with read schedule
`σ` and `k` squeezes:

1. *Bad events on the oracle table*, each of probability `O(Q²/2^256)` for `Q` queries:
   (C) two distinct queries have the same answer; (I) the 32-byte prefix of a query equals the answer
   of a *later* query; (R) some answer equals the fixed 32-byte encoding of `vk.transcriptRepr`.
2. Outside these events every query has at most one *parent* (the earlier query whose answer is its
   prefix), so queries form a forest; a query is a *root* iff its prefix is the encoding of
   `transcriptRepr`; the *round* of a query is its depth, and it is *well-formed* iff its length is
   `32 +` the round's absorb length under `σ`. Because the start of the chain is identified by (R),
   the "which segment" ambiguity of Remark 15.1.2 does not arise and no factor `k` is paid. (If one
   prefers not to rely on (R), the fallback is a factor at most `k + 1` on the per-query terms.)
3. Each well-formed query is one move of the state-restoration game of the interactive protocol
   (go to the partial transcript given by the path from the root; send the message; receive a fresh
   challenge). The answer is uniform on 256 bits and independent of everything before, so the derived
   challenge has the max-probability bounds of Section 6b.
4. The verifier's accepting run on the output proof follows a root-to-leaf path of this forest,
   unless it makes a query the adversary never made, in which case the corresponding challenge is
   fresh and the per-round bound applies directly.
5. Conclusion: `Adv^{NI}(Q) ≤ Adv^{SR}(Q + k) + c·(Q + k)²/2^256`, and the straight-line extractor of the
   state-restoration game is reused unchanged.

Points that need care in this lemma: injectivity of the absorbed encoding given `σ` (needs the
canonical-decoding facts already proved for the port, plus fixed widths); the empty-message rounds
(a query of exactly 32 bytes is always a continuation); that `σ` depends only on the key, so that the
round structure is fixed before the adversary moves; and, if the theorem is to hold for several keys
or for an adversarially chosen key, that `transcriptRepr` is a collision-resistant commitment to the
key (an extra hypothesis, relevant to the recursion theorem).

**Indifferentiability versus bookkeeping.** The route through indifferentiability (prove the chain
indifferentiable from per-round oracles, then apply a generic theorem) is what Chiesa–Orrù do for
sponges, with an "extraction-friendly" variant so that knowledge soundness transfers (book, Chapter 7,
`κ(b_M(t)) + ε_EF`); their slides note that plain indifferentiability would cost a cubic instead of a
quadratic term. For a digest-chain with the hash itself modelled as the random oracle, the direct
bookkeeping above is shorter and gives the quadratic term; I recommend it.

---

## 8. Recommendation: which proof route to mechanise

### 8a. Is the extractor straight-line in the AGM?

**Yes.** In the AGM as defined by FKL and used by PLONK (Section 2.2), Marlin (Appendix A), GT and the
thesis of 1e, the adversary hands over, with each commitment, its coefficients over the SRS. The
witness extractor is: read the coefficient vectors of the advice commitments in the proof, interpret
them as polynomials, evaluate them on the domain. It runs once, after the fact, on the adversary's
output; it never runs the adversary again. Ghoshal–Tessaro's notion (online srs-wee) and the
book's "straightline" notions (Theorems 14.4.1, 16.1.1) are exactly this, and the Fiat–Shamir step
preserves it. **Rewinding, forking lemmas, trees of transcripts and expected-time extractors do not
have to be formalised.**

Two qualifications, to be written into the statement: (1) this is a property of the model; outside
it (oblivious sampling, 5c) extraction from the commitment alone is not justified, and the known
proofs without the AGM (4d) do rewind. (2) Not every published AGM proof is straight-line: GKKNZ (4a)
works in the AGM and still rewinds and interpolates. The AGM permits a straight-line extractor; it
does not force one.

### 8b. The three routes compared

| | (a) SR knowledge soundness in AGM, online extraction, FS by bookkeeping | (b) RBR knowledge soundness of the PIOP + extractable PCS + BCS-style theorem | (c) special soundness, tree extraction, rewinding |
|---|---|---|---|
| Published theorem to follow | GT Theorems 1–3 (3d); book Thm 16.1.1 for the chain (3a) | book Thm 31.3.1 (RBR ⇒ SR, factor `t + k`) + Thm 14.4.1/16.1.1; CGKY 2025/902 for the commitment step (unread) | AFK Thms 2–4 (3c); LPS 2024/994 (unread) |
| PLONK-type instance in the literature | none for PLONK (GT do Bulletproofs and Sonic and name PLONK as future work); interactive AGM bound in 1e | none with a concrete bound | LPS (under ARSDH, SplitRSDH); GKKNZ Lemma 6 (AGM + rewinding) |
| Extractor | straight-line | straight-line | rewinding, expected time `K + Q(K − 1)` |
| FS loss | `Q × (max bad-challenge density)` + `Q²/2^256` | `(Q + k) × Σ` RBR errors + `Q²/2^256` | `(Q + 1) × Er(k; N)`, with `k_i` of the order of the degree |
| Model | AGM + ROM | AGM + ROM (PCS step), PIOP part information-theoretic | ROM; standard-model but new assumptions |
| What must be built in Lean | bad-challenge sets per round; one real-to-ideal lemma; SR game; bookkeeping lemma | the same sets packaged as an RBR state function; an "oracle = committed polynomial" bridge; same bookkeeping lemma | trees, expected-time machines, a forking lemma, per-argument special soundness, new assumptions |
| Fit with ArkLib | SR (knowledge) soundness ⇒ canonical FS is reported merged and sorry-free (3e, from the PR page) | I believe ArkLib also has round-by-round notions; not checked in this research, to be confirmed against the code | I found nothing comparable |
| Main risk | AGM is a strong model; non-standard steps of this verifier (6c) | bridge between oracle-level and commitment-level statements is where composition problems live (GT's warning, 5c) | very large; expected-time reasoning |

Routes (a) and (b) share almost all of the mathematical content. The per-round bad-challenge sets of
(a) *are* the RBR state function of (b): the state is "doomed" as long as the polynomials read off
the commitments so far do not extend to a satisfying witness / make some already-fixed identity
false, and `BadCh` is the set of challenges that make a doomed state not doomed. The difference is
packaging: (b) proves the PIOP part with ideal polynomial oracles, then needs a separate theorem that
replaces oracles by commitments; (a) works with the represented polynomials directly and needs the
real-to-ideal step once, on the final pairing equation.

**Recommended: route (a), organised internally with the round-by-round state function of (b).**
Concretely: define the idealised verifier (the same checks on the represented polynomials, pairing
check replaced by a polynomial identity) and a doomed/not-doomed predicate on partial idealised
transcripts; prove the round-by-round bounds for that information-theoretic object; add one
algebraic lemma; conclude with the bookkeeping lemma. Route (c) is not recommended for a first
mechanisation: it is the right answer to the criticism of the AGM, but it requires rewinding
machinery and the unread, recent LPS/KLPS framework, and its assumptions are newer than q-DLOG.

### 8c. Chain of definitions and lemmas for the recommended route

Definitions.
- D1. `ChalDist`: the distribution of a challenge given a uniform 256-bit digest, with its
  max-probability constants (`3/2^256` on `F`; `≈ 1.36·2^-128` on the truncated set).
- D2. Algebraic prover: returns `(x, π, reps)` where `reps` gives, for each G1 element of `π`, coefficients
  over the G1 powers of the SRS, of length at most `N`.
- D3. Ideal run: the verifier's computation on `(x, π)` with every commitment replaced by its
  represented polynomial; the final pairing check `e(L, [τ]_2) = e(R, [1]_2)` becomes the polynomial
  identity `P_L(X)·X ≡ P_R(X)`.
- D4. Round-by-round state on partial ideal transcripts; `BadCh_i(prefix)`.
- D5. State-restoration game for the interactive protocol with challenge distribution D1; SR
  knowledge soundness with a straight-line extractor that sees the final transcript and its
  representations.
- D6. The non-interactive game: adversary with `Q` oracle queries, outputs D2; wins if
  `Reference.verify` accepts and the extracted witness does not satisfy the relation.
- D7. Assumption `(N, 1)`-DLOG (asymmetric); optionally `N`-SDH.

Lemmas.
- L1 (representation uniqueness). Two representations of one group element that differ give a
  non-zero polynomial of degree `< N` vanishing at `τ`; so with probability `1 − Adv^{DLOG}` the represented
  polynomial is a function of the group element. (Needed so that "the polynomial behind a commitment"
  is fixed at the time the commitment is hashed, even though representations are output at the end.)
- L2 (real-to-ideal). If the real pairing check passes and the ideal identity fails, `τ` is a root of
  an explicit non-zero polynomial of degree `≤ N + 1`; reduction to `(N, 1)`-DLOG by root finding.
  This is PLONK Lemma 2.2 specialised to the one check of this verifier, in the direct form of 1e,
  Section 4.2.2. *Formalisation cost:* the reduction calls a root-finding algorithm over `F`; either
  model it as an oracle/any function (an existence statement is enough for a non-uniform reduction),
  or use the SDH route: by the argument of the thesis of 5c (Theorem 2.9), a wrong accepted opening
  plus the honestly computed one breaks evaluation binding, and KZG Theorem 3.2 turns that into an
  `N`-SDH solution by explicit polynomial division, with no root finding.
- L3 (multi-open, ideal). For represented polynomials, if the ideal identity of the final check
  holds then all individual evaluation claims hold, except on bad challenges: `x1` (per point set and
  point, `δ_TP`), `x2` (`(#sets − 1)` roots), `x3` (degree of the quotient identity over the 128-bit set),
  `x4` (`δ_TP`). This is the halo2/BDFG-style multi-point argument; **BDFG 2020/081 was not accessible
  (NOT VERIFIED)**, and with truncated powers the published analysis does not apply anyway (6c).
- L4 (PIOP rounds, ideal). Round-by-round bounds for: the multi-phase advice/challenge structure;
  `θ` (lookup compression); the LogUp argument with `β`; the permutation argument with `β, γ`
  (chunked grand products); the trash argument; `y` (gate combination); `x` (quotient identity,
  including the linearisation). Each bound is `(degree or count)·3/2^256`. Extractor: the advice
  polynomials' values on the domain. These are the subject of other reports.
- L5 (interactive SR knowledge soundness). From L1–L4 by a union bound over the moves of the SR game:
  `Adv^{SR}(q) ≤ q·ε_max + Adv^{(N,1)-DLOG}`, the shape of Ghoshal–Tessaro Theorem 1/3, where `ε_max` is
  the largest per-round bad-challenge probability (or, slightly better, each move is charged its own
  round's term).
- L6 (bookkeeping, Section 7c). `Adv^{NI}(Q) ≤ Adv^{SR}(Q + k) + c·(Q + k)²/2^256`.
- L7 (decode/encode). Acceptance of `Reference.verify` on bytes equals acceptance of the abstract
  verifier on the decoded proof, and absorbed strings are injective in the decoded proof (already
  largely available in the port).

### 8d. The final bound

For an algebraic adversary making at most `Q` hash queries, a key with `k` squeezes, SRS size `N`:

    Adv^{ks}_{Reference.verify}(A)  ≤  (Q + k) · [ 3·D_piop / 2^256  +  1.36·D_open / 2^128  +  M·δ_TP ]
                                       +  c·(Q + k)² / 2^256
                                       +  Adv^{(N,1)-DLOG}(B)            (B runs A once, plus root finding)

with `D_piop` the largest PIOP-round degree/count (quotient degree × domain size for `x`; number of
gates for `y`; and so on), `D_open` the degree bound relevant at `x3`, `M` the number of
(point set, point) pairs plus one, and `δ_TP` the truncated-power constant of 6c (conjecturally about
`2^-128`). With the truncation feature off, the bracket is `3·max(D_piop, D_open')/2^256`. A sharper form
sums, over rounds, (queries of that round) × (that round's term). For comparison, the interactive
PLONK bound of 1e is `(11n + 27)/p + ε_{(n+2)-DLOG}`, and GT's Sonic bound is
`18nq/(p − 1) + Adv^{4n-dl} + 2·Adv^{dl}`: same shape, `q ×` (degree/field) `+` one algebraic term.

### 8e. Where the published proofs are informal or delicate (to budget for)

1. **No published FS knowledge-soundness bound for PLONK in AGM + ROM with a straight-line extractor.**
   GT cover Bulletproofs and Sonic; PLONK/Marlin treat FS implicitly; GKKNZ rewinds; 1e is interactive.
   The theorem above is an assembly of known pieces, not a restatement.
2. **GT Theorem 3** (fully adaptive FS) has its proof omitted in the proceedings version; the full
   version was not accessible. Our L6 replaces it and must be proved from scratch.
3. **PLONK Lemma 2.2** is stated for "any real pairing check" with adaptively chosen coefficients and
   an asymptotic conclusion; use the direct reduction of 1e instead.
4. **Representation timing** (L1): published proofs speak of "the polynomial committed in round i"
   although the algebraic adversary outputs representations at the end (or per query, in GT).
5. **Hash chain with a single oracle**: only the book analyses the chain variant, with per-round
   oracles and no SRS; AFK mention chained variants without a bound; the IETF draft does not cover
   digest chains.
6. **Truncated powers** (6c): no analysis found; must be a named hypothesis.
7. **Challenge bias** (6b item 1): harmless for soundness, but every lemma must be stated with
   max-probability, not uniformity.
8. **Linearisation**: unproved in PLONK; sound in the plain AGM by linearity; conditional in AGMOS (4c).
9. **Key binding**: the key enters the transcript as one imported scalar; for a single fixed key
   nothing is needed, for several keys (recursion) collision resistance of that digest is an extra
   hypothesis.
10. **Symmetric vs asymmetric q-DLOG**: PLONK's assumption gives G2 powers the SRS does not contain.
11. **Composition in the AGM** (GT): do not factor the proof as "PCS extractability" then "PIOP"; do the
    real-to-ideal step on the whole verifier equation. The accumulator / deferred pairing check makes
    this more important: the accepted pairing equation is a random combination of several, and L2
    must be stated for that combination.

---

## 9. What could not be verified

No accessible copy (ePrint refuses automated fetches; no alternative host found): FKL 2017/620;
BDFG 2020/081; DARK 2019/1229; BCS 2016/116; Canetti et al. 2018/1004; Holmgren 2019/1261;
Chiesa–Orrù 2025/536; CGKY 2025/902; LPS 2023/1504, 2024/173, 2024/994; Lipmaa 2025/1759; KLPS
2026/326; Fuchsbauer–Sefranek 2026/200; Zhandry 2022/226; Katz–Zhang–Zhou 2022/210; the full version
of Ghoshal–Tessaro 2020/1351 (proofs, Sonic description); the full version of FFKR 2023/067; any
PLONK revision after December 2019. For BCS16, CCHLRR18 and Holmgren19 the report relies on the
Chiesa–Yogev book's own statements and bibliographic attributions; for the LPS line on the authors'
slides; for Chiesa–Orrù on slides, the IETF draft and an ArkLib pull-request description; for CGKY on
its abstract. The statements about ArkLib come from a pull-request page read through a summarising
tool and were not checked against the code. Items marked "from memory" (Bellare–Garay–Rabin; the
content of Zhandry and Katz–Zhang–Zhou) are not sourced. Sections 6b, 6c, 7b and 7c are my own reading
of the repository and my own analysis, not results from the literature.
