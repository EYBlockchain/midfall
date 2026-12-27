# 14 — The research reports and the specification, checked against the five primary papers

Status: complete. Written section by section while reading. §8 ("Changes to make") and §9
("Affects a Lean statement") are what the main session needs. No other file was edited.

## 0. What was read, and how

The five PDFs under `security/research/papers/` were read with the Read tool and searched as text
(`pdftotext -layout`, scratch copies only). The versions are the ones on disk, which are **not**
the versions the earlier reports had in mind:

| File | Paper | Version on disk | Pages |
|---|---|---|---|
| `2019-953.pdf` | Gabizon, Williamson, Ciobotaru, *PlonK* (GWC19) | dated **17 July 2025** (Ciobotaru's affiliation Pi Squared) | 34 |
| `2022-1530.pdf` | Haböck, *Multivariate lookups based on logarithmic derivatives* | dated **31 March 2023** | 22 |
| `2020-081.pdf` | Boneh, Drake, Fisch, Gabizon, *Efficient polynomial commitment schemes for multiple points and polynomials* (BDFG) | dated **27 May 2021** | 12 |
| `2017-620.pdf` | Fuchsbauer, Kiltz, Loss, *The Algebraic Group Model and its Applications* (FKL) | dated **15 April 2019** | 37 |
| `2020-1351.pdf` | Ghoshal, Tessaro, *Tight State-Restoration Soundness in the Algebraic Group Model* (GT20), full version | dated **25 June 2021** | 67 |

Page numbers below are the PDF page numbers (the Read tool's), which in these files coincide
with the printed page numbers unless said otherwise.

Verdicts: **CONFIRMED** (the paper says it, with that number), **CORRECTED** (the paper says
something different: correct number, wording in my own words, constant), **NOT IN THIS PAPER**.

## 1. GWC19 (PLONK, ePrint 2019/953, version of 17 July 2025)

Numbering in this version agrees with the numbers the reports use (Lemma 2.2, Def 3.1, Def 4.1,
Def 4.3, Lemma 4.5, Claim 4.6, Lemma 4.7, Claim A.1), with two exceptions noted below
("Definition 4.2" and "Lemma 3.2" do not exist as such).

### 1.1 Definitions 4.1 / "4.2" (report 10 §1.1)

- **Report 10 says** [M]: a `(d, D, t, ℓ)`-polynomial protocol has identities
  `F_i(X) = G_i(X, h_1(v_1(X)), …)` with "`G_i` of total degree at most `D`"; an `S`-ranged
  protocol is the same with "holds on `S`"; knowledge soundness asks for an extractor that
  outputs a witness "whenever the verifier accepts with non-negligible probability".
- **Paper.** Definition 4.1, p. 14. Preprocessed `g_1..g_ℓ` and prover messages `f_i` all of
  degree `< d`; the ideal party **aborts** on a message of degree `≥ d`. `D` bounds the degree of
  the identity polynomial `F` itself: `F ∈ F_{<D}[X]` for every honest choice of the `f_i` (not
  the total degree of `G`). `G ∈ F[X, X_1..X_M]` is otherwise unrestricted. (The proof of
  Lemma 4.5, p. 16, loosely says "total degree at most `D`" of the `F_i`; the definition is the
  authority.) There is **no Definition 4.2**: 4.2 is a Remark (p. 14) explaining why the prover
  is not allowed to choose a smaller degree bound per message. The `S`-ranged protocol is
  defined in the prose of §4.1, p. 15, unnumbered, exactly as the report says. Knowledge
  soundness is Definition 4.3, item 3, p. 15: an efficient `E` reading the prover's messages to
  the ideal party such that, for every prover strategy, the probability that the verifier
  accepts **and** `E`'s output is not a witness is negligible.
- **Verdict.** CORRECTED (three points: `D` bounds `deg F`, not `deg G`; "Definition 4.2" is
  Remark 4.2 / the unnumbered §4.1 prose; the knowledge-soundness wording is "Pr[accept ∧ bad
  witness] negligible", not "witness whenever acceptance probability is non-negligible").
- **Change.** Report 10 §1.1 first paragraph and §9 table. One consequence worth stating: in
  the polynomial-protocol model the degree bound `< d` is **enforced by the ideal party**, which
  is precisely what a KZG compilation does not do (report 10 §6.6, S2). So the spec's choice to
  state every count with the setup length `N` rather than `n` departs from GWC's idealised
  model on purpose and is the right one.

### 1.2 Claim 4.6 and Lemma 4.5 (report 10 §1.2; report 11 §1d)

- **Report 10 says** [M caveat]: Claim 4.6 is stated with independent coefficients and error
  `1/|F|`; the powers form with `(k−1)/|F|` is "the one used by the final protocol".
  **Report 11 says**: Lemma 4.5 / Claim 4.6 cost `1/|F|` (independent `a_i`) or `k/|F|` (powers).
- **Paper.** Claim 4.6, p. 15, has **two items**. Item 1: independent uniform `a_1..a_k`, the
  combination is divisible by `Z` with probability at most `1/|F|`. Item 2: powers of one
  uniform `a`, probability at most `k/|F|`, **under the extra hypothesis that `Z` splits into
  distinct linear factors over `F`**. The proof (p. 16) evaluates at a root `x` of `Z` where the
  remainder of the offending `F_i` is non-zero and gets a non-zero polynomial in `a` of degree
  at most `k − 1`; the stated `k` is a rounding up, so `k − 1` is what the proof gives. The
  hypotheses also say `F_i, Z ∈ F_{<n}[X]` (an artefact; the proof does not use it). Lemma 4.5,
  p. 15: an `S`-ranged `(d, D, t, ℓ)` protocol becomes a `(max{d, |S|, D − |S|}, D, t + 1,
  ℓ + 1)` polynomial protocol; its proof (p. 16) uses **item 1** (independent coefficients,
  `1/|F|`).
- **Verdict.** Report 11: CONFIRMED. Report 10's caveat: CORRECTED (both forms are in the
  claim; the powers form is item 2 with constant `k`, provably `k − 1`, and needs `Z` to split
  into distinct linear factors).
- **Spec.** §6.3 row `y` uses `m − 1`: consistent with the proof of item 2 (not with the stated
  `k`). The spec's `y` bad set is row-wise ("a root of the fold at a violated row"), which is
  the evaluation step of GWC's proof applied at a row of `H`; there the "distinct linear
  factors" hypothesis is automatic because the evaluation is at a single point of the domain.
  No change to the count; cite "GWC19 Claim 4.6(2), proof" if a citation is wanted.

### 1.3 Lemma 4.7 (report 10 §1.5; report 11 §1d)

- **Report 10 says** [M]: a `(d, D, t, ℓ)`-polynomial protocol for `R` compiles with the
  batched KZG of §3 to an argument knowledge sound in the AGM under `2d`-DLOG; the prover sends
  `t` commitments, one opening proof per distinct point, the evaluations.
- **Paper.** Lemma 4.7, p. 17. Hypotheses: the polynomial protocol is **public coin** and
  **checks a single identity**. Conclusion: an argument with knowledge soundness in the AGM
  under `2d`-DLOG; prover communication `t + t*` `G_1` elements and `M` field elements, `t*`
  the number of distinct evaluation points; verifier: two pairings, one evaluation of `G`. Proof
  (pp. 17-18): the extractor passes the commitments to the PCS extractor, gets polynomials, and
  feeds them to the polynomial-protocol extractor (straight-line). Failure splits into: the
  identity holds but the witness is bad (negligible by Def 4.3), an opening is wrong but
  accepted (negligible by Def 3.1), or `F ≢ 0` with `F(x) = 0` (stated "negl", no constant).
- **Verdict.** CONFIRMED, with two hypotheses the report omits: public coin, one identity.
  No concrete constant is given anywhere in the lemma or its proof.
- **Change.** Report 10 §1.5: add "public coin, single identity; asymptotic only".

### 1.4 Lemma 2.2 and Definition 2.1 (report 10 §1.5; report 11 §1d and §5a)

- **Report 10 says** [M]: for an algebraic adversary and a degree-`Q` SRS, a passing real
  pairing check implies the ideal polynomial identity, except with the `Q`-DLOG advantage.
  **Report 11 says**: Def 2.1 gives `Q` powers in **both** groups; Lemma 2.2's proof builds a
  non-zero `R ∈ F_{<2Q}[X]` vanishing at `x` and factors it; tight.
- **Paper.** §2.2, pp. 9-10. Algebraic adversary: each `G_1` or `G_2` output comes with a vector
  over that group's SRS elements (basis = SRS only). Def 2.1, p. 9: `Q`-DLOG gives
  `[1], [x], …, [x^Q]` in both `G_1` and `G_2`. Lemma 2.2, p. 10: the probability that a real
  pairing check passes exceeds the probability that the ideal check holds by at most a
  negligible additive term. Proof: the reduction rebuilds the protocol's SRS from the challenge,
  runs the adversary, and when real passes and ideal fails factors the non-zero
  `R = (R_1 T_1)(T_2 R_2)` of degree `< 2Q`.
- **Verdict.** CONFIRMED (both reports). The reduction needs the protocol's SRS to be
  computable from the `Q`-DLOG instance; with the protocol's SRS (`G_2` part only `[1], [x]`)
  this holds.
- **Spec §4.1 "Hardness".** The spec's root game (output a non-zero polynomial of degree `≤ N`
  vanishing at `τ`, given `[τ^i]_1, i < N`, `[1]_2`, `[τ]_2`) is the event inside GWC's proof
  of Lemma 2.2, specialised to a check whose `G_2` side is fixed (`[1]_2`, `[τ]_2`), so `R` has
  degree `≤ N` rather than `< 2Q`. This is a faithful specialisation, and asymmetric (matching
  the setup) where GWC's `Q`-DLOG is symmetric. Naming nit: with powers `i < N` the
  discrete-log problem is `(N − 1, 1)`-DLOG in the usual "highest power" convention; the spec
  writes `(N, 1)`. Either fix the name or say "`N` powers in `G_1`".

### 1.5 Definition 3.1, batched KZG (report 10 §1.5; report 11 §1d)

- **Report 11 says**: "Section 3: batched KZG (Definition 3.1, Lemma 3.2)", extraction from the
  commitment alone, single point error `t/|F|`, two-point batching described as generic.
- **Paper.** Def 3.1, p. 11: knowledge soundness game in which the extractor outputs the
  polynomials right after the commitments, before any opening. **Remark 3.2** (not a lemma),
  p. 11, says this notion is really a binding-plus-knowledge notion and that it is the AGM that
  allows extraction at commitment time. Lemma **3.3**, p. 13, is an efficiency statement.
  Single-point soundness in prose, p. 12: the combined claim is false except with probability
  `t/|F|` (`t` polynomials; again the proof gives `t − 1`); then Lemma 2.2. Two points, p. 13:
  "a generic method for batch randomized evaluation of pairing equations", not analysed.
- **Verdict.** CONFIRMED except the label: "Lemma 3.2" is Remark 3.2 in this version.
- **Change.** Report 11 §1d heading: "Definition 3.1, Remark 3.2, Lemma 3.3 (efficiency)".

### 1.6 Claim A.1 and the permutation protocol (report 10 §1.4)

- **Report 10 says** [S via thesis]: for distinct labels `s_i`, a permutation `σ`, vectors
  `a, b`: if the two products agree with probability `> n/|F|` over `(β, γ)`, then
  `a_{σ(i)} = b_i`; the latest version uses Kohrita's proof; GWC19 (like the thesis) "cancel the
  telescoping product without discussing" zero factors.
- **Paper.** Claim A.1, p. 34: same statement with **labels `i ∈ [n]`** (the integers as field
  elements, so implicitly `n < char F`), threshold **`n/|F|`**, conclusion `b_i = a_{σ(i)}`.
  The proof given is Kohrita's (UFD argument, unit 1 forced by the `Y`-coefficient), credited
  in the acknowledgements (p. 32). Lemma 5.2, p. 20, and its proof, p. 21: the bad event is
  "the products differ **or some denominator `g'(g^i)` is zero**", explicitly assumed away
  ("assume … such that `g'(g^i) ≠ 0` for all `i`") with no constant; the wrap-around
  `g^{n+1} = g` then gives `1 = a/b`. Footnote 9, p. 20: the prover aborts on a zero
  denominator, which breaks perfect completeness; alternatively the prover can prove the zero
  and the verifier accept, costing a negligible soundness term. Lemma 5.3, p. 22: the
  multi-polynomial ("extended") version on `[kn]` with labels `(j − 1)n + i`, error negligible.
- **Verdict.** Statement and threshold CONFIRMED (labels: integers `i`, a special case of
  distinct `s_i`). The "gap" remark CORRECTED: GWC does put the zero-denominator case into its
  bad event (unquantified), and footnote 9 is the paper's own version of halo2's "0 or 1"
  relaxation.
- **Change.** Report 10 §1.4 "Gap to flag": replace "(and GWC19)" by "the thesis; GWC19's
  Lemma 5.2 excludes zero denominators as part of the bad event without a count, and its
  footnote 9 already describes the relaxation halo2 uses". The spec's permutation count
  (`2·M·u − 1`, chapter C) is an original count; GWC gives nothing to compare it with beyond
  `n/|F|` per product identity.

### 1.7 Linearisation (report 10 §1.6; report 11 §1d)

- **Report 10 says** [M]: GWC proves nothing separate; the optimisation is described in
  §4.2 and used in §8. **Report 11 says**: described after Lemma 4.7, "We claim that …", no
  proof.
- **Paper.** §4.2, pp. 18-19, paragraph "Reducing the number of field elements" (credited to
  Mary Maller). Admissibility: a set `S` of evaluated slots such that (i) all unevaluated
  slots `[M] \ S` belong to **one class of the evaluation-point partition**, and (ii) `G` has
  **degree 0 or 1 jointly in the unevaluated variables**. Then the authors "claim" the
  reduction of Lemma 4.7 can be adapted; the prover opens the evaluated slots and the
  linearised commitment `F_L` at `x`. No proof.
- **Verdict.** CONFIRMED (both reports). The thesis's conditions (common input polynomial; at
  most one unevaluated slot per monomial) are the same two conditions.
- **Spec.** §3.4 / S14 ("fixed columns kept as commitments occur affinely") is condition (ii);
  condition (i) holds because every unevaluated commitment of `Lin` (quotient pieces, simple
  selectors) is opened at the single point `x`. Nothing to change; a citation "GWC19 §4.2, end"
  may be added to chapter B.

### 1.8 Version history (report 10 §1.7)

- **Report 10 says**: zero-knowledge fix of the quotient blinding [V via thesis]; Kohrita proof
  [V]; Fiat-Shamir input list — "[M] that earlier paper versions were less explicit"; "None of
  these is a soundness fix to the protocol itself".
- **Paper (acknowledgements, p. 32, version of 17 July 2025).** The authors thank: Kopparty for
  an **error in the permutation argument in a previous version** (its correction also improved
  performance); Drake and Panarin for corrections to the permutation argument; **Bowe for
  noticing that the original Fiat-Shamir description did not hash the public inputs**, which
  "can lead to attacks"; Sefranek for a correction in §8 on zero knowledge for the quotient in
  round 3; Kohrita for the simplified proof of Claim A.1. §8.3, pp. 27-28: the
  transcript is the preprocessed input, the public input and all proof elements so far; `β`
  and `γ` are `H(transcript, 0)` and `H(transcript, 1)` (index-separated, not chained).
- **Verdict.** CORRECTED. The public-input omission in the original Fiat-Shamir description is
  confirmed by the paper itself (no longer [M]); and an error in an earlier permutation argument
  is acknowledged, so "none of these is a soundness fix" is too strong: say "two corrections in
  the acknowledgements are soundness-relevant (the permutation argument of an early version, the
  Fiat-Shamir input list); the current protocol's soundness argument is unchanged".
- **Change.** Report 10 §1.7 table (rows 3-5) and its closing sentence; the "revisions up to
  2024-02-23" row is superseded: the copy on disk is dated 17 July 2025.

## 2. Haböck, LogUp (ePrint 2022/1530, version of 31 March 2023)

The paper is about the **multivariate** (boolean hypercube, sumcheck) setting throughout;
there is no univariate running-sum variant and no selector anywhere in it.

### 2.1 Lemma 4 (report 10 §3.1)

- **Report 10 says** [S]: Lemma 4 is uniqueness of fractional decompositions (numbering via the
  ArkLib PR).
- **Paper.** Lemma 4, p. 6: over an **arbitrary** field, two families of coefficients
  `m_1, m_2 : F → F` give the same sum of `m(z)/(X − z)` in `F(X)` iff they are equal
  pointwise. No characteristic hypothesis. The proof clears denominators by the product over
  all of `F` (so it tacitly takes `F` finite, or the families finitely supported).
- **Verdict.** CONFIRMED (number and content). Note for the Lean shape: the paper's proof is
  already "at ring level" (multiply through by the product of linear factors), which is what
  report 10 recommends.

### 2.2 Lemma 5, set inclusion, and the characteristic condition (report 10 §3.1, §3.3 L1)

- **Report 10 says** [S/M]: for `char F = p > N` and sequences `(a_i), (b_i)` of length `N`,
  `{a_i} ⊆ {b_i}` iff there are field elements `m_i` with `Σ 1/(X − a_i) = Σ m_i/(X − b_i)`;
  L1 is "Lemma 5 in the only direction soundness uses, with `m_j` arbitrary field elements, and
  without requiring `|I| = |J|`".
- **Paper.** Lemma 5 ("Set inclusion"), p. 6. Hypotheses: characteristic `p > N`; two
  sequences **of the same length `N`**. Statement: inclusion of the value sets iff some
  coefficients `m_i` (the statement says from a subfield written `F_q ⊆ F`; the proof uses
  normalised multiplicities, which lie in the prime field) satisfy
  `Σ 1/(X + a_i) = Σ m_i/(X + b_i)` in `F(X)`. Note the sign: **`X + a_i`**, as in the
  verifier's `f + β`, not `X − a_i`. A second sentence adds: equality of the sets iff every
  `m_i ≠ 0`. Proof of the soundness direction: since `N < p`, each value's multiplicity on
  the left is a non-zero field element; uniqueness (Lemma 4) forces the same pole on the right.
  Lemma 3, p. 5 (also `p > n`): equal products of `(X + a_i)` iff equal logarithmic
  derivatives. Section 3, p. 9, and Protocol 2, p. 10: the condition used by the protocol is
  **characteristic larger than `M · 2^n`** (number of looked-up columns times the hypercube
  size, i.e. the total number of looked-up values). Multiplicities are normalised when the
  table has repeated values (eq. 14, p. 9): occurrences divided by the table multiplicity, so
  they are field elements, not counts.
- **Verdict.** CONFIRMED in substance, CORRECTED in wording: sign convention `X + a_i`; equal
  lengths `N` in the paper; the extra "equality iff all `m_i ≠ 0`" clause. Report 10's L1 is a
  correct generalisation (only the number of looked-up values must be below `p`; the table
  length is free; `m_j` arbitrary), and its proof is the paper's proof. The characteristic
  condition "total number of looked-up values `< p`" (S1: `K·u < p`) is exactly Protocol 2's
  hypothesis transposed to rows and inputs per row.
- **Change.** Report 10 §3.1: replace the quoted [M] statement by the paper's (with `X + a_i`,
  equal lengths, the "moreover" clause), drop "[M]", and keep the remark that L1 relaxes the
  equal-length hypothesis. Spec: none (S1 / `K·u < p` is confirmed as the right hypothesis).

### 2.3 The protocol's soundness error (report 10 §3.1, §3.3 L3; spec §6.3 row `β`)

- **Report 10 says** [M]: a polynomial-identity term "of the order of
  `(number of columns + 1)·2^n/|F|`" plus the sumcheck error; constant not confirmed.
- **Paper.** §3.2, pp. 11-12 ("We merely sketch it") and **Theorem 4**, p. 12: the error of
  Protocol 2 is below `((M + 1)·|H| − 1)/(|F| − |H|) + (K + 1)/|F| + ε_sumcheck`, with `|H| = 2^n`,
  `M` looked-up columns, `K` helper columns, and `ε_sumcheck` the error of a sumcheck for a
  polynomial in `M + 4` variables of individual degree `M + 3` (Theorem 2, p. 8, gives
  `ε_sumcheck ≤ (1/|F|)·Σ deg_{X_i}`). The first term comes from clearing the rational identity by
  the common denominator, a polynomial of degree at most `(M + 1)|H| − 1`, and sampling `x`
  outside the `|H|` table poles (Protocol 2 step 1 samples `x` from `F \ {−t(x⃗)}`, hence the
  denominator `|F| − |H|`). Remark 3, p. 11: dropping that restriction costs a completeness error
  `|H|/|F|`, or one multiplies the first helper's identity by `x + t` (eq. 20).
- **Verdict.** CORRECTED (now exact): Theorem 4, constant as above.
- **Spec §6.3 row `β` (LogUp `2·u·(K + 1) − 1`).** The roots part `(K + 1)·u − 1` is Haböck's
  `(M + 1)|H| − 1` with `M → K` inputs per row and `|H| → u` rows. The extra `(K + 1)·u` is the
  pole count, which Haböck avoids by sampling `x` outside the table poles and by the cleared
  helper identity. The spec's count is therefore a valid upper bound and the paper's shape;
  CONFIRMED. (Optional tightening, not a correction: an input pole of a single input makes the
  helper identity fail on that row, so only table poles and colliding input poles need to be
  bad; the Lean bound does not need this.)

### 2.4 Vector-valued lookups (bears on the `θ` row)

- **Paper.** §3.4, p. 14: tuples are encoded with **`k` independent challenges `y_1..y_k`** on
  multilinear monomials, and the paper asserts, without proof, that the bound of Theorem 4 does
  not change.
- **Bearing.** The verifier at hand compresses with **powers of one `θ`** in a separate earlier
  round. So the spec's `θ` row `(w − 1)·u` (report 10 L4) is an original count with no citation
  in this paper; the spec already treats it as derived. Nothing to change, but do not cite
  Haböck §3.4 for it.

## 3. BDFG (ePrint 2020/081, version of 27 May 2021)

### 3.1 What the paper proves

- §2.2, p. 5: the same AGM conventions, symmetric `Q`-DLOG (Def 2.1) and real-vs-ideal Lemma 2.2
  as GWC19 (stated, "proved in [GWC19]").
- Definition 2.3, pp. 6-7: a polynomial commitment scheme whose `open` takes a set of points
  `T`, one subset `S_i ⊆ T` per polynomial, and the claimed evaluations **as a polynomial**
  `r_i` of degree `< |S_i|`. Knowledge soundness in the AGM: the extractor outputs the
  polynomials **right after the commitments**, before the adversary picks `T`, the `S_i` and the
  `r_i`; the adversary wins if the verifier accepts and some `Z_{S_i}` does not divide
  `f_i − r_i`.
- Claim 3.1, p. 7: for `S ⊆ T`, `Z_S | g` iff `Z_T | Z_{T∖S}·g` (the "uniformising" trick).
  Claim 3.2, p. 7: GWC19 Claim 4.6 item 2 restated (powers of one `γ`, `Z` with distinct linear
  factors, error `k/|F|`).
- §3, pp. 7-8: first scheme, one `G_1` element of proof, `t + 1` elements of `G_2` in the SRS.
  Soundness in prose: `k/|F|` over `γ`, then Lemma 2.2. Lemma 3.3, p. 8: efficiency only.
- §4, pp. 9-10: second scheme, SRS `[1]_2, [x]_2` only. One combination `γ` over **all**
  polynomials, weighted by `Z_{T∖S_i}`; the prover sends `W = [f/Z_T]`; the verifier sends a
  random point `z`; the prover sends `W' = [L/(X − z)]` for the linearised `L`; one pairing
  equation. Soundness in prose: `k/|F|` over `γ` (Claim 3.2); then "at most `2d` values `z`"
  make `f(z) = H(z)·Z_T(z)` when `Z_T ∤ f`; then Lemma 2.2. Lemma 4.1, p. 11: efficiency only
  (2 `G_1` elements, `k + 3` exponentiations, 2 pairings). Every soundness statement is
  asymptotic ("negl"); there is no numbered soundness theorem.

### 3.2 Report 11 §8c L3 ("halo2/BDFG-style multi-point argument", NOT VERIFIED)

- **Report 11 says**: L3, with bad sets for `x1` (per point set and point), `x2` (`#sets − 1`),
  `x3` (degree of the quotient identity), `x4` (`δ_TP`), is "the halo2/BDFG-style multi-point
  argument"; BDFG was not accessible.
- **Paper.** BDFG's §4 has **two** challenges (`γ`, `z`), not four. The halo2 book's argument
  (report 10 §2.4: `x1` inside a point set, `x2` across sets, `x3` the point, `x4` the final
  combination of `f` and the `q_i`) is a **different construction in the same family**: it
  groups polynomials by point set first and replaces BDFG's linearised `L` by a final random
  combination opened at `x3`. BDFG's two counts correspond to: `γ` ↔ `x2` (powers of one
  challenge, `k − 1` roots after the "`k`" rounding, here `#sets − 1`), and `z` ↔ `x3`
  (BDFG bounds the bad points by `2d`; the exact degree is the degree of
  `f − H·Z_T`, at most `d − 1 + |T|`). BDFG has no analogue of `x1` or `x4`, and nothing on
  non-uniform, truncated or truncated-power coefficients.
- **Verdict.** CORRECTED: cite BDFG §4 (pp. 9-10) for the **pattern** (one combination
  weighted by vanishing polynomials of the complements, a random evaluation point, extraction
  at commitment time, Lemma 2.2), and the halo2 book for the four-challenge argument the
  verifier implements. The `x1`/`x4` counts and the whole truncated case are NOT IN THIS PAPER.
- **Spec §6.3 rows `x1`–`x4`.** `x2 : sets − 1` agrees with Claim 3.2's proof (degree
  `#sets − 1` in the challenge). `x3 : N + t` (setup length plus number of points; times
  `⌈p/2^128⌉` when cut) has BDFG's shape and is tighter than BDFG's `2d` (which silently assumes
  `t ≤ d`). `x1`, `x4` (`batchErr`) are original. CONFIRMED as consistent; no number to change.
  The spec's column "fixed before" for `x1` ("all evaluations") matches Def 2.3, where the
  claimed values are chosen after extraction and before the challenge.

### 3.3 Bearing on the architecture

- BDFG's knowledge-soundness game extracts **from the commitment's representation alone**,
  before any challenge, and its proof is a straight-line case split (bad `γ`, bad `z`, else
  Lemma 2.2). This is exactly the spec's T3 shape (Rep data in, a disjunction of "bad
  challenge" and "root of an explicit polynomial" out). No rewinding, no extra oracle.
- Note BDFG (like GWC19) composes the PCS extractor with the polynomial-protocol extractor.
  GT20 warns against this pattern in general (§5.4 below); it is harmless here because the
  basis is the SRS throughout. The spec avoids the issue anyway by doing the real-to-ideal step
  once, on the single final pairing equation (§6.1 "pairing step").

## 4. FKL (ePrint 2017/620, version of 15 April 2019)

### 4.1 The definition of an algebraic algorithm (report 11 §5a, NOT VERIFIED)

- **Report 11 says**: as restated by three papers, an algorithm is algebraic if every group
  element it outputs comes with a representation over the group elements it has received so far.
- **Paper.** Definition 2.1, pp. 6-7: in an algebraic game, for every group element it outputs
  the algorithm also outputs a vector expressing it as a product of powers of **all group
  elements received so far** (the list `L`, w.l.o.g. starting with the generator). p. 7:
  non-group inputs are required **not to depend on group elements** (to rule out "disguised"
  group elements whose representation the algorithm could not know); the algorithm may also
  express outputs over its own earlier outputs (harmless). pp. 7-8: with a random oracle, group
  elements the oracle outputs are added to `L` by definition. p. 5: obliviously sampling a group
  element with unknown representation is **forbidden**; it can be allowed through an extra oracle
  whose outputs join `L`.
- **Verdict.** CONFIRMED (now from the primary source).
- **Bearing on the spec (§4.1 "Algebraic adversary").** Three points the spec should say, none
  changes a statement:
  1. FKL's basis is "everything received", which here includes the key's `G₁` elements
     (`vkOf τ`). Representing over the `N` setup elements only is without loss of generality
     **because the key's commitments are commitments to public polynomials** (`KeyOf`), so a
     representation over setup ∪ key rewrites to one over the setup. GT20 makes the same remark
     (PDF p. 13: representations can be taken w.l.o.g. over the elements of `pp`).
  2. The hash returns bit strings, not group elements, so the oracle adds nothing to the basis
     (FKL pp. 7-8 concern only an oracle that returns group elements).
  3. FKL's own results are stated for a single prime-order group, and its only pairing
     application (§7, Groth16) uses a **symmetric** bilinear group; p. 6 says the results "do not
     yet extend to the setting of pairing groups". The convention the spec uses (each output in
     `G₁` represented over the `G₁` part of the setup only) is GWC19's two-group convention (§2.2,
     p. 9), which presupposes a type-3 pairing with no efficient map between the groups. This is
     part of the trusted model and should be named in spec §4.2 (see GT20 footnote 6, §5.6
     below, for why it matters).

### 4.2 The q-DLOG assumption and its reduction (report 11 §5a; spec §4.1 "Hardness")

- **Report 11 says**: PLONK's Q-DLOG is symmetric (powers in both groups); a formal statement
  should use an asymmetric form; FKL's q-DLOG reduction NOT VERIFIED.
- **Paper.** Figure 15, p. 16: the `q`-dlog game samples `x` in `Z_p^*` (non-zero) and gives
  `g^x, g^{x²}, …, g^{x^q}` in one group; win by outputting `x`. §7, Theorem 7.2, p. 19: for
  Groth's SNARK over a symmetric bilinear group of order `p` with `n² ≤ (p − 1)/8`, `q`-dlog
  reduces to knowledge soundness with `q = 2n − 1` and loss `(3, 1)`. The extractor (Figure 19,
  p. 20) runs the algebraic adversary **once**, reads its representation matrix and applies the
  information-theoretic extractor of the linear proof: straight-line. The reduction (pp. 21-23)
  embeds the challenge `z` as random affine functions `r_i z + s_i` in all five trapdoors, builds
  the univariate polynomial `Q'_P(Z)`, shows it is non-zero with probability at least
  `1 − (2n − 1)²/(p − 1)` (Schwartz-Zippel over the `r_i`), and **factors it to find `z`**. The
  final bound (p. 23) is `Adv ≤ q²/(p − 1) + 2·Adv^{q-dlog}`, simplified to `3·Adv^{q-dlog}`.
  The acknowledgements (p. 23) record a flaw found in an earlier proof of Theorem 7.2.
- **Verdict.** CONFIRMED (definition and the root-finding pattern); the precise numbers above
  are new.
- **Bearing on the spec.** The spec's root game ("output a non-zero polynomial of degree at most
  `N` vanishing at the secret") is the event that FKL's and GWC's reductions turn into a
  discrete log **by factoring**; stating hardness as the root game keeps root finding out of the
  formal development, which is what spec §4.1 says ("cited, not formalised"). The citation for
  "root game ⇒ DLOG by root finding" can be GWC19 Lemma 2.2's proof (p. 10) and FKL's proof of
  Theorem 7.2 (p. 22). Two details for the text: (a) root finding over `F_p` is a randomised
  algorithm, so the reduction from the root game to `(N, 1)`-DLOG is randomised; (b) FKL and
  GWC sample the secret in `F_p^*` resp. `F_p`; the spec samples `τ` uniformly in `F`, which
  includes `τ = 0` (a degenerate setup, probability `1/p`, at which the root game is trivial
  since `X` vanishes at `0`); FKL exclude it by sampling in `F_p^*`. Nothing breaks: a win at
  `τ = 0` is charged to the same three terms as any other. The documentation of T4 could say it.

## 5. GT20 (ePrint 2020/1351, full version of 25 June 2021)

Page numbers here are PDF pages; the printed number is one less (PDF p. 15 = printed 14).
Report 11 read the CRYPTO proceedings version; the numbering of Definitions, Figures,
Theorems 1-3 and 7 is the same in the full version.

### 5.1 The state-restoration and srs-wee games (report 11 §3d "Definitions")

- **Report 11 says**: SRS game of Figure 2, algebraic algorithm of §4, online srs-wee (Figure 3,
  eq. (3)), path extractor, `BadCh`, `p_fail` of §4.1.
- **Paper.** Figure 2, PDF p. 11: the oracle samples `c_i` **uniformly from `Ch_i`** for a
  logged partial transcript; the last query runs the verifier. §4, PDF p. 12: algebraic
  algorithm with inputs and outputs made of distinct group elements and strings, each output
  group element represented over all group elements previously input and output. Figure 3 and
  eq. (3), PDF p. 13: `WEE-1` versus `WEE-0`, in which a stateful extractor answers the queries
  and receives each query **with the representations of its group elements**; remark that the
  representation may w.l.o.g. be taken over the elements of `pp`. Lemma 4, PDF p. 14: srs-wee
  bounds state-restoration soundness. §4.1, PDF pp. 14-15: transcripts, extended transcripts,
  the function `e`, `BadCh(τ') ⊆ Ch_i` depending **only on the extended transcript so far**,
  `T_fail = T_Acc ∖ (T_correct ∪ T_BadCh)`, `p_fail` the probability that the execution tree has a
  path in `T_fail`.
- **Verdict.** CONFIRMED (every item).

### 5.2 Theorem 1, the Master Theorem, and its hypotheses (report 10 §2.5, §6.3; report 11 §3d)

- **Report 10 says** [S]: through the halo2 book, `Adv^{sr-wee} ≤ q·ε + p_fail` given bad sets of
  density at most `ε` and an extraction function; "GT20's exact statement and its hypotheses were
  not checked". **Report 11 says**: the same, with `E` in time `O(q·t_V + t_e)`, proof only in
  the full version.
- **Paper.** Theorem 1, PDF p. 15. Hypotheses: (i) an `r`-challenge **public-coin** interactive
  proof; (ii) functions `BadCh` and `e` as in §4.1; (iii) `|BadCh(τ')|/|Ch_i| ≤ ε` for **every**
  round `i` and every partial transcript; (iv) the prover is **algebraic** and makes at most `q`
  oracle queries; the distinguisher is unbounded. Conclusion:
  `Adv^{sr-wee} ≤ q·ε + p_fail`, extractor in time `O(q·t_V + t_e)`. The proof (PDF p. 15) is
  short: the extractor answers honestly, so the two games' views coincide; an accepting path is
  either bad (each of the at most `q` challenges is uniform in `Ch_i`, so probability `≤ q·ε`) or
  in `T_fail`. The **uniformity of each challenge in `Ch_i`** is used exactly there. No
  rewinding; the extractor is online (it reads the representations of each query).
- **Verdict.** CONFIRMED, with the hypotheses now explicit. Report 10 §6.3's caveat can be
  removed.
- **Departure of the spec (not an error).** Our challenges are not uniform (digest mod `p`, and
  128-bit cuts). The spec replaces "`|BadCh|/|Ch_i| ≤ ε` with uniform sampling" by "a count of bad
  values times the largest point probability" (S3, `digestMult`, `fibreMax`). This is the same
  proof with `Pr[c ∈ BadCh] ≤ |BadCh| · max_c Pr[c]` in place of `|BadCh|/|Ch_i|`; it is our own
  generalisation and the Lean game proves it directly (`card_badHit_le`), so nothing is cited.

### 5.3 Theorems 2 and 3, Fiat-Shamir (report 11 §3d; report 10 §6.3, §8.1)

- **Report 11 says**: Theorem 2 (fs-ext-1, statement committed before the oracle) adds
  `(q + 1)/2^{sLen}`, the smallest challenge set's size for non-bit-string challenges; Theorem 3
  (fs-ext-2, adaptive statement) is `q·ε + p_fail,FS`, proof "omitted"; the hash is of the whole
  prefix including `pp` and `x`; the extractor sees only the final statement and proof with their
  representations.
- **Paper.** §4.2, PDF pp. 16-18. The transform hashes the **whole prefix**
  `(pp, x, a_1, c_1, …, a_i)` and truncates to `cLen_i` bits, `sLen ≤ cLen_i ≤ hLen`. Figure 4
  (fs-ext-1): the prover outputs `[x]` **before** the oracle is sampled, then `[π]`. Theorem 2,
  PDF p. 16: `Adv^{fs-ext-1} ≤ Adv^{sr-wee} + (q + 1)/2^{sLen}`; the proof (PDF pp. 16-17) builds a
  state-restoration prover that parses each hash query as `(pp, x, s, t)` with `t` of the fixed
  length `l_{i+1}` of the next prover message, so it relies on **fixed message lengths** and on
  whole-prefix hashing; the paragraph after the proof extends it to non-bit-string challenge sets
  with denominator the smallest set (e.g. `(q + 1)/(p − 1)` for `Z_p^*`), without saying how a
  uniform element of such a set is derived from the hash. Figure 5 and Theorem 3, PDF p. 18
  (fs-ext-2, the prover outputs `([x], [π])` together): `Adv ≤ q·ε + p_fail,FS`, extractor
  `O(q·t_V + t_e)`; "The proof of this theorem is similar to Theorem 1 and has been omitted" —
  **also in the full version**.
- **Verdict.** CONFIRMED (both reports). New precisions: Theorem 3's proof is omitted in the
  full version too; Theorem 2's proof needs fixed-length messages; the non-bit-string case is a
  remark, not a theorem.
- **Bearing.** The spec's T4 is an fs-ext-2 statement (adaptive public inputs, straight-line
  extractor on the final representations) for a **hash chain** with non-uniform challenges.
  None of Theorems 1-3 applies verbatim (whole-prefix hashing, uniform challenges); the spec
  already says so (S8, §10.3) and proves the step itself. Its bound
  `(Q + k)·roundError + chain + root` has the shape of Theorem 3 (`q·ε + p_fail`) with two
  additions GT do not need: `k` extra fresh queries made by the verifier, and the quadratic
  chain-collision term. Both are sound (larger than GT's); nothing to change.

### 5.4 Composition, adaptivity, scope (report 11 §3d "What the paper says about modelling")

- **Report 11 says**: AGM extraction does not compose; prior PCS-in-AGM analyses are a
  "heuristic validation"; for pairing-based PCS the basis is the same and this "can likely be made
  rigorous fairly easily"; adaptive statements are easier, the non-adaptive range-proof analysis
  rewinds once and loses a square root; online extraction "only meaningful in ideal models or
  using knowledge assumptions"; PLONK is not analysed (future work).
- **Paper.** Remark 1 and "AGM and composition", PDF p. 3; the pairing-based remark, PDF p. 9;
  "Adaptive vs non-adaptive", PDF p. 4, and §7, PDF pp. 59-61 (Theorems 8, 9; Theorem 8's proof
  omitted); "Beyond the AGM", PDF p. 5; pairing-based instantiations of IOPs (Marlin, PLONK
  cited) as future work, PDF p. 3.
- **Verdict.** CONFIRMED (every item, now with pages).
- **Bearing.** (a) The spec's single real-to-ideal step on the final pairing equation (§6.1)
  is the monolithic analysis GT20 recommends; no PCS extractor is composed. (b) T4 is in the
  adaptive setting and the statement carries **no group element** (public inputs are scalars;
  the committed instance commitment is the identity), so GT20's non-adaptive difficulty does
  not arise and **no rewinding is needed**. (c) For T6 the statement of a level carries
  accumulator points produced by another level; that is GT20's non-adaptive situation
  (statement group elements not produced by this prover), where their analysis needed one
  rewinding and lost a square root. This supports decision S10 (per-level errors as
  hypotheses, not derived from T4); add it to S10's "Why".

### 5.5 Theorems 4-7 and the q-DLOG variant (report 11 §3d)

- **Report 11 says**: Sonic (Theorem 7) `18nq/(p − 1) + Adv^{4n-dl} + 2·Adv^{dl}`; Bulletproofs
  (Theorems 4, 6) `(14n + 8)q/(p − 1) + Adv^{dl} + 1/p`, Corollary 1 `((14n + 9)q + 1)/(p − 1) + …`;
  Theorem 5 tightness; the `q`-dl game (Figure 1) gives powers `x^d` for `d = −q..q` and is
  flagged as different from other "q-DLOG" problems; the FS corollary for Sonic is only in the
  full version.
- **Paper.** Figure 1 and the remark below Lemma 2, PDF p. 10; Theorem 4 and Corollary 1, PDF
  p. 20; Theorem 6 and Corollary 2 (§5.3); Theorem 7 and Corollary 3 (the Sonic FS corollary),
  PDF p. 43.
- **Verdict.** CONFIRMED. Consequence: do not cite GT20's `q`-dl (two-sided powers) for the spec's
  hardness term; cite FKL Figure 15 or GWC19 Definition 2.1 (one-sided), or simply the root game.

### 5.6 A footnote that bears on the model: GT20 footnote 6

- **Paper.** Footnote 6, PDF p. 43 (Sonic section, symmetric pairing): Sonic's reduction of
  polynomial extractability to its `q`-DLOG variant "does not seem to account for" an algebraic
  adversary representing commitments over the powers in the **other** source group.
- **Bearing.** With a symmetric pairing, `G₁` outputs may be represented over `G₂` setup
  elements too, which changes the represented polynomial (and its degree bound). The spec's
  `Rep` (coefficients over `[τ^i]₁, i < N` only) is right **only for a type-3 pairing** under the
  asymmetric AGM convention (GWC19 §2.2). BLS12-381 is type 3, so the choice is correct, but the
  spec should state it as part of the model (§4.1) and as trusted (§4.2): "algebraic in the
  asymmetric sense: a `G₁` output is represented over the `G₁` elements received".

## 6. The spec's architecture against what the papers prove (SECURITY-SPEC §4, §6, §7.3-7.4)

The spec's chain is: a deterministic core T3 (accept ⇒ extracted table satisfies ∨ some
challenge in a bad set fixed before it ∨ `τ` a root of an explicit non-zero polynomial), then T4,
a probability bound over a random oracle against an algebraic adversary, with a straight-line
extractor that reads the coefficients.

### 6.1 Where it matches

| Piece of the spec | Paper that proves the same shape | Match |
|---|---|---|
| T3 as a per-transcript, deterministic implication | GT20 Lemma 6, PDF p. 23 (and Lemmas 9, 11): for an accepting transcript with no bad challenge, if `e` fails then a deterministic function returns a solution of the hard problem. GT20 §4.1 (PDF pp. 14-15) splits every proof into an information-theoretic part (`BadCh`) and a computational part (`p_fail`) | exact |
| Bad sets that are functions of the prefix only (S3, §5.1) | GT20 §4.1, PDF pp. 14-15: `BadCh(τ')` depends only on the extended transcript so far | exact (the Lean `ChainProtocol.bad` takes `ms.take (j+1)`, `es.take (j+1)`, `ch.take j`) |
| Straight-line extractor reading coefficients (S7, `extract`) | GWC19 KS-in-AGM, p. 10, and Lemma 4.7's extractor, p. 18; BDFG Def 2.3, p. 6; FKL Figure 19, p. 20 (one run); GT20 Theorem 1 (online) and Theorem 3 (from the final `[x], [π]` only) | exact; **no paper in the set needs rewinding in the adaptive setting** |
| One real-to-ideal step on the final pairing equation (§6.1 "pairing step") | GWC19 Lemma 2.2 (proof, p. 10); BDFG §4 (p. 10); GT20's warning on composition (PDF pp. 3, 9) | matches GT20's recommendation (monolithic, no PCS extractor composed) |
| Hardness as a root game (S6) | the event inside GWC19 Lemma 2.2's proof and FKL Theorem 7.2's proof, which both factor the polynomial | faithful specialisation; asymmetric, so weaker than GWC's symmetric `Q`-DLOG |
| Representations given at query time, plus uniqueness (Lean `QValid`, `diff_root`, `Mismatch`) | GT20 Figure 3, PDF p. 13: the extractor receives each query with its representations | exact; the uniqueness step (two valid representations ⇒ root of their difference) is implicit in GT20 and explicit in the Lean game, which is better |
| Bound `(Q + k)·ε + chain + root` | GT20 Theorem 3: `q·ε + p_fail,FS` (fs-ext-2) | same shape, with the verifier's `k` fresh queries and a chain-collision term added; both sound |
| Every count stated with the setup length `N`, not `n` (§3.1, §5.7) | GWC19 Def 4.1, p. 14: the **ideal party** enforces degree `< d`; nothing in KZG does | correct and necessary departure from the idealised model |

### 6.2 Where it departs (each is already handled, or needs one sentence)

1. **Hash chain, not whole-prefix hashing.** GT20 §4.2 (PDF p. 16) hashes
   `(pp, x, a_1, c_1, …, a_i)` every time, and Theorem 2's proof parses queries by fixed message
   lengths. The verifier hashes `d_{k−1} ‖ A_k`. Handled by S8 and the Lean game's own
   bookkeeping (`infoOf`, `block_inj`, `init_prefix`, `Coll`). No published theorem to cite;
   correct as is.
2. **Non-uniform challenges.** GT20 Figure 2 and the proof of Theorem 1 (PDF pp. 11, 15) sample
   each challenge uniformly from `Ch_i`; Theorem 2's non-bit-string remark (PDF p. 17) assumes a
   uniform element of the set. Handled by S3 (counts) and `card_badHit_le` (fibre bound
   `mult`). Our own generalisation; correct as is.
3. **Type-3 pairing.** FKL treats one group (symmetric pairing in §7); GT20 one group or a
   symmetric pairing (Sonic, with footnote 6). GWC19 §2.2 is the only paper in the set with the
   two-group convention the spec uses. **Needs a sentence in §4.1/§4.2** (see §8).
4. **Statements carrying group elements made elsewhere (T6 only).** GT20 §7 (PDF pp. 59-61):
   non-adaptive statements with group elements need rewinding and lose a square root. T4 is not
   affected (its statement has no group element); T6 is, which supports S10.
5. **The `k` fresh queries of the verifier.** GT20's Theorem 3 bound counts only the prover's
   `q` queries (its proof is omitted). The spec's `Q + k` is the safe count; keep it.
6. **No oracle other than the hash.** FKL allow an oracle for oblivious sampling whose outputs
   join the basis (p. 5); the verifier's model has none, and the hash returns bit strings. The
   spec's "not claimed: security against an adversary that is not algebraic" covers hash-to-curve
   or oblivious sampling; one could add "in particular one that samples curve points obliviously
   (FKL p. 5)".

No paper in the set needs rewinding, a programmable or different oracle model, or an
extractor with access to the adversary's code, for the adaptive statement T4 makes. The only
extra hypothesis we do not have is uniformity of challenges, which the spec replaces by counts.

## 7. Every place of SECURITY-SPEC.md that relies on these papers

The spec cites **no paper by lemma number**; it relies on them implicitly. Item by item:

| Spec place | What it relies on | Paper check | Verdict |
|---|---|---|---|
| §1 "Not claimed: … not algebraic" | FKL Def 2.1 | FKL p. 5 forbids oblivious sampling; GT20 PDF p. 5 "only meaningful in ideal models" | CONFIRMED; optional addition in §8 |
| §2.2 S2 (deterministic core + wrapper) | GT20 §4.1 split | GT20 PDF pp. 14-15, Lemma 6 PDF p. 23 | CONFIRMED (§6.1) |
| §2.2 S3 (counts, not probabilities) | — (our generalisation of GT20 Theorem 1) | GT20 assumes uniform challenges (PDF pp. 11, 15) | CONFIRMED as a departure, correctly motivated |
| §2.2 S6 (root game) | GWC19 Lemma 2.2 proof; FKL Thm 7.2 proof | GWC p. 10; FKL p. 22 | CONFIRMED; add the citations and "randomised root finding" |
| §2.2 S7 (straight-line, "what the AGM permits") | GWC19 §2.2; GT20 | GWC p. 10; GT20 Theorems 1, 3 | CONFIRMED |
| §2.2 S8 (FS proved locally) | GT20 §4.2 | whole-prefix hashing, PDF p. 16 | CONFIRMED |
| §2.2 S10 (T6 conditional) | GT20 composition, recursion | GT20 PDF p. 3; §7 PDF pp. 59-61 | CONFIRMED; add §7 (non-adaptive needs rewinding) to its "Why" |
| §4.1 "Algebraic adversary" | FKL Def 2.1; GT20 Fig. 3 | FKL pp. 6-8; GT20 PDF p. 13; GWC p. 9 | CONFIRMED; add: basis w.l.o.g. the setup because `KeyOf`; type-3 convention (GWC §2.2) |
| §4.1 "Hash" | GT20 ROM | GT20 PDF p. 16 | CONFIRMED |
| §4.1 "Hardness" ("equivalent to `(N,1)`-DLOG by root finding") | GWC19 Lemma 2.2; FKL Thm 7.2 | see §1.4, §4.2 | CONFIRMED in substance; naming nit (`N` powers = `(N−1, 1)`-DLOG), randomised reduction |
| §4.2 "The algebraic group model" trusted | FKL | — | CONFIRMED; add the asymmetric (type-3) clause |
| §6.3 `θ` `(w − 1)·u` | — | Haböck §3.4 uses `k` independent challenges, not powers of one `θ` | original count, no citation; CONFIRMED as derived |
| §6.3 `β` LogUp `2·u·(K + 1) − 1` | Haböck Lemma 5, Theorem 4 | roots `(M+1)|H| − 1` (Thm 4, p. 12) plus poles | CONFIRMED (upper bound) |
| §6.3 `β` permutation | GWC19 Claim A.1 | joint `n/|F|` over `(β, γ)` | row lists no count for the permutation's `β`; the Lean count is `M·u − 1` (`Piop.Permutation.atMost_badBeta`, `card U − 1`); add it |
| §6.3 `γ` `2·M·u − 1` | GWC19 Claim A.1 | GWC: `n` for the wrap-around rule; ours has the `z² = z` end rule | CONFIRMED as original (about twice GWC) |
| §6.3 `y` `m − 1` | GWC19 Claim 4.6(2) | stated `k`, proof `k − 1` (p. 16) | CONFIRMED |
| §6.3 `x` `n` + degree in `N` | GWC19 Lemma 4.7 (asymptotic) | no constant in GWC | CONFIRMED as derived |
| §6.3 `x1` `(sets × points)·batchErr` | halo2 book (not BDFG) | BDFG has no `x1` | CONFIRMED as derived; can be tightened (§8) |
| §6.3 `x2` `sets − 1` | BDFG Claim 3.2 = GWC Claim 4.6(2) | proof gives `#sets − 1` at one witness point | CONFIRMED for the paper; **the Lean count is `|T|·(m − 1)`** (§8) |
| §6.3 `x3` `N + t` (× `⌈p/2^128⌉` when cut) | BDFG §4 ("at most `2d`") | exact degree `N − 1 + |T|` (Lean `natDegree_G_le`) | CONFIRMED (spec is one too high; harmless) |
| §6.3 `x4` `batchErr (sets + 1)` | — | not in BDFG | CONFIRMED as derived |
| §6.3 setup secret, degree `≤ N` | GWC19 Lemma 2.2 | degree `≤ N` because the `G₂` side is fixed | CONFIRMED |
| §7.4 T4 bound | GT20 Theorem 3 | `q·ε + p_fail,FS`, proof omitted (PDF p. 18) | CONFIRMED in shape; ours adds `k` and the chain term (sound) |
| §10.1 "no proof … none found in the literature" (truncated powers) | GWC19, BDFG | both batch with powers of one uniform challenge (or independent ones) | NOT IN THESE PAPERS; finding stands |
| §10.3 "no published FS theorem covers a single-hash chain with no labels" | GT20, GWC19 §8.3 | GT20 whole prefix; GWC hashes the whole transcript and separates `β, γ` by an index (pp. 27-28) | CONFIRMED for these papers |
| §10.4 boolean lookup selector | Haböck | no selector in the paper | NOT IN THIS PAPER; finding stands as derived |
| §10.8 "end rule `z² = z` … not perfectly complete" | GWC19 | GWC footnote 9 (p. 20): PLONK's own permutation loses perfect completeness on a zero denominator | CONFIRMED; could add "as does GWC19's, footnote 9" |

## 8. Changes to make

Each item: file, place, old wording (abridged with "…" where long), new wording. Page numbers
are those of the copies in `papers/` (GT20: PDF pages). Nothing below has been applied.

### 8.1 `security/research/10-papers-piop.md`

1. **§1.1, first paragraph.** Old: "**[M] GWC19 definitions (section 4.1).** A `(d, D, t, ℓ)`-*polynomial protocol* … each `h_j` being one of the …". New: tag **[V]** (GWC19 Definition 4.1, p. 14); state that `D` bounds the degree of each `F_i` (not of `G_i`); add "ranged protocols: unnumbered, §4.1, p. 15; knowledge soundness: Definition 4.3, item 3, p. 15, as `Pr[accept ∧ wrong witness]` negligible"; delete every mention of "Definition 4.2" (it is Remark 4.2).
2. **§1.2, "[M] caveat on the original".** Old: "As I remember GWC19's Claim 4.6, it is stated with *independent* coefficients `a_1..a_k` and error `1/|F|`; the powers-of-one-challenge form with `(k − 1)/|F|` is the one used by the final protocol …". New: "**[V] GWC19 Claim 4.6 (p. 15)** has two items: (1) independent coefficients, error `1/|F|`; (2) powers of one challenge, error stated `k/|F|`, proved `(k − 1)/|F|`, and it assumes `Z_S` splits into distinct linear factors. Lemma 4.5 uses item 1. Use `(k − 1)/|C|`."
3. **§1.4, "Gap to flag" and its later "Correction".** Replace "(and GWC19)" by: "the thesis. GWC19's Lemma 5.2 (pp. 20-21) excludes zero denominators as part of its bad event, without a count; its footnote 9 (p. 20) describes the same relaxation halo2 uses." Add: "Claim A.1 (p. 34): labels `i ∈ [n]`, threshold `n/|F|`, proof credited to Kohrita."
4. **§1.5, "[M] GWC19 Lemma 2.2".** Tag [V] (Definition 2.1, p. 9; Lemma 2.2, pp. 9-10); keep the thesis remark.
5. **§1.5, "[M] GWC19 Lemma 4.7".** Old: "a `(d,D,t,ℓ)`-polynomial protocol for `R` compiles, … under `2d`-DLOG; …". New: tag [V] (p. 17, proof p. 18); add "for a **public-coin** protocol with a **single** final identity; the statement is asymptotic, with no constant".
6. **§1.5, "[S] Batched KZG, one point".** Add: "GWC19 Definition 3.1 (p. 11), Remark 3.2 (not Lemma 3.2), Lemma 3.3 (efficiency, p. 13); error `t/|F|` at one point (p. 12)."
7. **§1.6, "[M] what GWC19 proves".** Old: "as far as I remember, nothing separate; …". New: "[V] GWC19 §4.2 (pp. 18-19): the two conditions (common input polynomial; at most one unevaluated polynomial per monomial, opened at one point), with an informal argument; no separate lemma."
8. **§1.7, table rows 3 and 5 and the closing sentence.** Row 3: replace "**[M]** that earlier paper versions were less explicit" by "**[V]** the acknowledgements (p. 32) thank Bowe for pointing out that public inputs were not hashed in the original Fiat-Shamir description; §8.3 (pp. 27-28) now derives `β`, `γ` from the whole transcript with indices 0, 1". Row 5: "the copy read is dated 17 July 2025 (34 pages)". Add a row: "an error in an early version's permutation argument, credited to Kopparty (acknowledgements, p. 32) — **[V]**". Closing sentence, old: "None of these is a *soundness* fix to the protocol itself; the only soundness-relevant item is the Fiat-Shamir input list, which is an implementation property (section 7)." New: "Two acknowledged corrections are soundness-relevant: the permutation argument of an early version, and the Fiat-Shamir input list. The current text's soundness argument has neither problem."
9. **§3.1, the quoted Lemma 5 and the constant.** Old: "> Let `char F = p > N`, and let `(a_i)_{i<N}`, `(b_i)_{i<N}` … `Σ_i 1/(X − a_i) = Σ_i m_i/(X − b_i)` in the function field `F(X)`." New (paraphrase, [V], Lemma 5, p. 6): "char `F` > `N`; sequences `a`, `b` of the same length `N`; `{a_i} ⊆ {b_i}` iff some `m` in `F` gives `Σ 1/(X + a_i) = Σ m_i/(X + b_i)`; moreover the sets are equal iff all `m_i ≠ 0`." Replace "I could not confirm the exact constant; do not quote it." by "Theorem 4 (p. 12): `ε < ((M + 1)·|H| − 1)/(|F| − |H|) + (K + 1)/|F| + ε_sumcheck`, with `ε_sumcheck` from Theorem 2 (p. 8); Protocol 2 needs char `F > M·2^n` (pp. 9-10)." Mark Lemma 4 [V] (p. 6).
10. **§6.3.** Old: "**GT20's exact statement and its hypotheses were not checked against the paper.**" New: "[V] GT20 Theorem 1 (full version, PDF p. 15): public coin; `|BadCh|/|Ch_i| ≤ ε` for every round and partial transcript; **challenges sampled uniformly from `Ch_i`** (used in the proof); algebraic prover, `q` queries; extractor online, time `O(q·t_V + t_e)`." Change the heading tag [S] to [V].
11. **§9, table.** Delete the GWC19, Haböck and GT20 rows (now checked: this file, §§1, 2, 5).

### 8.2 `security/research/11-papers-argument.md`

1. **§3d, "Copy read" paragraph.** Old: "the proofs of Theorems 1, 2, 6, 7 and the description of Sonic are only in the full version and are NOT VERIFIED here." New: "The full version (25 June 2021) was later read (report 14 §5): proofs of Theorems 1 and 2 at PDF pp. 15-17, Sonic and Theorem 7 at PDF p. 43; Theorem 3's proof is omitted in the full version too."
2. **§3d, Theorem 1.** After "If `|BadCh(τ')| / |Ch_i| ≤ ε` for every `i` and every partial transcript," add "for a public-coin protocol whose challenges are **uniform** in `Ch_i`".
3. **§1d / 2c, heading "Section 3: batched KZG (Definition 3.1, Lemma 3.2)".** In the version of 17 July 2025 the item is "Remark 3.2"; efficiency is Lemma 3.3. Keep "Lemma 3.2" only if the citation is to the 2019 version.
4. **§5a, first bullet.** Old: "Fuchsbauer–Kiltz–Loss (ePrint 2017/620, CRYPTO 2018). NOT VERIFIED against the paper (no accessible copy)." New: "VERIFIED (version of 15 April 2019): Definition 2.1, pp. 6-7, basis = all group elements received so far; oracle outputs that are group elements join the basis (pp. 7-8); oblivious sampling forbidden unless through an oracle (p. 5); non-group inputs must not depend on group elements (p. 7)."
5. **§5a, "Two-group subtlety".** Add: "FKL treat one group (and a symmetric pairing in §7); only GWC19 §2.2 states the two-group convention; GT20 footnote 6 (PDF p. 43) shows the issue with symmetric pairings."
6. **§8c, L3.** Old: "This is the halo2/BDFG-style multi-point argument; **BDFG 2020/081 was not accessible (NOT VERIFIED)**, and with truncated powers …". New: "BDFG 2020/081 (§4, pp. 9-10) proves a two-challenge version (`γ` ↔ `x2`, `z` ↔ `x3`, error `2d/|F|` for `z`, Claim 3.2 for `γ`); `x1`, `x4` and truncation are not in it. Extraction is at commitment time (Definition 2.3, pp. 6-7). With truncated powers …".
7. **§8e, item 2.** Old: "has its proof omitted in the proceedings version; the full version was not accessible." New: "has its proof omitted in the full version too (PDF p. 18)."
8. **§9.** Remove "FKL 2017/620; BDFG 2020/081;" and "the full version of Ghoshal–Tessaro 2020/1351 (proofs, Sonic description);" and "any PLONK revision after December 2019" (the 2025 revision has been read).

### 8.3 `SECURITY-SPEC.md` (no statement changes; wording and citations only)

1. **§4.1, row "Algebraic adversary".** Old: "Each `G₁` element the adversary outputs, in the proof or inside a hash query, comes with coefficients over the `N` setup elements." New: append "This is the asymmetric algebraic model of GWC19 §2.2 for a type-3 pairing: a `G₁` output is represented over `G₁` elements only. The key's `G₁` elements are commitments to public polynomials (`KeyOf`), so the setup is enough as a basis (FKL Definition 2.1; GT20 Figure 3)."
2. **§4.1, row "Hardness".** Old: "This is equivalent to the `(N,1)` discrete-logarithm problem by root finding; the equivalence is cited, not formalised." New: "Root finding turns a win into `τ`, so the game is no easier than the discrete-logarithm problem given `N` powers in `G₁` and `[τ]₂` (GWC19 Lemma 2.2, proof; FKL Theorem 7.2, proof). The reduction is randomised, cited, not formalised. GT20's two-sided `q`-dl is a different problem and is not the one meant."
3. **§4.2, row "The algebraic group model".** Append: "In its asymmetric form, which needs a type-3 pairing (BLS12-381 is one). FKL state the model for one group; with a symmetric pairing the basis would include `G₂` elements (GT20 footnote 6)."
4. **§2.2, S10, "Why".** Append: "GT20 §7 (PDF pp. 59-61): when a statement contains group elements the prover did not produce, AGM extraction needed one rewinding and lost a square root."
5. **§2.2, S3 or S7, "Why" (optional citation).** "Same split as GT20 §4.1 (`BadCh`, `p_fail`, PDF pp. 14-15) and Theorem 3 (PDF p. 18), whose proof is omitted, with counts in place of uniform challenges."
6. **§6.3, row `x2`.** The count `sets - 1` is what BDFG's argument gives for **one** witness point, but the frozen Lean count is `points × (sets − 1)` (§9 below). Either keep `sets - 1` and change the Lean bad set, or write `|T|·(sets - 1)`. The choice does not move T4, whose per-round term uses the largest count (`x3`).
7. **§6.3, row `β`.** The permutation part gives no count. Add "Permutation `M·u - 1`" (the Lean `Piop.Permutation.atMost_badBeta`, `card U − 1`).
8. **§10.8 (optional).** Add: "GWC19's own permutation argument has the same zero-denominator issue (footnote 9, p. 20)."

## 9. Affects a Lean statement

Checked against the papers: `Game/Experiment.lean`, `Game/Protocol.lean`, `Statements.lean`
(T3, T4), `Piop/Logup/Core.lean` and `Sound.lean`, `Piop/Permutation/Count.lean`,
`Piop/Vanishing/Quotient.lean`, `Opening/Pairing.lean`, `Opening/Rounds.lean`. **No frozen
statement was found false.** One is weaker than the spec says, and two docstrings contradict
their definitions.

1. **`Opening/Rounds.lean`, `atMost_bad2`: too weak for the spec, and its docstring is wrong.**
   The statement bounds `bad2` by `Γ.allPts.card * (Γ.m - 1)`, because `bad2` is defined with
   `∃ i, ∃ z ∈ Γ.pts i, …`, a union over every point with a false batched claim. The docstring
   says "at most `m − 1`", and so do SPEC §6.3 (row `x2`, `sets - 1`) and report 11 L3. BDFG's
   argument for `γ` (Claim 3.2, p. 7, used in §4) and GWC19 Claim 4.6(2) give `#sets − 1`
   **for one witness point**, and one point is enough: if some `q_i(z) ≠ r_i(z)` and `G = 0`,
   evaluating `G` at a **chosen** false `(i*, z*)` already puts `x2` in the bad set (`Z_T(z*) = 0`
   kills the `f` term, and `Z_{T∖S_{i*}}(z*) ≠ 0`). Fix (preferred): define `bad2` from one witness
   chosen as a function of `(Γ, w1)` only (for example the least false pair in a fixed order),
   then state `AtMost (Γ.bad2 w1) (Γ.m - 1)`. `step2` still goes through with the chosen witness,
   and S3 is respected because the choice depends only on the prefix. Fix (alternative): keep the
   Lean and change SPEC §6.3 row `x2` to `|T|·(sets - 1)` and the docstring. Either way T4 does
   not move, because `roundError` takes the largest count and `x3` dominates.
2. **`Opening/Rounds.lean`, `bad1`: docstring and definition disagree.** The docstring says "for
   the first (chosen) set and point with a false claim", but the definition is `∃ i, ∃ z ∈ …` (a
   union). `atMost_bad1`'s count `Σ_i |S_i|·batchErr (n_i)` matches the union and SPEC §6.3, so
   the statement is right. Either fix the docstring, or use the same chosen-witness definition,
   which would tighten the count to `max_i batchErr (n_i)` (optional).
3. **`Piop/Logup/Sound.lean`, `atMost_badBetaVals`: CONFIRMED.** Its `hchar : CountsInject K (u *
   Fintype.card ι)` is Haböck's characteristic condition (Protocol 2, char > `M·2^n`, pp. 9-10)
   moved to inputs × rows. The core lemma has no characteristic hypothesis, which is right:
   Haböck's Lemma 4 (p. 6) holds over any field. The `_zmod` variant without `hchar` falls back to
   the trivial bound, so it is not stronger than the paper.
4. **`Piop/Permutation/Count.lean`, `atMost_badBeta` / `atMost_badGamma` / `PermutationOk.labels`:
   CONFIRMED.** Injective labels (`hι`, `LabelsOk`: `δ ≠ 0`, disjoint cosets, `ω` of order `n`)
   is the "distinct `s_i`" hypothesis of GWC19 Claim A.1 (p. 34).
5. **`Piop/Vanishing/Quotient.lean`, `atMost_badY` (`I.length - 1`) and `atMost_badX` (`n + Δ`):
   CONFIRMED.** `m − 1` is Claim 4.6(2)'s proof bound (the stated `k` is looser).
6. **`Opening/Pairing.lean`, `residual_dichotomy` (degree `≤ N`), with `Game/Experiment.lean`,
   `rootWins` (degree `≤ D`), and `Laws.errDeg ≤ D`: CONFIRMED.** These are GWC19 Lemma 2.2
   specialised to a fixed `G₂` side; `D = N` is the intended instance.
7. **`Game/Experiment.lean`, `Algebraic`, `QValid`, `card_badHit_le`, `ks_bound`; `Statements.lean`,
   `KnowledgeSound`: CONFIRMED in shape.** Representations given with each query are GT20's
   online srs-wee (Figure 3, PDF p. 13); bad sets taking only the prefix are GT20 §4.1. The
   bound has the shape of Theorem 3 with `Q + k` and a chain term added. Uniformity is replaced
   by a fibre bound (`mult`), our own generalisation. One documentation point, not a defect:
   the representation basis is the `N` setup elements only. That is without loss of generality
   only because the key's `G₁` elements are commitments to public polynomials (`KeyOf`) and
   because the pairing is type 3 (§4.1, §5.6). The docstrings of `Algebraic` and of
   `KnowledgeSound` should say so.
