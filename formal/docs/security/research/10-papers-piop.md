# 10 — Paper-level security statements for the information-theoretic (PIOP) layer

> **Checked against the papers on 2026-12-27.** The five primary PDFs (GWC19 2019/953, Haböck 2022/1530, BDFG 2020/081, FKL 2017/620, GT20 2020/1351) were later read in full: see [14-paper-check.md](14-paper-check.md). Where this report's [M], [S] or NOT VERIFIED statements about those papers differ from report 14, report 14 is right; its §8 lists every correction to this report. Main ones: GWC19 has no Definition 4.2 (Remark 4.2) and no Lemma 3.2 (Remark 3.2); Claim 4.6 item 2 is proved at (k−1)/|F| and needs distinct linear factors; Lemma 4.7 is for a public-coin protocol with one identity and has no constant; the acknowledgements record two soundness-relevant corrections (an early permutation argument, public inputs missing from Fiat-Shamir); BDFG has two challenges, not four; GT20 Theorem 1 assumes uniform challenges.

Status: research notes for the specification of the Lean 4 security theorems of a
halo2-style verifier (KZG on BLS12-381, custom gates, chunked grand-product permutation,
univariate running-sum LogUp with selector, "trash" argument, linearisation, batched
multi-point KZG opening, Keccak transcript, optional truncated challenges, multi-phase
challenges).

Complete: sections 0-9. Section 8 holds the three closing deliverables (error formula,
side conditions, defensive properties); section 9 lists what remains to be confirmed.

---

## 0. How to read this report: what was verified against a source, what was not

### 0.1 Access limitation (read this first)

`eprint.iacr.org` answered every automated request of this session with HTTP 403 and a
bot-detection challenge page. I did not work around it, and two attempts to read the same
PDFs from other hosts (a web archive and an institutional mirror) were refused by the
session's permission system. Consequence:

* **No ePrint PDF was opened in this session.** This covers PLONK (2019/953), LogUp
  (2022/1530), LogUp-GKR (2023/1284), ProtoStar (2023/620), weak Fiat-Shamir (2023/691),
  BGKTTZ (2023/1071), Ghoshal-Tessaro (2020/1351), "Halo Infinite" (2020/1536), the
  "last challenge" report (2024/398).
* Statements from those papers are given below **from memory and/or from secondary
  sources that were actually fetched**, and each one carries one of these tags:

| Tag | Meaning |
|---|---|
| **[V]** | Verified in this session against the cited URL (the text was fetched and read). |
| **[S]** | Taken from a secondary source fetched in this session that restates the primary; the primary was not opened. |
| **[M]** | Reconstructed from memory. The statement is, to the best of my knowledge, faithful in substance, but **lemma numbers, constants and exact wording must be re-checked against the PDF before they are quoted in a specification**. |
| **[D]** | Derived here (my own derivation for the system at hand); not a claim about any paper. Every [D] statement is elementary and comes with its proof outline, so it can be checked on its own. |

A human with a browser can clear every [M] tag in an hour; section 9 lists exactly which
lemma numbers to confirm.

Primary sources that **were** opened and read (all outside ePrint): the halo2 book;
Sefranek's thesis on PLONK's security (a full modular proof with explicit constants);
the Chiesa-Yogev book; Attema-Fehr-Klooß (Journal of Cryptology version); the FC 2026
short paper on the Last Challenge attack; the Plonky2 draft paper; Soukhanov's Logup*
note; Gabizon's RAP note; upstream midnight-zk sources, README and CHANGELOG; Plonky3's
LogUp module; the ZKProof wg-plonkish relation and Lean files.

### 0.2 Local files read (read-only) to align the report with the verifier at hand

To state "the exact lemma the protocol needs" I read, without modifying anything, the Rust
verifier sources of the repository (`proofs/src/plonk/{verifier,permutation,logup,trash}.rs`
and sub-modules). Where a formula below is said to be "as implemented", it was read there.
The same files were also fetched from the public upstream
(`https://github.com/midnightntwrk/midnight-zk`, branch `main`) to see what upstream claims;
upstream `main` has since moved (see 4.1 and the schedule in 5.2).

### 0.3 Notation used throughout

* `F` prime field of order `r` (BLS12-381 scalar field), `n = 2^k`, `H = <ω>` of order `n`,
  `Z_H(X) = X^n − 1`, `L_i` the Lagrange basis of `H`.
* `t` = number of blinding rows (halo2: `blinding_factors`), `u = n − t − 1` the index of
  the "last" row; rows `0..u−1` are the *usable* rows, row `u` is the *last* row, rows
  `u+1..n−1` are the *blinding* rows. `l_0 = L_0`, `l_last = L_u`,
  `l_blind = Σ_{j>u} L_j`, `l_active = 1 − l_last − l_blind`.
* `C ⊆ F` the challenge set actually sampled (|C| = r for full challenges; |C| = 2^128 for
  truncated challenges, see 6.5). Every error term is written `(number of bad challenges)/|C|`;
  sections 6.2 and 8.0 replace `1/|C|` by the exact maximal point probability of the
  Keccak-derived challenge (`η = 3/2^256`, about `1.36/r`).
* `d` = constraint-system degree (halo2 `cs.degree()`), so every identity numerator has
  `X`-degree at most `d(n−1)` and the quotient has at most `d−1` limbs of degree `< n`.


---

## 1. PLONK (Gabizon, Williamson, Ciobotaru, ePrint 2019/953)

### 1.0 Sources actually read

| Source | URL | Status |
|---|---|---|
| GWC19 itself | https://eprint.iacr.org/2019/953 | **not opened** (0.1); everything attributed to it directly is [M] |
| M. Sefranek, *How to Simulate PLONK: A Formal Security Analysis of a zk-SNARK*, TU Wien thesis, 2023 | https://repositum.tuwien.at/bitstream/20.500.12708/188597/1/Sefranek%20Marek%20-%202023%20-%20How%20to%20Simulate%20PLONK%20A%20Formal%20Security%20Analysis%20of%20a...pdf | **[V]** read in full for chapters 4 to 7 and appendix A. It restates GWC19's lemmas *with GWC19's own numbering in brackets* ("Lemma 5.1 (Claim 4.6)", "Lemma 6.1 (Claim A.1)", "[GWC19, Lemma 2.2]", "[GWC19, Sec. 3.1]", "[GWC19, Sec. 4.2]", "[GWC19, Sec. 5.1]", "[GWC19, Sec. 7]", "[GWC19, Sec. 8]"), re-proves each one and gives the only explicit end-to-end bound I found. |
| Plonky2 draft paper, section 3.4 "Soundness analysis" | https://github.com/0xPolygonZero/plonky2/blob/main/plonky2/plonky2.pdf | **[V]** |

The thesis is the best single document to formalise from: it is self-contained, every
step has an explicit probability, and its numbering cross-references GWC19.
Its bound is for the **interactive** protocol against an algebraic prover; it does not
do the Fiat-Shamir step (that is section 6 here).

### 1.1 Polynomial protocols and ranged polynomial protocols (GWC19 section 4)

**[M] GWC19 definitions (section 4.1).** A `(d, D, t, ℓ)`-*polynomial protocol* is a
multi-round protocol between a prover, a verifier and an ideal trusted party `I`:
preprocessed polynomials `g_1..g_ℓ` of degree `< d` are known to `I`; the prover sends
`t` polynomials `f_1..f_t` of degree `< d` to `I` over the rounds, the verifier sends
random coins; at the end the verifier asks `I` whether a set of identities
`F_i(X) := G_i(X, h_1(v_1(X)), .., h_M(v_M(X))) ≡ 0` holds, each `h_j` being one of the
`f`'s or `g`'s, `G_i` of total degree at most `D`, `v_j` of degree `< d`; the verifier
accepts iff all hold. An *`S`-ranged* polynomial protocol is the same with "holds on every
point of `S`" in place of "is the zero polynomial". Knowledge soundness of a polynomial
protocol *for a relation `R`* asks for an efficient extractor that reads the prover's
messages to `I` and outputs a witness whenever the verifier accepts with non-negligible
probability.

**[S] The same notions, as restated and made precise in the thesis** (section 5.1,
relation `R_(d,D,t,ℓ)`, Construction 5.1; section 5.2, relation `R^S_(d,D,t,ℓ)`,
Construction 5.2). The thesis folds the ideal party away and states the relations
directly:

* index: `G_1..G_k` (degree ≤ `D`), input-selecting polynomials `v_{i,j}` (degree ≤ `d`),
  a map `µ` choosing which polynomial feeds which slot;
* statement: the `ℓ` public polynomials; witness: the `t` private polynomials;
* `R`: every `F_i ≡ 0`; `R^S`: every `F_i` vanishes on `S` **and `deg F_i ≤ d̂ + |S|`**,
  where `d̂ := max(d, |S|, d²D − |S|)` is the degree of the SRS.

Formalisation note. The degree conjunct in `R^S` is there because the SRS is longer than
`d`, so an algebraic prover can commit to polynomials of degree up to `d̂`. This is the
first place where the **SRS length, not the domain size `n`, enters the error term**
(see 8.2, side condition S2).

### 1.2 Reduction of several identities to one (GWC19 Claim 4.6)

**[S] Thesis Lemma 5.1, labelled "(Claim 4.6)".** Let `F_1..F_k ∈ F[X]`, `S ⊂ F`,
`Z_S = Π_{a∈S}(X − a)`, `F := Σ_i α^{i−1} F_i`. If some `F_{i*}` is not divisible by
`Z_S`, then `Pr_α[ Z_S | F ] ≤ (k − 1)/|F|`.

Proof outline [V, thesis p. 35]: pick `x ∈ S` with `F_{i*}(x) ≠ 0`; `Z_S | F` forces
`Σ_i α^{i−1} F_i(x) = 0`, a non-zero polynomial in `α` of degree `≤ k − 1`.

**[M] caveat on the original.** As I remember GWC19's Claim 4.6, it is stated with
*independent* coefficients `a_1..a_k` and error `1/|F|`; the powers-of-one-challenge form
with `(k − 1)/|F|` is the one used by the final protocol and by every implementation
(halo2's `y`). Plonky2 section 3.4.2 **[V]** states the same fact with the slightly loose
count `l/|F_p|` for `l` constraints. Use `(k − 1)/|C|`.

Lean shape (information-theoretic, no probability needed):
`{α ∈ C | Z_S ∣ Σ α^i F_i}.card ≤ k − 1` whenever `∃ i, ¬ Z_S ∣ F_i` (roots of a non-zero
polynomial of degree ≤ k−1: `Polynomial.card_roots'`).

### 1.3 The quotient check (ranged protocol)

**[S] Thesis Construction 5.2 and section 5.2.1.** Prover commits to
`T = (Σ α^{i−1}F_i)/Z_S`; verifier draws `δ`; prover sends evaluations; verifier checks
openings and `Σ α^{i−1} G_i(δ, y..) = y_T · y_Z`. Bound proved (thesis eq. 5.31):

```
Pr[V accepts ∧ (i,x,w) ∉ R^S]  ≤  ε_Open + 2·( max(d̂·d·D, d̂ + |S|) + k − 1 ) / |F|
```

The factor 2 and the `max` come from three sub-events: Lemma 5.1 (`(k−1)/|F|`),
Schwartz-Zippel on `Σ α^{i−1}F_i − T·Z_S` at `δ` (degree ≤ `max(d̂ d D, d̂+|S|)`), and a
degree-overflow event (thesis Claim 5.1) that exists only because of the degree conjunct
in `R^S`.

Formalisation note [D]. If the target relation is stated on the *values on `H`* (the
circuit relation, as needed here) and not on polynomials of bounded degree, the
degree-overflow event disappears and the bound is the plain
`(k − 1)/|C| + deg(Σ α^{i−1}F_i − T·Z_S)/|C|`. The degree is bounded by `d_cs · D_srs`
and by `D_srs + (limbs−1)(n−1) + n`, where `D_srs` is the largest degree committable with
the SRS (see S2).

### 1.4 The permutation-check lemma (GWC19 section 5, Claim A.1)

**[S] Thesis Lemma 6.1, labelled "(Claim A.1)".** Fix distinct `s_1..s_n ∈ F`, a
permutation `σ` of `[n]`, vectors `a, b ∈ F^n`. If

```
Pr_{β,γ}[ Π_i (a_i + β s_i + γ) = Π_i (b_i + β s_{σ(i)} + γ) ]  >  n/|F|
```

then `a_{σ(i)} = b_i` for all `i`.

Proof outline. Both sides are products of `n` linear forms in `(β, γ)`, each monic in
`γ`. `F[β,γ]` is a UFD, so the two products are equal as polynomials iff the multisets of
factors `{(s_i, a_i)}` and `{(s_{σ(i)}, b_i)}` are equal; since the `s_i` are distinct the
factor with label `s_{σ(i)}` on the left is the one with index `σ(i)`, hence
`a_{σ(i)} = b_i`. If the polynomials differ, their difference is non-zero of total degree
`≤ n` and Schwartz-Zippel gives at most `n·|C|` zeros in `C²`. This is exactly the proof
in Plonky2 section 3.4.1 **[V]** (which concludes "probability at most `n/|F_p|`").
**[V]** thesis footnote, p. 67: at the time of writing, "the original proof of Claim A.1
[..] was not fully satisfactory", and the latest GWC19 version uses a different, shorter
proof credited to Tohru Kohrita. So the lemma statement is stable across versions, the
proof in the paper is not.

**[S] Protocol and bound** (thesis Construction 6.1, section 6.1, eq. 6.17): with the
grand product `Φ` (`Φ(ω)=1`, `Φ(ω^{i+1}) = Φ(ω^i) f(ω^i)/g(ω^i)`) checked by the two
`H`-ranged identities `Φ(a)f(a) − Φ(aω)g(a) = 0` and `L_1(a)(Φ(a) − 1) = 0`,

```
Pr[V accepts ∧ copy constraints violated]  ≤  k·n/|F| + ε_{H-ranged}
```

for `k` wire polynomials. Thesis section 6.2 also notes the *completeness* error
`k·n/|F|` (a zero denominator `g(ω^i)` makes `Φ` undefined), which is the origin of
halo2's "0 or 1" relaxation (2.3).

**Gap to flag.** The thesis (and GWC19) cancel the telescoping product without discussing
`Φ(ω^i) = 0` or a zero factor of `f`/`g`. In the wrap-around formulation used by PLONK
this is harmless (`Φ(ω^{n+1}) = Φ(ω)` is automatic and the product identity
`Π f = Π g` follows by multiplying the `n` recurrences once `Φ(ω)=1` forces, inductively,
... only when no factor vanishes). With blinding rows the argument has to be redone; the
correct statement and count are in 2.3.

### 1.5 Compilation to an argument in the AGM (GWC19 Lemma 2.2, section 3, Lemma 4.7)

**[M] GWC19 Lemma 2.2** ("real" versus "ideal" pairing checks): for an algebraic
adversary given an SRS of degree `Q`, if a pairing-product check built from the
adversary's group elements passes, then, except with probability bounded by the
`Q`-DLOG advantage, the corresponding polynomial identity in the formal SRS variable
holds. **[V]** the thesis describes this lemma as "powerful, but informally stated" and
replaces it by a direct reduction (thesis section 4.2.2).

**[S] Batched KZG, one point** (thesis Construction 4.1 = "[GWC19, Sec. 3.1]", proof in
4.2.2): `k` commitments opened at one point with one batching challenge; an algebraic
adversary makes the verifier accept a wrong evaluation with probability

```
≤ (k − 1)/|F| + Adv^{d-DLog}
```

`(k−1)/|F|` is the batching challenge (roots of `Σ α^{i−1}(f_i(x) − y_i)`), the DLog term
is the event "pairing check passes but `F(X) ≠ Q(X)(X − x)`".

**[S] Batched KZG, `ℓ` points** (thesis section 4.3, eq. 4.20): with a second random
scalar combining the `ℓ` pairing equations,

```
≤ (k − 1)/|F| + (ℓ − 1)/|F| + Adv^{d-DLog}
```

**[M] GWC19 Lemma 4.7** (compilation): a `(d,D,t,ℓ)`-polynomial protocol for `R` compiles,
with the batched KZG scheme of section 3, to a protocol for `R` that is knowledge sound in
the AGM under `2d`-DLOG; the prover sends `t` commitments plus one opening proof per
distinct evaluation point plus the evaluations. Proof idea: replace each message to `I` by
a commitment, replace the final identity query by a random evaluation point and openings,
and bound the difference by Schwartz-Zippel (`D`-ish over `|F|`) plus the KZG extraction
error.
**[S]** the thesis's version of the same step is its section 5.1.1 (eq. 5.8/5.13):
`ε_Open + d²D/|F|`.

**[S] End-to-end bound for interactive PLONK in the AGM** (thesis eq. 7.6 to 7.9):

```
ε_PLONK ≤ k·n/|F| + 2·(max(d̂ d D, d̂ + n) + k' − 1)/|F| + (k'' − 1)/|F| + (ℓ − 1)/|F| + Adv^{d'-DLog}
        = (11n + 27)/|F| + Adv^{(n+2)-DLog}       (k=3, d̂=n+2, d=1, D=4, k'=3, k''=7, ℓ=2, d'=n+2)
```

This is the template for the target theorem here: one term per argument, each of the form
(count)/|F|, plus one computational term. What it lacks for our purposes: Fiat-Shamir
(multiply the statistical part by the number of oracle queries, section 6), lookups,
blinding rows, chunking, multi-point opening with more than two points.

### 1.6 Linearisation ("Maller's optimisation")

**[S] Thesis section 5.3** (attributing to "[GWC19, Sec. 4.2]"): instead of sending every
evaluation, the prover sends only the evaluations of the polynomials that are multiplied
by another unknown polynomial; the verifier forms, homomorphically, the commitment to
`L(X) := G(δ, f_1(δ_1), .., f_M(δ_M)) − Z_S(δ)·T(X)` where the selected polynomials are
left as polynomials in `X`, and checks through the opening protocol that `L(δ) = 0`.
Admissibility condition (thesis p. 40): the set `I_L` of slots left unevaluated must have
(i) a common input-selecting polynomial and (ii) at most one such slot per monomial of `G`.
**[V] what the thesis proves**: the linearised protocol has *the same* bound (eq. 5.35 =
eq. 5.31), because "verifier accepts and all openings are correct" still implies
`Σ α^{i−1}F_i(δ) = T(δ)Z_S(δ)`.
**[M] what GWC19 proves**: as far as I remember, nothing separate; the optimisation is
described in section 4.2 and used in the section 8 protocol, and the soundness of the
final protocol is argued for the unoptimised polynomial protocol.

[D] Statement to formalise ("linearisation is sound with no extra error"). Let the
verifier's linearisation commitment be `[L] = Σ_j c_j·[p_j]` with scalars `c_j` that are
functions of the challenges and of *opened* evaluations only. If (a) each `[p_j]` opens,
in the extractor's sense, to a polynomial `p_j`, (b) every evaluation used in a `c_j` is
the true evaluation of its polynomial, and (c) `[L]` is opened at `x` to the verifier's
expected value `e`, then `Σ_j c_j p_j(x) = e`, which is literally the fully evaluated
identity. No new bad challenge appears. As implemented here
(`proofs/src/plonk/linearization/verifier.rs`, read locally):

```
L(X) = (1 − x^n)·Σ_k x^{k(n−1)}·h_k(X)  +  Σ_{simple selectors S} (Σ_{j gated by S} y^j·id_j(x))·S(X)
expected value e = − Σ_{j fully evaluated} y^j·id_j(x)
```

Two things to carry in the spec: the quotient is recombined with powers of `x^{n−1}`
(not `x^n` as in the halo2 book), and only fixed-column "simple selector" commitments are
left unevaluated, so condition (ii) holds by construction provided each identity is
`selector × (selector-free expression)`.

### 1.7 Changes between versions of GWC19 that fixed soundness or zero-knowledge issues

| What | Evidence | Status |
|---|---|---|
| Zero-knowledge flaw: the three pieces of the quotient polynomial were committed without randomisation, so no simulator exists; fixed by adding random multiples of `X^n` (resp. `X^{n+2}`) across the pieces; disclosed publicly on 30 June 2022 | Thesis section 1.2 (p. 4) and section 7.1 (p. 57) | **[V]** |
| Proof of the permutation claim A.1 replaced by a proof credited to T. Kohrita | Thesis footnote p. 67 | **[V]** |
| Fiat-Shamir description: challenges must be derived from the whole transcript including the preprocessed input and the public inputs; the "Frozen Heart" write-up says the paper's own definition of "transcript" covers them and the bug is in implementations | https://blog.trailofbits.com/2022/04/18/the-frozen-heart-vulnerability-in-plonk/ ; the "last challenge" write-up says the paper version of 17 Aug 2022 specifies the derivation from the full transcript: https://www.openzeppelin.com/news/the-last-challenge-attack | **[V]** for what the write-ups say; **[M]** that earlier paper versions were less explicit |
| Number of blinding scalars for the permutation polynomial (3, since it is opened at two points and enters the quotient) and for wires (2) | Thesis Lemma 7.1 and the paragraph after it | **[V]** |
| ePrint revision list (the search result shows revisions up to 2024-02-23) | https://eprint.iacr.org/2019/953 (search snippet only) | not verified in detail |

None of these is a *soundness* fix to the protocol itself; the only soundness-relevant
item is the Fiat-Shamir input list, which is an implementation property (section 7).

**Correction to the "gap" paragraph of 1.4 (supersedes it).** In the wrap-around
formulation there is no gap, only an omitted argument: from the `n` recurrences
`Φ(ω^{i+1}) g(ω^i) = Φ(ω^i) f(ω^i)` (indices mod `n`) and `Φ(ω) = 1`, the identity
`Π f(ω^i) = Π g(ω^i)` follows *unconditionally* (multiply the recurrences to get
`P·(Πg − Πf) = 0` with `P = Π_i Φ(ω^i)`; if `P = 0`, the first zero of `Φ` after index 1
forces a zero `f`-factor and the last zero forces a zero `g`-factor, so both products are
0). The halo2 variant without wrap-around does need one extra bad event; see 2.3.

---

## 2. The halo2 book, and published analyses of halo2 / PLONKish with blinding rows

All of 2.1 to 2.5 is **[V]** against the book's sources
(`https://github.com/zcash/halo2/tree/main/book/src/design`, rendered at
`https://zcash.github.io/halo2/design/...`); page names are given for each item.

### 2.1 Protocol description and the relation (`design/protocol.html`)

* **Relation (section "Protocol").** The book's relation is *already multi-phase*: the
  statement is a polynomial `g(X, C_0, .., C_{n_a−1}, a_0(X), a_1(X, C_0, a_0), ..)`, the
  witness is the tuple of polynomials `a_0(X), a_1(X, C_0, a_0(X)), ..` where each `a_i`
  is a polynomial of degree `n−1` in `X` that may depend on the earlier challenge
  variables `C_0..C_{i−1}`, and membership is `g(ω^i, ..) = 0` for all `i ∈ [0, 2^k)`.
  `g` has degree at most `n_g(n−1)` in each indeterminate. The "advice" of this abstract
  protocol includes every committed polynomial: user advice, permutation products, lookup
  polynomials. So the book's relation is "the prover has a strategy, polynomial in the
  challenges, under which the combined constraint polynomial vanishes on the domain".
* **Protocol.** `n_a` rounds "commit `a_j`, receive `c_j`"; then `g'(X) := g(X, c_0, ..)`,
  quotient `h = g'/t` split into `n_g − 1` pieces of degree `< n`; challenge `x`;
  evaluations; multipoint opening with challenges `x_1, x_2, x_3, x_4`; then the inner
  product argument (replaced by KZG in the system at hand).
* **Challenge restrictions.** The book states that "the verifier's challenges cannot be
  zero or an element in `D`" and adds "additional limitations" per challenge. Note 5 in
  the zero-knowledge section explains the `D` exclusion as a zero-knowledge requirement
  (an opening at a domain point would reveal a witness value). Implementations (halo2,
  and the fork at hand) do **not** enforce this; it costs `(n+1)/|C|` per challenge at
  most and belongs in the bad-challenge count (S5 below).

### 2.2 Vanishing argument (`design/proving-system/vanishing.html`)

All relations (custom gates, lookup rules, permutation rules) are polynomials of degree at
most `d` in the columns, hence of `X`-degree at most `d(n−1)`; the verifier samples `y`
and the prover commits to `h(X) = (gate_0 + y·gate_1 + ..)/t(X)` in `d−1` pieces
`h_0 + X^n h_1 + ..`; the verifier samples `x` and checks the identity on the opened
evaluations. The book's soundness sentence is qualitative: if some relation is violated
then "with high probability" the check at `x` fails. Counts (from 1.2 and 1.3): `y` has at
most `N−1` bad values for `N` relations; `x` has at most `deg` bad values.

### 2.3 Permutation argument (`design/proving-system/permutation.html`)

* **Labels.** Cell `(column i, row j)` gets label `δ^i·ω^j`, `δ` a generator of the
  order-`T` subgroup, `T·2^S + 1 = p`, `T` odd, `k ≤ S`; "the `δ^i` are all distinct
  quadratic non-residues, provided that the number of columns that are enabled for
  equality is no more than `T`" (credited to the end of GWC19 section 8). **Side
  condition S3**: number of permutation columns `m ≤ T` (for BLS12-381's scalar field,
  `T` is astronomically large, but it is a hypothesis of the lemma: the labels must be
  pairwise distinct, i.e. the cosets `δ^i H` pairwise disjoint).
* **Basic rules**: `Z_P(ωX)·Π_i(v_i + β s_i + γ) − Z_P(X)·Π_i(v_i + β δ^i X + γ) = 0` and
  `l_0·(1 − Z_P) = 0`.
* **Blinding rows** ("Zero-knowledge adjustment"): `u = 2^k − t − 1` usable rows;
  `q_blind` is 1 on the last `t` rows, `q_last` is 1 on row `u` only; the product rule is
  multiplied by `1 − (q_last + q_blind)`; since wrap-around is lost, the final value is
  relaxed to `q_last·(Z_P² − Z_P) = 0`, "which gives perfect completeness and zero
  knowledge". The lookup page (`lookup.html`) says of the same relaxation that the bad
  case "occurs with negligible probability, soundness is not affected"; no count is given.
* **Chunking** ("Spanning a large number of columns"): `b` product polynomials
  `Z_{P,0..b−1}`, each covering `m` columns (in the code `m = cs_degree − 2`); first:
  `l_0·(1 − Z_{P,0}) = 0`; link: `l_0·(Z_{P,a}(X) − Z_{P,a−1}(ω^u X)) = 0`; last:
  `q_last·(Z_{P,b−1}² − Z_{P,b−1}) = 0`; product rule per chunk gated by
  `1 − (q_last + q_blind)`.
  The Rust verifier at hand implements exactly these four families (read in
  `proofs/src/plonk/permutation.rs`: `chunk_len = cs_degree − 2`, the `δ` power restarts
  at `δ^{a·chunk_len}` per chunk, `x_last = ω^{−(t+1)}·x`).

**[D] The lemma the halo2 permutation argument needs (statement and count).**
Let `W` be the number of permutation columns, `u` the number of usable rows, `N := W·u`,
`v_c` the value of cell `c = (i,j)`, `id_c = δ^i ω^j`, `s_c = s_i(ω^j)`.
Hypotheses: (H1) labels `id_c` pairwise distinct over the `N` usable cells;
(H2) `c ↦ s_c` is `id ∘ σ` for a permutation `σ` of the usable cells (a predicate on the
verifying key); (H3) the values `v_c` and `s_c` are fixed before `(β, γ)` is drawn.
Write `Num(β,γ) := Π_c (v_c + β·id_c + γ)` and `Den(β,γ) := Π_c (v_c + β·s_c + γ)`.

1. *(Telescoping, no probability.)* If the chunked rules hold on `H` for some
   `Z_{P,0..b−1}`, then `Num = Den` **or** `Num = 0` (as field elements, at the given
   `β, γ`). Proof: concatenate the `b` chunks into one sequence `z_0 = 1, .., z_{bu}`
   with `z_{k+1}·D_k = z_k·N_k`, `z_{bu} ∈ {0,1}`. If `z_{bu} = 1`: multiplying gives
   `Q·(ΠD − ΠN) = 0` with `Q = Π_{0<k<bu} z_k`; if `Q = 0` the first zero forces some
   `N_k = 0` and the last zero forces some `D_k = 0`, so both products vanish. If
   `z_{bu} = 0`: the first zero forces some `N_k = 0`, so `Num = 0`.
2. *(Counting.)* If `∃ c, v_{σ(c)} ≠ v_c` then `Num ≠ Den` as polynomials in `(β,γ)`
   (1.4), so the set of bad pairs is contained in the zero set of
   `Num·(Num − Den)`, a non-zero polynomial of total degree `≤ 2N`:
   `|Bad_{β,γ}| ≤ 2·W·u·|C|` out of `|C|²`.

So the **permutation round error is `2Wu/|C|`**, twice the textbook `Wu/|C|`; the second
`Wu/|C|` is the price of the "0 or 1" relaxation. (An independent formalisation, 2.6,
budgets `3Wu/|F|` for the same step, presumably counting zero denominators separately;
the argument above shows `2Wu` suffices.) Because `β` and `γ` are squeezed back to back
with no prover message in between, this is **one** round with challenge space `C × C`.

### 2.4 Multipoint opening argument (`design/proving-system/multipoint-opening.html`)

Group the commitments by the *set of points* at which they are queried; `x_1` combines
the polynomials of a group (`q_i`), the evaluations are combined the same way and
interpolated to `r_i`; `f_i := (q_i − r_i)/Π(X − point)`; `x_2` combines the `f_i` into
`f`; the prover commits to `f`; `x_3` is an evaluation point; the prover sends
`q_i(x_3)`; `x_4` combines `f` and the `q_i` into one polynomial opened at `x_3`.
Per-challenge counts from the book's own proof (2.5): `x_1`: `n_a + 1`; `x_2`: `n_q`;
`x_3`: `n − 1`; `x_4`: `n_q + 1` (with `n_a` committed polynomials, `n_q` point sets).
As implemented here (`proofs/src/poly/kzg/mod.rs`, read locally): `x_1` and `x_2` are
squeezed back to back *before* the commitment to `f` (one round, challenge space `C²`),
then `f`, then `x_3`, then the `q_i(x_3)`, then `x_4`, then a single KZG opening at
`x_3`; the point-set construction returns `Error::DuplicatedQuery` on a repeated
(commitment, point) pair (this is the fix of pitfall P4, section 7); in "truncated" mode
powers of `x_1` and `x_4` are *truncated powers*, which changes the counting (6.5).

### 2.5 What the book proves about soundness (`design/protocol.html`, "Witness-extended Emulation")

**Statement.** For the interactive argument of 2.1 with the inner-product commitment,
there is an extractor `E` such that for every algebraic prover `P_alg` making at most `q`
queries to its (state-restoration) oracle there is an adversary `A` against the
discrete-log-relation problem with, for every unbounded distinguisher `D`,

```
Adv^{sr-wee}(P_alg, D, E)  ≤  q·ε + Adv^{dl-rel}_{G, n+2}(A),      ε ≤ n_g·(n − 1)/|Ch|
```

**Notions.** *State-restoration soundness* (prover may rewind the verifier to any earlier
partial transcript and get a fresh challenge), *state-restoration witness-extended
emulation* (real game versus an ideal game in which an extractor answers the oracle and
must output a witness whenever the final transcript accepts), in the *algebraic group
model* (each group element comes with its representation over the elements seen so far).

**Proof method.** Invoke Theorem 1 of Ghoshal-Tessaro (ePrint 2020/1351; **[S]**, used
through the book's restatement; the paper itself was not opened): it suffices to give
(i) for every partial transcript `τ'` a set `BadCh(τ') ⊆ Ch` with
`|BadCh(τ')|/|Ch| ≤ ε`, (ii) an extractor function `e` on accepting *extended*
transcripts (transcripts with representations), (iii) a bound `p_fail` on the probability
that `e` fails on an accepting transcript containing no bad challenge. Then the advantage
is at most `q·ε + p_fail`. Here `e` just reads the `a_i(X)` off the representations, and
`p_fail ≤ Adv^{dl-rel}`.

**Bad-challenge sets, as the book counts them** (all over `|Ch|`):

| Challenge | Count | Reason |
|---|---|---|
| IPA round `u_r` | `2^{r−1}·8`, at most `4n` over all | agreement of degree-4 polynomials |
| `z`, `ξ` | 1 each | linear relation |
| `x_4` | `n_q + 1` | separate `q'` and the `q_i` at `x_3` |
| `x_3` | `n − 1` | `q'(X)` versus the rational expression |
| `x_2` | `n_q` | separate the `f_i` |
| `x_1` | `n_a + 1` | separate the `a_i`, `h'`, `r` inside each `q_i` |
| `x` | `(n_g − 1)(n − 1)` | `h(X)` versus `g'(X)/t(X)` |
| each `c_i` | `n_g(n − 1)` | "`g(X, C_0, ..)` vanishes on `D` in all indeterminates" |

**What this proof does not contain** (important for the plan):

1. It stops at "the combined polynomial `g` vanishes on `D`". The reduction from *that*
   to "copy constraints hold" and "lookups hold" (the permutation lemma, the lookup
   lemma, the `y`-combination lemma) is not in the book. The per-`c_i` count
   `n_g(n−1)` is a generic Schwartz-Zippel placeholder, not the count for `β,γ`, `θ` or
   `y`.
2. The last step ("`g` vanishes over `D` at all points" by treating each `a_i` as a
   polynomial in the earlier challenge variables) is one paragraph and is the weakest
   part: an adversary's `a_i` is an arbitrary function of the earlier challenges, not a
   polynomial in them. For the formalisation, replace it by the round-by-round argument
   of section 6 with one explicit lemma per argument.
3. It is for the IPA instantiation; for KZG the `u_r, z, ξ` rows are replaced by the KZG
   extraction error (the KZG layer of the plan).
4. Degrees: the IPA binds degree `< n`. With KZG nothing binds the degree to `n`
   (side condition S2), so `n − 1` in the table becomes `D_srs`.

### 2.6 Published security analyses of halo2 / UltraPlonk-style systems with blinding rows

| Item | URL | What it gives | Status |
|---|---|---|---|
| halo2 book, protocol page | https://zcash.github.io/halo2/design/protocol.html | The only "official" halo2 security statement (2.5) | [V] |
| Sefranek thesis / "How (Not) to Simulate PLONK" (ePrint 2024/848) | thesis URL in 1.0; https://eprint.iacr.org/2024/848 | Modular AGM proof of vanilla PLONK, explicit bound, zero-knowledge with blinding by multiples of `Z_H` (not blinding rows) | thesis [V]; ePrint version not opened |
| ZKProof Plonkish working group: relation spec + Lean 4 definitions | https://github.com/zkpstandard/wg-plonkish (`src/relation.md`, `ZKProof/Plonkish/Defs.lean`, `ZKProof/Relations.lean`) | A *relation* (not a proof system): fixed, copy, custom, lookup constraints on a witness matrix; `AbstractCircuit`, `R_parts` in Lean 4 over Mathlib; `Refinement`/`Sound`/`KnowledgeSound` between relations. No blinding rows, no challenges, no rotations in the abstract relation (rotations appear in the "concrete relation" of `src/optimizations.md`). Marked by its README as under development | [V] |
| `delta-lean` (Lean 4) | https://github.com/StrahnIo/delta-lean | README claims `halo2_knowledgeSound`: halo2's verifier is knowledge sound **at the PIOP level** for a relation `Halo2Rel` (gates vanish on the whole domain, copy cycles equal on usable rows, lookup inputs on usable rows are table tuples) with `halo2Error = (N−1+D_E)/|F| + (u(K−1)+4u)/|F| + 3Wu/|F|`, `D_E = max(D(n−1), n + d·n)`; chunked permutation; Plookup-style (permuted columns) lookup, *not* LogUp; commitments, Fiat-Shamir and IPA assumed, not proved; no `sorry` per its README; Mathlib only (no ArkLib). **README read only; nothing was checked or built.** One commit, no stars: treat as a lead, not as an authority | README [V], claims unverified |
| "Halo Infinite" (Boneh, Drake, Fisch, Gabizon, ePrint 2020/1536) | https://eprint.iacr.org/2020/1536 | [M]: PCD from additive polynomial commitments; proves properties of PLONK-style PIOPs compiled with homomorphic PCS (linear combination schemes); no treatment of blinding rows or of halo2's concrete arithmetisation | not opened |
| Plonky2 draft, section 3.4 | https://github.com/0xPolygonZero/plonky2/blob/main/plonky2/plonky2.pdf | Permutation `n/|F|`, combination `l/|F|`, partial-product chunking (section 3.3), parallel repetition; footnote 3 says the Fiat-Shamir (state-restoration) analysis is *not* done | [V] |

I found **no peer-reviewed proof** of halo2's full protocol with blinding rows, chunked
permutation and lookups; and none at all for the LogUp-with-selector variant or the trash
argument of the fork at hand. The plan must therefore treat the per-argument lemmas of
this report ([D] items) as *new statements to be proved*, not as citations.

---

## 3. LogUp

### 3.0 Sources

| Source | URL | Status |
|---|---|---|
| Haböck, *Multivariate lookups based on logarithmic derivatives* (ePrint 2022/1530) | https://eprint.iacr.org/2022/1530 | **not opened**; statement of Lemma 5 confirmed only through a search-result snippet and through the ArkLib pull request below |
| Papini, Haböck, *Improving logarithmic derivative lookups using GKR* (2023/1284) | https://eprint.iacr.org/2023/1284 | not opened; [M] |
| Eagen, Haböck, *Bypassing the characteristic bound in logUp* (2024/2067) | https://eprint.iacr.org/2024/2067 | not opened; title/abstract via search snippet [S] |
| L. Soukhanov, *Logup\**, May 2025 (author's copy) | https://levs57.github.io/logup_.pdf | **[V]** (introduction restates plain LogUp with its hypothesis and error) |
| midnight-zk, module documentation of `proofs/src/plonk/logup.rs` | https://github.com/midnightntwrk/midnight-zk/blob/main/proofs/src/plonk/logup.rs | **[V]**; the doc comment on upstream `main` is identical to the local copy |
| Plonky3 `lookup` crate, `lookup/src/logup.rs` | https://github.com/Plonky3/Plonky3/blob/main/lookup/src/logup.rs | **[V]** (module docs only) |
| ArkLib PR 503 "feat(LogUp)" (closed, superseded by PRs 1334 and 1341) | https://github.com/Verified-zkEVM/ArkLib/pull/503 | **[V]** page only |
| ZK Hack V puzzle write-up (characteristic attack) | https://gist.github.com/lopeetall/2446dee95d42e02371b73ba2380bfda0 | **[V]** |

### 3.1 The set-inclusion lemma via logarithmic derivatives

**[S]/[M] Haböck 2022/1530.** Lemma 4 (uniqueness of fractional decompositions; the
numbering is confirmed by the ArkLib PR, which maps its `clearedDecomp_injective` to
"Lemma 4" and `setInclusion_iff_cleared` to "Lemma 5") and **Lemma 5 (Set inclusion)**,
which the search snippet shows beginning "Let F be a field of characteristic p > N, and
suppose that (a_i)^N ..". From memory, the full statement is:

> Let `char F = p > N`, and let `(a_i)_{i<N}`, `(b_i)_{i<N}` be sequences in `F`. Then
> `{a_i} ⊆ {b_i}` as sets **iff** there is a sequence `(m_i)_{i<N}` in `F` with
> `Σ_i 1/(X − a_i) = Σ_i m_i/(X − b_i)` in the function field `F(X)`.

and the multivariate protocol's soundness (Theorem/Section 3, [M]) is: sample `x`; run a
sumcheck over the hypercube for the helper functions; error is at most
(a polynomial-identity term, of the order of `(number of columns + 1)·2^n/|F|`) plus the
sumcheck error. **I could not confirm the exact constant; do not quote it.**

**[V] Independent restatement** (Soukhanov, introduction): arrays `X` (size `n`), `T`
(size `m`) over a field of characteristic `p`; the prover commits to access counts `acc`;
"assume, additionally, that `|X| < p`, so these access counts never overflow"; check
`Σ_i 1/(c − X[i]) = Σ_j acc[j]/(c − T[j])` at a random `c`; "soundness error of this
argument is `(n+m)/|F|`".

**The characteristic condition, and why it is needed** [V, ZK Hack write-up]: in
characteristic `p`, a value looked up exactly `p` times contributes `p/(X − w) = 0`, so
an out-of-table `w` passes. In the write-up's words the fix is "easy if `p` is large".
[S] Eagen-Haböck 2024/2067 exists precisely because small-field systems can exceed the
bound. For BLS12-381's scalar field (`p ≈ 2^255`) the condition `(number of looked-up
values) < p` is trivially true for any feasible circuit, **but it is a hypothesis of the
lemma and must appear in the Lean statement** (it is what turns "the count is 0 in `F`"
into "the count is 0 in `ℕ`").

**Formalisation precedent** [V, PR page]: ArkLib's LogUp work is *multivariate*
(hypercube, sumcheck); the PR states Lemma 4 "at ring level over `F[X]` rather than with
`RatFunc`", i.e. as an identity between cleared numerators. That is the right shape for
the univariate case too: avoid `RatFunc`, state the identity multiplied through by the
common denominator.

### 3.2 The univariate running-sum variant, as documented upstream

[V] midnight-zk `logup.rs` module docs ("LogUp Lookup Argument with Selector"):

* "selector-extended variant", "adapted for univariate polynomials", "replacing
  sum-check with a running sum accumulator";
* core relation `Σ_j 1/(f_j + β) = Σ_i m_i/(t_i + β)`; soundness claim (qualitative): if
  some `f_j ∉ T` then for every `{m_i}` the two sides differ "w.o.p" over `β`; "follows
  from partial fraction decomposition";
* multiplicities are *normalised*: if a value is looked up `k` times and appears `t`
  times in the table, each occurrence carries `k/t` ("the table may contain duplicates
  because it is padded to the domain size"). So `m` is a vector of **field elements, not
  counts**; the lemma must not assume `m_i ∈ ℕ`;
* selector: applied to the input side only, balance
  `Σ_i s(x_i)·h(x_i) = Σ_i m(x_i)/(t(x_i) + β)`;
* helper `h = Σ_j 1/(f_j + β)` enforced by
  `h·Π_j(f_j + β) = Σ_j Π_{k≠j}(f_k + β)`; accumulator
  `(Z(ωX) − Z(X) − s·h)·(t + β) + m = 0`; boundary `Z(1) = 0` and return to zero at the
  last relevant row; width compression by `θ`; parallel lookups split into chunks, one
  helper `h_i` per chunk, with `s`, `t`, `m`, `Z` shared:
  `(Z(ωX) − Z(X) − s·Σ_i h_i)·(t + β) + m = 0`.

As implemented (local `proofs/src/plonk/logup.rs`, `Evaluated::expressions`): the three
identity families fed to the vanishing argument are

```
(B)   (l_0 + l_last)·Z = 0                                             [all rows]
(H_a) h_a·Π_{c∈chunk a}(f_c + β) − Σ_{c∈chunk a} Π_{c'≠c}(f_{c'} + β) = 0   [all rows, NOT gated by l_active]
(A)   l_active·( (Z(ωX) − Z − s·Σ_a h_a)·(t + β) + m ) = 0
```

with `f_c = Σ_w θ^{W−1−w} e_{c,w}` and `t = Σ_w θ^{W−1−w} τ_w`. Order of transcript
events in the local verifier: advice, then `θ`, then `[m]`, then `β, γ`, then
`[h_a], [Z]` (and permutation products), then the trash challenge. Upstream `main` has
since moved `[m]` *before* `θ` (CHANGELOG, PR 543), which only strengthens the binding.

**Verifier-side detail to check in the Lean port.** The Rust verifier evaluates the
right-hand side of `(H_a)` as `Σ_c product·(f_c + β)^{−1}` and calls
`invert().unwrap()`: if some `f_c(x) + β = 0` at the evaluation point it *panics*
(rejects). A port that uses the total inverse (`0⁻¹ = 0`) would instead compute
`h·0 − 0 = 0`, i.e. accept `(H_a)` unconditionally at such `x`. Either behaviour is fine
for soundness **provided those `x` are counted as bad challenges** (at most
`K·D_srs` values, the zeros of `Π_c(f_c(X) + β)`), or provided `Reference` rejects.
The spec must say which. (Same remark for `den.invert().unwrap()` in the multi-open.)

### 3.3 [D] The exact lemma the running-sum protocol with a selector needs

Notation: usable rows `U = {0..u−1}`; `K` = total number of parallel lookups of the
argument (over all chunks); `s_j, t_j, m_j, f_{c,j}, h_{a,j}, Z_j` the values at row `j`
of the selector, compressed table, multiplicity, compressed inputs, helpers, accumulator.

**Lemma L1 (algebraic core; pure algebra, no probability).** Let `F` be a field of
characteristic `p` (`p = 0` allowed). Let `(a_k)_{k∈I}` and `(b_j)_{j∈J}` be finite
families in `F` and `(m_j)_{j∈J}` in `F`, with `|I| < p` if `p > 0`. If

```
Σ_{k∈I} Π_{k'≠k}(X + a_{k'}) · Π_j (X + b_j)  =  Σ_{j∈J} m_j · Π_k (X + a_k) · Π_{j'≠j}(X + b_{j'})     in F[X]
```

(the cleared form of `Σ_k 1/(X + a_k) = Σ_j m_j/(X + b_j)`), then every `a_k` equals some
`b_j`. Proof: suppose `a := a_{k0} ∉ {b_j}`; let `μ ≥ 1` be the number of `k` with
`a_k = a`. Divide both sides by `(X + a)^{μ−1}` (exact) and evaluate at `X = −a`: the
right side vanishes (it keeps a factor `X + a`), the left side equals
`μ·Π_{a_k ≠ a}(a_k − a)·Π_j(b_j − a)`, which is non-zero because `0 < μ ≤ |I| < p`.
Contradiction.
This is Haböck's Lemma 5 in the only direction soundness uses, with `m_j` arbitrary
field elements, and without requiring `|I| = |J|`.

**Lemma L2 (running sum, pure algebra).** Fix `β` with `β ≠ −f_{c,j}` and `β ≠ −t_j`
for all `c` and all `j ∈ U`. If `(B)`, `(H_a)` and `(A)` hold on `H`, then

```
Σ_{j∈U} s_j·Σ_c 1/(f_{c,j} + β)  =  Σ_{j∈U} m_j/(t_j + β).
```

Proof: `(H_a)` and non-vanishing denominators give `h_{a,j} = Σ_{c∈a} 1/(f_{c,j}+β)`;
`(A)` on `j ∈ U` gives `Z_{j+1} − Z_j = s_j Σ_a h_{a,j} − m_j/(t_j+β)`; `(B)` gives
`Z_0 = Z_u = 0`; sum over `U`. (Unlike the grand product, a sum telescopes with no
case analysis.)

**Lemma L3 (one lookup argument, counting).** Assume: (i) `s_j ∈ {0,1}` for `j ∈ U`
(a predicate on the verifying key: the selector column is boolean on usable rows);
(ii) `K·u < p`; (iii) `s, t, f, m` are fixed before `β` is drawn. If some selected
input is not in the table, i.e. `∃ j ∈ U, c: s_j = 1 ∧ f_{c,j} ∉ {t_{j'} : j' ∈ U}`,
then the number of `β ∈ C` for which `h_a, Z` satisfying `(B),(H_a),(A)` exist is at most

```
|Bad_β| ≤ (K+1)·u  +  (K+1)·u − 1  =  2(K+1)u − 1.
```

Proof: the first `(K+1)u` are the excluded poles of L2. Off the poles, L2 says `β` is a
root of the cleared numerator `P(X)` of
`Σ_{j: s_j=1} Σ_c 1/(X + f_{c,j}) − Σ_j m_j/(X + t_j)`, of degree `≤ (K+1)u − 1`; by L1
(with `I` the selected lookups, `|I| ≤ Ku < p`) `P ≠ 0`.
Tightening: counting poles and roots over *distinct* values gives the same shape with
`u` replaced by the number of distinct values; `(K+1)u` total is what [V] Soukhanov's
"`(n+m)/|F|`" corresponds to (`n = Ku` inputs, `m = u` table rows) when the poles are
not counted separately. With the poles: **LogUp round error `≤ 2(K+1)u/|C|` per
argument.**

*What is concluded, precisely.* "Every selected compressed input value on a usable row
equals the compressed table value of **some usable row**." The table is the set of
compressed rows `{t_j : j < u}`, *including padding rows* and whatever the fixed table
column holds there (see P11 in section 7: the Plonky2 advisory on a zero-padded table
that silently contains the all-zero tuple). The predicate on the verifying key must name
this set exactly.

**Lemma L4 (width compression by `θ`).** Let the uncompressed input tuples be
`e_{c,j} ∈ F^W` and table tuples `τ_j ∈ F^W`, all fixed before `θ` is drawn. If some
selected input tuple `e*` is not among the table tuples `{τ_j : j ∈ U}`, then the number
of `θ ∈ C` such that `compress_θ(e*) ∈ {compress_θ(τ_j) : j ∈ U}` is at most
`(W − 1)·u` (for each distinct table tuple, the non-zero polynomial
`Σ_w θ^{W−1−w}(e*_w − τ_{j,w})` has at most `W−1` roots). Only the single witness `e*`
needs to survive, so the count is linear in `u`, **not** `K·u²`.
Hypothesis to carry: (iv) every input and table expression depends only on columns
committed before `θ` (advice of any phase, fixed, instance) and on challenges drawn
before `θ`.

**Round structure for LogUp:** `θ` round: `≤ (W_max − 1)·u/|C|`; `β` round (shared with
the permutation argument's `β`, see 8.1): `≤ 2(K+1)u/|C|`.

**Side conditions that are specific to this variant** (each becomes a hypothesis or a
key predicate): booleanity of the selector on usable rows (i); `K·u < char F` (ii);
the table is the usable-row slice of the table expression; `(H_a)` is ungated, so it also
constrains blinding rows (harmless for soundness; relevant only to the prover);
multiplicities are unconstrained field elements (no range check is needed, by L1);
`[m]` is committed before `β` (iii); the same `β` is reused by the permutation argument
(fine: a union bound over the two bad sets).

### 3.4 Other univariate running-sum LogUps "used in practice" (statement level only)

* **Plonky3** [V, `lookup/src/logup.rs` docs]: per AIR one fraction column per lookup
  and one shared accumulator: "fraction pin" `U_c·f_c − V_c = 0`, `acc[0] = 0`,
  `acc[i+1] = acc[i] + Σ_c f_c[i]`, and a final constraint against a **prover-supplied
  `terminal`** value "committed once per AIR"; tuples combined with powers of a second
  challenge; multiplicities "may be negative". Its "exclusive flags" gadget carries the
  comment that it is "correct only when the flags are boolean" and sum to at most one,
  and that "the AIR must enforce that": the same kind of side condition as (i).
  Difference from the system at hand: Plonky3's sum is closed across tables through
  claimed terminals (which must be bound into the transcript, P10), whereas here each
  argument closes on itself with `Z(ω^u) = 0`, so there is no claimed sum to bind.
* **LogUp-GKR (2023/1284)** [M], statement only: the fractional sum
  `Σ p_i/q_i` is computed by a layered circuit of fraction additions
  `(a_0,b_0),(a_1,b_1) ↦ (a_0 b_1 + a_1 b_0, b_0 b_1)` proved with GKR, with no helper
  columns committed; soundness reduces to GKR/sumcheck soundness plus the same Lemma 5.
  Not used by the system at hand.
* **cq** (ePrint 2022/1763) [S via https://georgwiese.github.io/crypto-summaries/Concepts/Protocols/Lookup-Arguments/LogUp--and--cq]:
  univariate LogUp with KZG where `h_A·(f_A + β) = 1`, `h_B·(f_B + β) = m` on `H` and
  `Σ h_A = Σ h_B` by a univariate sumcheck. Not the running-sum form.

---

## 4. The "trash" argument of midnight-zk

### 4.1 What upstream says (everything found)

| Where | Text (short quotes) | Status |
|---|---|---|
| `proofs/README.md`, feature list | "Additive selector support": "Enabled additive selectors (via the `trash` argument), allowing selectors that do not increase the degree of the proof system." | [V] https://github.com/midnightntwrk/midnight-zk/blob/main/proofs/README.md |
| `proofs/CHANGELOG.md` | "Introduce trash arguments for additive selectors" (PR 59); "Cost model properly accounts for PIs and fix trash argument" (PR 154); later: the trash challenge is squeezed "right after `gamma`, before the permutation and lookup commitments" (PR 513); trash polynomials committed as one group (PR 513); "the trash polynomial of an argument is computed in one pass" (PR 639) | [V] https://github.com/midnightntwrk/midnight-zk/blob/main/proofs/CHANGELOG.md |
| `Constraints::with_additive_selector` doc, `proofs/src/plonk/circuit.rs` | "The selector is involved additively (via a trash::argument) and thus, it does not increase the constraints degree. The enforced constraint will have the form `(sum_i r^i constraints[i]) - (1 - selector) * trash`, where `r` is a Fiat-Shamir challenge and `trash` is an unrestricted column." | [V] https://github.com/midnightntwrk/midnight-zk/blob/main/proofs/src/plonk/circuit.rs |
| `ConstraintSystem.trashcans` comment (local copy, same file) | each trash argument has "a selector and a sequence of expressions that will all be enforced to be zero when the selector is enabled", "via an argument that involves the selector additively (instead of multiplicatively) with the help of an extra so-called trash column" | [V] local; same file upstream |
| `trash::Argument::required_degree` | `max(2, max degree of the constraints)`, comment "2 comes from (1 - q) * trash" | [V] https://github.com/midnightntwrk/midnight-zk/blob/main/proofs/src/plonk/trash.rs |
| `blinding_factors` comment (local `circuit.rs`) | "Each trash argument gives away 1 evaluation of a linear combination of some witness polynomials (the evaluation of the trash column)", hence one more blinding row per trashcan | [V] local |
| PR 59 "Trash arguments and additive selectors" (merged 13 Aug 2025) and PR 154 | **no description** ("No description provided"); review comments are approvals with no discussion of soundness | [V] https://github.com/midnightntwrk/midnight-zk/pull/59 , https://github.com/midnightntwrk/midnight-zk/pull/154 |

There is **no prose specification, no soundness claim and no error bound** for the trash
argument anywhere upstream that I could find. What PR 154 fixed in the trash argument is
not described on the PR page (commit title "Fix trash argument" only). I did not find a
paper introducing the technique under this name.

### 4.2 Intended semantics (reconstructed from the code, [D])

For one trash argument with selector expression `q` (a fixed "simple selector" column),
constraint expressions `c_0..c_{m−1}` (over advice/fixed/instance columns with rotations
and, in the pinned version, phase challenges), trash challenge `r` and committed trash
polynomial `τ`:

```
(T)   Σ_{i<m} r^{m−1−i}·c_i(X)  −  (1 − q(X))·τ(X)  =  0        on all of H  (not gated by l_active)
```

(Horner fold: the first expression gets the highest power.) Honest prover: commits to
`τ := Σ r^{m−1−i} c_i` on every row; then `(T)` reads `q·τ = 0`, true because the `c_i`
vanish where `q = 1` and `τ` absorbs whatever they are where `q = 0`. Hence "trash": the
column holds the garbage values of the disabled constraints. Purpose: a multiplicative
selector `q·c_i` costs one degree; `(T)` has degree `max(2, deg c_i)`.

**Lemma T (soundness of one trash argument).** Assume the values of `q` and of all
`c_i` on `H` are fixed before `r` is drawn (i.e. `r` is squeezed after every column and
challenge the `c_i` mention). If there is a row `j` with `q_j = 1` and some
`c_i(row j) ≠ 0`, then the set of `r ∈ C` for which *some* `τ` satisfies `(T)` on `H` has
at most `m − 1` elements. Proof: at row `j`, `(T)` reads `Σ r^{m−1−i} c_i(j) = 0·τ_j`,
a non-zero polynomial in `r` of degree `≤ m−1`; one violated row suffices, so there is no
factor `n`.
Conversely (for verifier-side completeness / "no vacuity"): rows with `q_j ≠ 1` impose
nothing (`τ_j := (Σ r^{..} c_i(j))/(1 − q_j)`).

**Relation conjunct:** `∀ j ∈ [0,n), q_j = 1 → ∀ i, c_i(row j) = 0`. Note the quantifier
is over **all** rows including blinding rows (the identity is ungated); since selectors
are zero on blinding rows this is the same as "on usable rows" *given* the key predicate
"`q` vanishes outside the usable rows". Note also that only the value `1` enables the
constraints: with a non-boolean `q_j`, an additive selector enforces nothing at row `j`,
whereas a multiplicative selector would enforce the constraint whenever `q_j ≠ 0`. A
circuit predicate "`q` is boolean" is therefore needed to identify the two semantics.

**Round:** `r` (the trash challenge) with error `(m_max − 1)/|C|`, `m_max` the largest
number of constraints in one trashcan. Ordering requirement, satisfied by both the pinned
version (trash challenge after the permutation/lookup commitments) and upstream `main`
(right after `γ`): `r` comes after all advice commitments and all phase challenges, and
`[τ]` comes after `r` and before `y`.

**Zero-knowledge remark (out of scope, noted for completeness).** `τ(x)` is revealed and
is a linear combination of witness values; upstream compensates with one extra blinding
row per trashcan.

---

## 5. Multi-phase challenges: constraints that read transcript challenges

### 5.0 Sources

| Source | URL | Status |
|---|---|---|
| halo2 book, "Protocol Description" (the relation, steps 1-2, last paragraph of the proof) | https://zcash.github.io/halo2/design/protocol.html | **[V]** |
| PSE halo2 book, "Experimental features", section on multi-phase | https://github.com/privacy-scaling-explorations/halo2/blob/main/book/src/user/experimental-features.md | **[V]** |
| A. Gabizon, "From AIRs to RAPs" (note) | https://hackmd.io/@aztec-network/plonk-arithmetiization-air | **[V]** |
| Attema, Fehr, Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive Proofs* (J. Cryptology 2023, extended version) | https://ir.cwi.nl/pub/33324/33324.pdf | **[V]** (Definitions 4, 6, 7; equation (1); Theorems 2, 3, 4) |
| Bünz, Chen, *ProtoStar* (ePrint 2023/620) | https://eprint.iacr.org/2023/620 | **not opened**; [M], plus a search-engine summary [S] |
| Trail of Bits, "A deep dive into Axiom's Halo2 circuits" (30 May 2025) | https://blog.trailofbits.com/2025/05/30/a-deep-dive-into-axioms-halo2-circuits/ | search snippet only [S] |

### 5.1 What the sources say

**halo2 book [V].** The relation that the book's security theorem is about is *already*
multi-phase. In my notation: the statement is a polynomial
`g(X, C_0..C_{n_a−1}, a_0, .., a_{n_a−1})`; the witness is a list of **strategies**
`a_i(X, C_0, .., C_{i−1}, a_0, .., a_{i−1})`, "multivariate polynomials" of degree `n−1`
in `X`; `g` has degree at most `n_g(n−1)` "in any indeterminates"; the relation holds
when `g(ω^i, ...) = 0` for all `i`, **as a polynomial in the `C_j`**. The protocol's
step 1 has `n_a` rounds: the prover commits `a'_j(X) := a_j(X, c_0..c_{j−1}, ...)`, the
verifier answers `c_j`. The last paragraph of the proof lifts "`g'` (challenges
substituted) vanishes on `D`" to "`g(X, C_0, ..)` vanishes on `D`" by one
Schwartz-Zippel step per challenge with bad fraction `n_g(n−1)/|Ch|`, using that each
`a_i(X, C_0..C_{i−1})` "is determined prior to the choice of" `c_i`.

*Two remarks on that formulation* [D]:
1. It folds the system's own permutation and lookup advice (grand products, permuted
   columns) into the `a_i`, so the theorem says nothing about copy constraints or
   lookups as such; one still has to prove "strategy exists ⇒ copy constraints hold".
2. The witness strategies are required to be **polynomials of bounded degree in the
   challenges**. The advice that real arguments commit after a challenge is a *rational*
   function of it (a grand product's partial products, a LogUp helper `1/(f+β)`), so the
   book's relation does not literally cover even its own permutation argument, and the
   extractor (which reads one accepting transcript) outputs evaluations of the
   strategies at the drawn challenges, not the strategies. A formal statement should not
   copy this shape.

**PSE halo2 [V].** The challenge API (`advice_column_in`, `challenge_usable_after`, up to
three phases, `Expression::Challenge` "as a pseudo-random constant") is documented as an
*experimental feature* "for use cases that build PIOP sub-routine themselves". The page
gives **no soundness statement and no design rule**; soundness of a gadget built on it is
the circuit author's obligation.

**RAP [V].** Gabizon's note defines AIR, PAIR (preprocessed) and RAP (randomised AIR
with preprocessing): the prover fills some columns, receives verifier randomness, fills
further columns, and constraints may read the randomness. It defines the object; it does
**not** state a knowledge-soundness theorem for a generic RAP.

**ProtoStar [M]/[S].** ProtoStar works with *special-sound protocols* whose verifier is
algebraic (degree-`d` equations in the prover messages and challenges). Lookup (a
LogUp-style argument), permutation and high-degree-gate checks are each given as a
multi-round special-sound protocol *for a challenge-free relation*, and composed; the
non-interactive knowledge soundness is then obtained from special soundness by the
Fiat-Shamir theorem for special-sound protocols. The search summary confirms the shape
("its Lemma 1 cites the Fiat-Shamir result for special-sound protocols"); **lemma numbers
are unverified**.

**The Fiat-Shamir theorem ProtoStar relies on [V]** (Attema-Fehr-Klooß):
* Definition 7: a `(2μ+1)`-move public-coin protocol is `(k_1..k_μ)`-out-of-`(N_1..N_μ)`
  special-sound if a witness can be computed from any `(k_1..k_μ)`-tree of accepting
  transcripts (Definition 6: every node at depth `i` has `k_i` children with pairwise
  distinct challenges).
* Equation (1): the interactive knowledge error is
  `Er(k; N) = 1 − Π_i (1 − (k_i − 1)/N_i)` (so `≤ Σ_i (k_i−1)/N_i`).
* Theorems 2/3 (static) and 4 (adaptive): the Fiat-Shamir transform is knowledge sound
  with knowledge error `(Q+1)·Er(k; N)` for a `Q`-query prover; the loss is linear in
  `Q` and independent of the number of rounds. The extractor rewinds (expected
  `K + Q(K−1)` runs, `K = Π k_i`; their Lemma 4 and the theorems' proofs).

The "bad challenges per round" count of sections 1-4 and the special-soundness arity are
the same number: a round whose bad set has at most `b_i` elements is `(b_i + 1)`-special
sound in that round. So **`Σ_i b_i/|C|`** is the interactive error under either
formalism, and the NI loss is `(Q+1)×` (AFK, rewinding extractor) or `(t+k)×` on the
*maximum* round error (Chiesa-Yogev, straight-line extractor, section 6). With an AGM
extractor that reads polynomials off the group representations, the straight-line route
is the natural one; AFK is the fallback if a tree extractor is ever needed.

### 5.2 The right relation [D]

The literature gives two patterns and no third:

* **Pattern A (challenge-free target).** For a *specific* sub-protocol, prove a lemma
  "if the phase-0 data violate property `Φ`, then at most `B` challenges admit later
  advice satisfying the challenge-reading constraints". The relation is `Φ`, with no
  challenge in it. This is what sections 2.3, 3.3 and 4.2 do for permutation, LogUp and
  trash, and what ProtoStar does.
* **Pattern B (strategy / game relation).** For *arbitrary* user gates reading user
  challenges there is no challenge-free `Φ` in general; the meaning of the circuit *is* a
  game. halo2's book takes this route (polynomial strategies).

For "general, plus plain corollary" the statement can be layered as follows.

**Setting.** Phases `0..P−1`; `adv_i` the advice columns of phase `i` (values on the `n`
rows); `c_i ∈ C` the user challenge(s) drawn after phase `i−1`'s commitments, usable by
phase `≥ i` (`c = (c_1..c_{P−1})`). Let
`Sat(circ, inst, adv_0..adv_{P−1}, c)` be the *challenge-explicit* satisfaction predicate:
all gates (reading `c`), copy constraints, lookups and trash-selected constraints hold on
the usable rows. `Sat` is a decidable predicate with no probability in it.

**(G1) Transcript-bound statement; no hypothesis on the user gates.** From an accepting
proof the extractor outputs `adv` such that

```
Sat(circ, inst, adv, c(π))   ∧   ∀ i, the commitments of phase i in π commit to adv_i
```

where `c(π)` are the challenges the verifier derives from `π` (each `c_i` is a hash of a
prefix of `π` that contains the phase-`<i` commitments). This is a relation *relative to
the random oracle* (the challenges are part of the statement, tied to the commitments).
It is the strongest thing provable without knowing what the user gadget is for, and it
is exactly what a gadget author needs as input to their own Pattern-A lemma.

**(G2) Threshold-game statement; one extra bad-set bound per user phase.** Define
"alive" backwards: `Alive_P(adv_0..adv_{P−1}, c) := Sat(..)`, and

```
Alive_i(adv_0..adv_{i−1}, c_1..c_{i−1})  :=  ∃ adv_i,  B_i < #{ c_{i+1} ∈ C : Alive_{i+1}(adv_0..adv_i, c_1..c_{i+1}) }
```

(with the convention that the last phase has no following user challenge). The relation
is `R_game := {(inst; adv_0) : Alive_0 ...}`, parameterised by the thresholds `B_i`; each
user phase contributes one round with error `B_i/|C|` to the table of section 8.1. This
is round-by-round soundness specialised to the user phases: the state function is
"`Alive_i` of the committed prefix". A gadget author then proves, once,
`Alive ⇒ Φ(adv_0)` for their `Φ` (their Pattern-A lemma is precisely "`¬Φ` ⇒ at most
`B_i` good challenges").

**(G3) Plain corollary.** If no gate, lookup expression or trash expression mentions a
user challenge (a syntactic predicate on the circuit), then `Sat` does not depend on `c`,
all `B_i` can be taken `0`, phases merge, and the relation is the NP relation
`{(inst; adv) : Sat(circ, inst, adv)}`.

Why not the halo2-book relation: remark 2 of 5.1. Why (G1) is not vacuous: the phase-`<i`
advice is in the witness *and* is tied to the commitments that were hashed to obtain
`c_i`; a prover cannot pick `adv_{<i}` after seeing `c_i` without breaking binding
(AGM/KZG layer).

**Ordering hypotheses that every multi-phase statement must carry** (they are what make
"determined prior to the choice of `c`" true; each is checkable on the verifier's
transcript schedule):

| Challenge | must be squeezed after the commitments to | and before |
|---|---|---|
| user `c_i` | all advice of phases `< i`; the instance (or its commitment) and the key digest | advice of phase `≥ i` |
| `θ` | all advice (all phases); all user challenges | lookup multiplicities (pinned version) / anything depending on `θ` |
| `β, γ` | all advice, the multiplicities `[m]` | permutation products, lookup helpers and accumulators |
| trash `r` | all advice, all user challenges | the trash polynomials `[τ]` |
| `y` | everything above, including `[τ]`, `[Z]`, `[h_a]` | the quotient limbs |
| `x` | the quotient limbs | all evaluations |
| `x_1, x_2` | all evaluations | `[f]` |
| `x_3` | `[f]` | the evaluations of the `q_i` at `x_3` |
| `x_4` | those evaluations | the final opening proof (which is hashed by nothing; see P2) |

Checked against the pinned `proofs/src/plonk/verifier.rs` and `poly/kzg/mod.rs`: the
schedule satisfies every row. (Upstream `main` has since moved `[m]` before `θ` and the
trash challenge to right after `γ`, per its CHANGELOG, PRs 543 and 513; both orders
satisfy the table.)

**A pitfall specific to user challenges** [S, Trail of Bits snippet]: in multi-phase
circuits "proper constraining requires multiple API calls" and a phase-1 value that is
assigned but not constrained is a classic under-constraint. That is a property of the
*circuit*, outside a verifier theorem, but it is why (G1)/(G2) are phrased over `Sat` of
the circuit as the key describes it and promise nothing about what the circuit "means".

---

## 6. Concrete-security accounting, round by round

### 6.0 Sources

| Source | URL | Status |
|---|---|---|
| Chiesa, Yogev, *Building Cryptographic Proofs from Hash Functions* (book), chapters 13-16, 23, 31 | https://snargsbook.org (PDF: https://github.com/hash-based-snargs-book/hash-based-snargs-book ) | **[V]** |
| Attema, Fehr, Klooß (as in 5.0) | https://ir.cwi.nl/pub/33324/33324.pdf | **[V]** |
| Ghoshal, Tessaro, *Tight state-restoration soundness in the AGM* (ePrint 2020/1351), Theorem 1 | https://eprint.iacr.org/2020/1351 | not opened; **[S]** through the halo2 book's use of it |
| Block, Garreta, Katz, Thaler, Tiwari, Zając, *Fiat-Shamir security of FRI and related SNARKs* (ePrint 2023/1071) | https://eprint.iacr.org/2023/1071 | **not opened**; abstract-level [S] (Springer page, Nethermind blog part 1) |
| Plonky2 draft paper, section 3.4 and footnote 3 | https://github.com/0xPolygonZero/plonky2/blob/main/plonky2/plonky2.pdf | **[V]** |

### 6.1 Round-by-round soundness (Chiesa-Yogev, chapter 31) [V]

* **Definition 31.1.1 (state function).** A deterministic function `RBRState` of the
  instance and a partial transcript, with values in `{0,1}`, such that (i) for an
  instance not in the language the empty transcript has state 0; (ii) a prover message
  cannot move the state from 0 to 1; (iii) a complete transcript in state 0 is rejected.
* **Definition 31.1.2.** Round-by-round soundness errors `(ε_i)_{i∈[k]}`: for every
  transcript prefix in state 0 followed by any prover message, the probability over the
  `i`-th verifier message that the state becomes 1 is at most `ε_i`. In the setting of
  this report: **`ε_i = |Bad_i| / |C_i|`** with `Bad_i` the set of challenges that flip
  the state.
* **Claim 31.1.3.** Standard soundness error `≤ Σ_i ε_i ≤ k·max_i ε_i`.
* **Definition 31.1.6 (round-by-round knowledge soundness).** There are a state function
  and a polynomial-time extractor that reads **only the prover's messages** such that,
  for each round `i`: conditioned on state 0 before the `i`-th challenge, the probability
  that the state is 1 after it *and* the extractor's output is not a witness is at most
  `κ_i`. **Claim 31.1.7:** knowledge error `≤ Σ_i κ_i`.
* **Theorem 31.2.1.** Round-by-round soundness error `ε_rbr` implies state-restoration
  soundness error `ε_sr(s, n, t) ≤ (t + k)·ε_rbr(n)` for a `t`-move state-restoration
  prover and `k` rounds.
* **Theorem 31.3.1.** Same for knowledge: `κ_sr(s, n, t) ≤ (t + k)·κ_rbr(n)`, with a
  *straight-line* extractor (Construction 31.3.2).

The book states these for IOPs, where prover messages are oracles. For a PIOP compiled
with KZG in the AGM the "prover's messages" that the extractor reads are the polynomials
read off the algebraic representations of the commitments; the transfer is what GT20's
Theorem 1 packages (6.3). I did not find the PIOP+AGM version of Theorem 31.3.1 stated
in the book.

### 6.2 Fiat-Shamir for multi-round public-coin protocols [V]

* **Theorem 14.3.1** (basic transform, one oracle per round, instance and all previous
  messages hashed): adaptive soundness error of the non-interactive argument
  `ε_ARG(λ, n, t) ≤ ε_sr(s, n, t)`; the bound is tight (Lemma 14.2.1 shows the converse
  direction). **Theorem 14.4.1** is the knowledge-soundness analogue.
* **Chapter 15, Construction 15.1.1, the hash-chain variant**: each challenge is derived
  from the previous chaining value and the new prover message only, instead of rehashing
  the whole transcript. **Theorem 15.2.1:** `ε_ARG(λ, n, t) ≤ ε_sr(s, n, t) + t²/2^λ`
  (`λ` = output length of the chaining hash; the extra term is a collision bound on the
  chain). **Theorem 16.1.1:** the knowledge-soundness analogue, same additive `t²/2^λ`.
* **Remark 15.1.2 (single-oracle variant):** deriving all rounds' challenges from *one*
  oracle "incurs ambiguities that demand a different analysis, and incur a larger
  soundness error", because a query may not determine the round it is meant for when
  messages of different rounds have the same format. The remedy is domain separation by
  round, or an encoding from which the round can be read.

*Mapping to the verifier at hand* (from the pinned `proofs/src/transcript/implementors.rs`,
`impl TranscriptHash for Keccak256`): `squeeze` outputs `d := Keccak256(buffer)` and
re-seeds the buffer with the 32-byte `d`; the challenge is `d` read big-endian and
reduced modulo `r`. So `d_i = H(d_{i−1} ‖ bytes absorbed in round i)`: this **is the
hash-chain variant with a single oracle, `λ = 256`, no salt and no round tag**. What a
formal Fiat-Shamir layer therefore owes, beyond citing Theorem 15.2.1/16.1.1 [D]:

1. *Round recoverability* (the content of Remark 15.1.2): a query's round is determined
   by walking the chain back to the initial absorb, which is injective barring a chain
   collision (already paid for by `t²/2^256`) **provided** the first absorb (key digest,
   instance lengths, instance) cannot be confused with a later-round query; state this as
   an encoding lemma.
2. *Injective message encoding per round*: within a round the absorbed bytes are a
   concatenation of fixed-width items whose number is fixed by the key (commitments as
   128-byte uncompressed EIP-2537 words, scalars as 32 bytes); instance lengths are
   absorbed explicitly. The encoding lemma needs: canonical scalar encodings only,
   canonical point encodings only (one byte string per group element, including the
   identity).
3. *Back-to-back squeezes* (`β` then `γ`; `x_1` then `x_2`): `d_γ = H(d_β)` with an empty
   message. Model the pair as **one round with challenge space `C × C`**.
4. *Non-uniform challenges*: `d mod r` with `d` uniform in `[0, 2^256)` is not uniform on
   `F_r`. For the BLS12-381 scalar field `2r < 2^256 < 3r`, so each field element has 2
   or 3 preimages: `Pr[c = a] ≤ 3/2^256 ≈ 1.36/r`. **Every per-round error is
   `|Bad_i|·3/2^256`, not `|Bad_i|/r`.** (The Blake2b path uses 64-byte outputs and
   `from_uniform_bytes`, where the bias is negligible; the Keccak path is the one
   `Reference` ports.)

### 6.3 State-restoration soundness directly in the AGM (GT20) [S]

As used by the halo2 book [V]: to bound the state-restoration witness-extended-emulation
advantage of an `r`-challenge public-coin argument against an *algebraic* prover making
`q` oracle queries, define (i) for each partial extended transcript a set of bad
challenges `BadCh(tr')` with `|BadCh(tr')|/|Ch| ≤ ε`, (ii) an extraction function `e`
that returns a witness from any accepting extended transcript without bad challenges,
except with probability `p_fail`. Then `Adv^{sr-wee} ≤ q·ε + p_fail`, and `p_fail` is
bounded by a discrete-log-relation advantage. This is the same accounting as 6.1 with
`max_i ε_i` multiplied by the number of queries; **GT20's exact statement and its
hypotheses were not checked against the paper.**

### 6.4 Published round-by-round analyses of Plonk-like protocols

* **BGKTTZ 2023/1071** [S, abstract level only]: proves round-by-round (knowledge)
  soundness of FRI and batched FRI and of a class of "δ-correlated" IOPs, and derives
  Fiat-Shamir security for the FRI-based compilations of Plonk-like protocols (Plonky2
  and others). **I could not read the paper, so I report no per-round error of its
  Plonk-like PIOP ("OPlonky"); section and theorem numbers are unverified.** It is about
  FRI compilation, so only its PIOP layer would transfer to a KZG system.
* **Plonky2 draft, section 3.4** [V]: informal: permutation check error `n/|F|` per
  repetition, constraint combination `l/|F|`, repeated in parallel over the 64-bit field;
  footnote 3 says the Fiat-Shamir/state-restoration analysis is left out.
* **Sefranek's thesis** (section 1 above) [V] is the only *verified* source with a fully
  explicit end-to-end constant for Plonk+KZG: `(11n+27)/|F| + Adv^{DLog}`, interactive.
* **halo2 book** [V]: `q·ε + Adv^{dlrel}`, `ε` the largest per-round bad fraction, with
  the per-round counts of section 2.5; IPA rather than KZG.

No published round-by-round table for a system with halo2's blinding rows, chunked
permutation, LogUp-with-selector and trash was found; **section 8.1 is original
accounting.**

### 6.5 Truncated challenges [D], with one open problem

With `truncated-challenges` (a Boolean of `Features` in the Lean port,
`formal/Midfall/Reference/Exec/Features.lean`, on in its fixed "solidity" profile; upstream
`main` now truncates unconditionally, CHANGELOG PR 580) the multi-open uses, from
`proofs/src/poly/kzg/mod.rs` and `utils/arithmetic.rs`:

```
truncate(z)        := the low 16 bytes of the canonical little-endian representation of z   (a 128-bit integer, as a field element)
truncated_powers(z) := (truncate(z^0), truncate(z^1), truncate(z^2), ...)                    -- "powers(base).map(truncate)"
x_3                := truncate(x_3 as squeezed)
coefficients of the x_1-combination := truncated_powers(x_1);   of the x_4-combination := truncated_powers(x_4)
```

`θ, β, γ`, the trash challenge, `y`, `x`, and `x_2` are *not* truncated.

1. **`x_3` is a single truncated challenge.** The challenge set is
   `T := {0, .., 2^128 − 1} ⊂ F`, `|T| = 2^128`, and Schwartz-Zippel over `T` applies
   verbatim: error `(degree)·(max point probability)`, with
   `Pr[x_3 = a] ≤ ⌈r/2^128⌉·3/2^256 ≈ 1.36·2^{-128}`. The degree here is of the order of
   the SRS length `D` (6.6), so this round costs about `D·2^{-128}`: for `D = 2^20`,
   about `2^{-107.6}` per attempt **before** the `(t+k)` Fiat-Shamir factor. This is the
   dominant term of the whole bound and the theorem must show it explicitly.
2. **`truncated_powers` is not a polynomial map.** The combination coefficients are
   `trunc(x_1^j)`, i.e. `x_1^j − 2^128·hi_j(x_1)` for integers `hi_j` that depend on `x_1`
   in a non-algebraic way. The soundness of the random linear combination needs:

   > **(TP)** for every non-zero `e ∈ F^s`:
   > `#{ z ∈ F : Σ_{j<s} trunc(z^j)·e_j = 0 } ≤ B_tp(s)`.

   For `s ≤ 2` this is immediate (`e_0 + trunc(z)·e_1 = 0` fixes `trunc(z)`, so
   `B_tp(2) ≤ ⌈r/2^128⌉`). For `s ≥ 3` **Schwartz-Zippel does not give it**, and the naive
   union over the `2^{127(s−1)}` possible high parts is vacuous. Heuristically
   `(trunc(z), trunc(z²), ..)` is equidistributed and `B_tp(s) ≈ r/2^128`, but I know of
   no proof and found none upstream: `truncate` carries a doc note that half the bits
   "retains sufficient entropy" and a warning that 128 bits "may not be enough entropy
   depending on the application"; `truncated_powers` has no doc comment, and the README
   feature note is one sentence.
   **Decision needed for the spec:** carry (TP) as a named, explicit combinatorial
   hypothesis of the KZG-layer theorem (with `B_tp` a parameter), or model it otherwise;
   it cannot be discharged by the standard lemma. It concerns only the multi-open
   (`x_1`, `x_4`), not the PIOP rounds.
3. Upstream orders the point sets so that "fewer scalars are products of two truncated
   challenges" (CHANGELOG, PR 583) and distinguishes "collapsed" sets (PR 579, 569): the
   accumulator/in-circuit side depends on the *bit-length* of these scalars, so the
   128-bit bound on each coefficient is also a functional (not only a security) property
   that the accumulator theorem will need.

### 6.6 Degrees are bounded by the SRS, not by `n` [D]

KZG with an AGM extractor yields, for every commitment, a polynomial of degree `< D`
where `D` is the number of `G_1` powers *available to the adversary* (the SRS it was
given), not the circuit size `n`. Nothing in the protocol enforces `deg < n`. Hence:

* every "on `H`" argument (sections 2-4) is unaffected: they speak of values on `H`;
* the witness is the restriction to `H` of the extracted advice polynomials, well-defined
  whatever their degree;
* every Schwartz-Zippel count in the evaluation rounds (`x`, `x_3`) must be stated with
  `D`: e.g. the `x`-round bad count is
  `≤ max(d·(D−1), (L−1)(n−1) + n + D − 1)` (`d` = maximal constraint degree counted in
  committed-polynomial factors, `L` = number of quotient limbs), not `d(n−1)`;
* the theorem's SRS hypothesis must say which SRS the adversary holds. If keys for
  several circuit sizes are derived from one SRS by truncation, `D` is the size of the
  *largest published* SRS.

---

## 7. Published implementation pitfalls, and the defensive property each one demands

Legend for "Pinned code": what I saw in the local `proofs/` sources (read-only), as an
indication for the spec author; it is **not** a claim about `Reference.verify`, which I
did not audit.

### P1. Weak Fiat-Shamir: the statement is not hashed

* **References.** Trail of Bits, "The Frozen Heart vulnerability in PlonK" (18 Apr 2022),
  https://blog.trailofbits.com/2022/04/18/the-frozen-heart-vulnerability-in-plonk/ [V]:
  public inputs were not included in the challenge computation in several PLONK
  implementations (the post names Dusk's plonk, SnarkJS, gnark among those affected);
  a prover can then choose public inputs after the challenges. The research paper is
  Dao, Miller, Wright, Grubbs, *Weak Fiat-Shamir attacks on modern proof systems*
  (ePrint 2023/691, IEEE S&P 2023), https://eprint.iacr.org/2023/691 : **not opened**;
  from the abstract as returned by search [S]: 36 weak Fiat-Shamir implementations
  affecting 12 proof systems; knowledge-soundness attacks on Bulletproofs, Plonk,
  Spartan and Wesolowski's VDF. Sefranek's thesis (section 1) cites the PLONK instance
  and states the compiled protocol with "inputs" (SRS, preprocessed input, public
  input) in every hash [V].
* **Defensive property FS1 (statement binding).** The first oracle query is an injective
  encoding of (verifying-key digest, number and lengths of instance columns, every
  instance value, every committed-instance commitment), and every later query is chained
  to it. Formally: two runs of the challenge derivation that agree on all challenges up
  to round `i` (and have no chain collision) have the same key digest, instance and
  prover messages up to round `i`.
* **Pinned code.** The key's transcript representation, the instance lengths and values
  and the committed instances are absorbed before the first advice commitment
  (`plonk/verifier.rs`, lines 67-100 region).
* **Note for "predicate, no keygen port".** If the theorem fixes the verifying key and
  lets the adversary choose only (instance, proof), the key digest need not be
  collision-resistant. If the key is adversarial or part of the statement (the IVC
  theorem), FS1 additionally needs "digest binds every field of the key the verifier
  reads" (fixed and permutation commitments, domain size, constraint system).

### P2. The Last Challenge attack: a batching challenge that does not depend on what it batches

* **References.** Ciobotaru, Peter, Velichkov, "Short paper: The Last Challenge Attack
  on Fiat-Shamir in KZG-based SNARKs", FC 2026 preproceedings,
  https://fc26.ifca.ai/preproceedings/240.pdf [V] (full version ePrint 2024/398, not
  opened); OpenZeppelin, https://www.openzeppelin.com/news/the-last-challenge-attack [V];
  gnark advisory GHSA-7p92-x423-vwj6 (cited in the paper, footnote 4).
  Content [V]: section 3.1, Instantiation 1 and Lemma 2: batched KZG for `n ≥ 2` points
  (`W_1..W_n` opening proofs, final scalar `u` combining the `n` pairing checks) is
  knowledge sound in the AGM under Q-DLOG *if* `u` is random after everything else is
  fixed; section 3.2: non-interactively, `u` "must be computed as a hash of the complete
  protocol transcript", including `W_1..W_n`; section 4.2: an audited PLONK verifier
  computed `u` without hashing `W_1, W_2`, which let a prover forge proofs for arbitrary
  public inputs; section 5: three recommendations (chronological transcript, same rigour
  for verifier-only challenges, strong Fiat-Shamir).
* **Defensive property FS2 (every challenge is after, and a function of, all it
  randomises).** For each challenge `c` and each prover value `v` that `c` multiplies,
  compresses or evaluates, `v` is absorbed before `c` is squeezed (the table in 5.2).
  Special case **FS2-acc**: any scalar that combines several pairing-check pairs
  (accumulation, batch verification, the IVC decider) is derived from all the points it
  combines.
* **Pinned code.** The multi-open ends with a *single* opening proof `π` and one pairing
  equation, so there is no post-`π` batching challenge in one verification; `x_4` is
  squeezed after the `q_i(x_3)` are read. FS2-acc is a live obligation for the
  accumulator part (its combining scalar comes from a different sponge).

### P3. Public inputs: binding, aliasing, length

* **References.** P1 for binding. Aliasing: 0xPARC zk-bug-tracker,
  https://github.com/0xPARC/zk-bug-tracker [V], class "input aliasing" / missing range
  check that a public input is below the field modulus (the tracker lists it for several
  on-chain verifiers). Length: midnight-zk CHANGELOG [V]: "The verifier rejects
  instances longer than the prover accepts with `Error::InstanceTooLarge`" (PR 640) and
  "`commit_to_instances` panics on instances longer than the domain, instead of dropping
  the excess" (issue 622).
* **Why length matters** [D]: the verifier evaluates the instance polynomial as
  `Σ_i inst[i]·l_i(x)` with `l_i` the Lagrange basis at `ω^i`. If `len(inst) > n` the
  indices wrap (`ω^{i+n} = ω^i`) and two different instance vectors give the same
  polynomial; if `u < len ≤ n` the tail sits on rows where nothing is constrained.
* **Defensive properties.** PI1: instance scalars are canonical (`< r`) or rejected.
  PI2: `len(inst_c) ≤ u` (at least `≤ n`) for every column or reject. PI3: under PI2 the
  map instance ↦ instance polynomial restricted to `H` is injective, and the relation
  reads the instance as "values on rows `0..len−1`, zero elsewhere". PI4: lengths and
  the column count are in the transcript (they are, P1).
* **Pinned code.** Column count is checked against the key; lengths are absorbed. I did
  **not** find a verifier-side upper bound on the instance length in the pinned
  `plonk/verifier.rs` (`InstanceTooLarge` is raised only in `prover.rs`); the upstream fix
  is later than the pin. **Worth checking in `Reference`; if absent, PI2 must be a
  hypothesis of the soundness theorem (or of the calldata layer).**

### P4. Multi-open: one commitment, one point, two claimed values

* **References.** zkSecurity, "halo2 query collision" (9 Jul 2025),
  https://blog.zksecurity.xyz/posts/halo2-query-collision/ [V]; fix zcash/halo2 PR 846,
  "Reject two queries with the same point and commitment, but different evaluations"
  (merged 9 Jul 2025, released as `halo2_proofs` 0.3.1),
  https://github.com/zcash/halo2/pull/846 [V]. The multi-open grouped queries in a map
  keyed by (commitment, point), so of two claims on the same key only one evaluation was
  checked; triggered when two rotations coincide modulo the domain size.
* **Defensive property MO1.** The multi-open lemma is stated for an **arbitrary list**
  of claims `(C_i, z_i, v_i)` with no distinctness assumption: acceptance implies every
  claim (up to the round errors), or the verifier rejects. Equality of points must be
  equality of *field values* (so `ω^a x = ω^b x` is caught), equality of commitments
  equality of the objects the verifier combines.
* **Pinned code.** `construct_intermediate_sets` returns `Error::DuplicatedQuery` on a
  repeated (commitment, point) (`poly/kzg/utils.rs`). The Lean lemma must show this
  check is the full MO1, in particular for claims that reach the multi-open through
  different labels but resolve to the same commitment value.

### P5. Group elements: identity, invalid encodings, subgroup

* **References.** Nguyen Thoi Minh Quan, "00" (arXiv 2201.00815, Dec 2021),
  https://arxiv.org/abs/2201.00815 [V, abstract]: zero used as an attack vector, a
  forged-proof flaw in a C++ PLONK implementation, built from a chain of weaknesses;
  0xPARC tracker entry for the same bug [V]. midnight-zk CHANGELOG [V]: malformed
  commitment groups could "abort the verifier rather than fail verification" (PR 515).
* **Defensive properties.** G1: decoding proof bytes to a `G_1` element is a partial
  function whose domain is exactly the canonical encodings of prime-order-subgroup
  points (BLS12-381 `G_1` has a large cofactor, so the subgroup check is not optional);
  anything else is a rejection, never a panic-with-accept or a silent substitution.
  G2: the identity is either rejected or treated as the commitment to the zero
  polynomial with **one** encoding, both on the wire and in the transcript input (the
  AGM argument is indifferent to identity commitments; what breaks proofs is ambiguity).
  G3: the SRS elements the verifier uses are non-identity and consistent (a setup
  hypothesis, not a check).
* **Pinned code.** Points are read with the compressed `from_bytes` and absorbed in a
  128-byte uncompressed form in which the identity is all zeros
  (`transcript/implementors.rs`).

### P6. Challenges equal to zero or otherwise degenerate

* **Reference.** halo2 book, protocol description [V]: "the verifier's challenges cannot
  be zero or an element in `D`", with further restrictions on specific challenges; the
  book's stated reason for `x ∉ D` is zero knowledge.
* **Analysis** [D]. For soundness, a zero challenge needs no special case **as long as
  bad sets are root sets**: `y = 0`, `θ = 0`, `β = 0`, `r = 0` are roots of the relevant
  polynomial only when they are genuinely bad, and are then already counted. The
  challenges that need care are those at which the *verifier's arithmetic* is partial:
  `x^n = 1` (Lagrange denominators, `(x^n − 1)^{-1}`); `x_3` equal to a query point
  (`den.invert().unwrap()` in the multi-open); `f_j(x) + β = 0` (LogUp helper, P11).
* **Defensive property Z1.** At each such event the verifier rejects, **or** the event is
  in the round's bad set. Forbidden: a total inverse (`0⁻¹ = 0`) followed by acceptance
  that is not covered by one of the two. Verifier-side completeness must be stated
  outside these events (they reject honest proofs with negligible probability).
* **Pinned code / Lean.** Three different behaviours, all read in the local sources:
  (i) LogUp denominator: `invert().unwrap()` panics (`plonk/logup.rs`); the Lean project
  already isolates this as "event A1" and defines a zero-safe verdict
  (`formal/Midfall/Reference/ZeroSafe.lean`). (ii) `x_3` at a query point:
  `den.invert().unwrap()` panics (`poly/kzg/mod.rs`). (iii) **`x^n = 1`: no panic and no
  rejection** in a build without the trace feature. `EvaluationDomain::l_i_range`
  (`poly/domain.rs`) inverts the `x − ω^i` with `batch_invert` (zeros stay zero) and
  multiplies by `(x^n − 1)·weight = 0`, so **every Lagrange value (`l_0`, `l_last`,
  `l_blind`, the instance evaluation) is computed as 0**, and the linearisation multiplies
  the quotient commitments by `1 − x^n = 0`. The verifier then checks a different equation
  from the protocol's. The only `(x^n − 1).invert().unwrap()` sits inside a
  `solidity-verifier-trace` logging block; the Lean port's own comment records the same
  thing as "exclusion A2" (`formal/Midfall/Reference/Exec/Verifier.lean`, comment on the
  trace blocks). Consequence: `H` (all `n` points) **must** be in the bad set of the `x`
  round; it costs `n·η`, which is negligible, but the soundness proof cannot go through
  "the verifier evaluates the identity at `x`" without excluding it.

### P7. Evaluation point inside the domain

Covered by Z1: at most `n` values of `x`; at most (number of distinct query points) values
of `x_3`, each only if it lies in the 128-bit range.

### P8. Rows the protocol does not constrain (blinding rows)

* **Reference.** halo2 book, permutation and lookup sections [V]: the argument
  identities are multiplied by `1 − (l_last + l_blind)`, the last `t` rows hold blinding
  values, and the "`z(ω^u)` is 0 or 1" relaxation exists because of them.
* **Analysis** [D]: the row range differs per identity family, and the relation must say
  so: **custom gates: all `n` rows, rotations cyclic** (they are not multiplied by
  `l_active`); **trash identity and LogUp helper identity: all `n` rows**; **permutation
  and LogUp accumulator: usable rows**. Consequences: (i) a gate enabled on usable row
  `u−1` with rotation `+1` reads an unconstrained row; (ii) copy constraints touching a
  non-usable row are not enforced; (iii) an instance cell beyond row `u−1` is not
  constrained by any argument.
* **Defensive properties (key predicates).** B1: `σ` is a permutation of the usable
  cells and the identity elsewhere. B2: the relation quantifies exactly over the row
  ranges above. B3 (circuit-level, optional): selectors vanish outside the usable rows.
  B4: `t ≥` what the constraint system requires and `u ≥ 1` (so `l_0`, `l_last`,
  `l_blind` are distinct rows).

### P9. Selector misuse

* **References.** Plonky3 `lookup/src/logup.rs` docs [V]: the flag-combining gadget is
  "correct only when the flags are boolean" and "the AIR must enforce that".
  midnight-zk `with_additive_selector` doc [V].
* **Defensive properties.** S-bool: each LogUp selector is `0/1` on usable rows (L3 (i)).
  S-add: an additive (trash) selector enables its constraints only where it equals `1`;
  the relation conjunct is `q_j = 1 → c_i(j) = 0`. S-lin (linearisation): every fixed
  column left as a commitment in the linearisation commitment occurs in the combined
  identity **affinely** (degree one, rotation 0, evaluated nowhere else); then
  "opening `L` at `x` to `−Σ(fully evaluated terms)`" is equivalent to the combined
  identity at `x`. This is an algebraic equivalence lemma between the linearised check
  and the plain check; PLONK section 4.2 argues it the same way [M].

### P10. Prover-supplied values that are used but not absorbed

* **Reference.** OtterSec, "Unfaithful claims: breaking 6 zkVMs" (3 Mar 2026),
  https://osec.io/blog/2026-03-03-zkvms-unfaithful-claims/ [V]: claimed values (LogUp
  sums, evaluation claims) used by the verifier without being absorbed before the
  challenges that should bind them; six systems affected. midnight-zk CHANGELOG [V]
  (PR 515): a prover-declared group length "is not hashed into the transcript", and a
  short group "made every query of that group resolve to that single commitment".
* **Defensive property FS3.** *Read implies absorb*: the only way the verifier obtains a
  prover value is a primitive that also absorbs it; the number and types of items read
  in each round are functions of the key alone (no prover-declared lengths); the proof
  has no trailing bytes.
* **Pinned code.** `read` = decode + `common`; trailing bytes are an error. The LogUp
  here has no claimed sum (the accumulator closes on itself).

### P11. LogUp-specific

| Issue | Reference | Defensive property |
|---|---|---|
| multiplicity wraps modulo the characteristic | ZK Hack V write-up https://gist.github.com/lopeetall/2446dee95d42e02371b73ba2380bfda0 [V]; Eagen-Haböck 2024/2067 [S] | L-char: `K·u < char F` as an explicit hypothesis (L3 (ii)) |
| padding rows add entries to the table | Plonky2 CVE-2025-24802 / GHSA-hj49-h7fq-px5h, https://nvd.nist.gov/vuln/detail/CVE-2025-24802 [S: database mirrors]: zero padding put a `0 → 0` pair in tables of some lengths; fixed in 1.0.1 by padding with an existing pair | L-table: the relation's table is *exactly* the set of compressed table tuples on the usable rows; no claim about what the circuit author intended |
| multiplicities or inputs committed after the challenge | "challenge ordering" write-up for a LogUp implementation, https://hackmd.io/@shreyas-londhe/HkgVaTXCxx [S: snippet only]; OtterSec (P10) | L-order: rows of the table in 5.2 |
| zero denominator in the helper check | midnight-zk CHANGELOG [V], PR 562: "LogUp verifier no longer panics when the prover makes some `f_j(x) + β` zero: the helper constraint folds products instead of inverting each term" | Z1; the product form of `(H_a)` has no partiality and is the one to verify against |
| non-boolean selector | P9 | S-bool |

### P12. Challenges inside circuits, and recursion

* **In-circuit use of a transcript challenge** (multi-phase): the obligations are the
  ordering rows of 5.2 and nothing else on the verifier side; what the gadget means is
  the circuit author's lemma (5.2, (G2)).
* **Recursion / IVC.** Two published warnings bear on any theorem that says "the
  aggregation circuit verified a proof": (i) FS2-acc (P2) inside the circuit: the
  in-circuit transcript must absorb everything the off-circuit one does; (ii)
  Khovratovich, Rothblum, Soukhanov, *How to prove false statements: practical attacks on
  Fiat-Shamir* (ePrint 2025/118, https://eprint.iacr.org/2025/118 ; not opened, abstract
  via search [S]): for a GKR-based argument and *every* concrete hash, adaptive soundness
  of the Fiat-Shamir compilation fails for circuits that can evaluate the hash. A
  random-oracle theorem does not cover relations that query the oracle, and a recursive
  verifier circuit is exactly such a relation. The IVC theorem therefore needs an
  explicit modelling decision (heuristic instantiation hypothesis, or a statement
  relative to "the inner proof verifies" rather than to the inner witness). [M]: this is
  the standard caveat in the PCD-from-accumulation literature; I did not re-verify a
  citation for it.

### P13. Domain, key and SRS consistency

* **Reference.** midnight-zk CHANGELOG [V]: "`VerifyingKey::read` rejects `k = 0` and a
  `k` whose extended domain does not fit in `F`" (PR 640); "`ParamsKZG::read_custom`
  rejects a serialized `k` above `E::Fr::S`" (PR 615).
* **Defensive properties (key predicates).** K1: `n = 2^k`, `1 ≤ k ≤ S` (2-adicity),
  `ω` a primitive `n`-th root of unity. K2: the cosets `δ^i·H` of the permutation
  columns are pairwise distinct (number of columns at most the order of `δ`).
  K3: the commitments in the key are the commitments of the fixed columns, selectors
  and `σ` polynomials of the circuit the relation names ("predicate, no keygen port").
  K4: `cs_degree ≥ 3` so that `chunk_len = cs_degree − 2 ≥ 1`.

### P14. Several proofs in one transcript

halo2-style `verify` accepts a batch of proofs sharing all challenges. Then every bad
count is over "some proof of the batch is violated and masked": the per-round counts are
unchanged (one violated proof suffices) but `N_id`, the number of queries and `s_max`
scale with the batch. If `Reference.verify` handles one proof, state that as a
precondition rather than leaving it implicit.

---

## 8. Closing material

### 8.0 Parameters (consolidated; note the two letters that were overloaded earlier)

| Symbol | Meaning |
|---|---|
| `F`, `r` | scalar field of BLS12-381, its order (also its characteristic) |
| `n = 2^k`, `t`, `u = n − t − 1` | domain size, blinding rows, usable rows |
| `D` | number of `G_1` powers in the SRS given to the adversary (`D ≥ n`); every extracted polynomial has degree `< D` |
| `P`, `B_1..B_{P−1}` | advice phases; bad-set bounds of the user-challenge rounds (all `0` when no expression reads a user challenge) |
| `M` | number of permutation columns (called `W` in 2.3) |
| `Λ`; `K_ℓ`, `W_ℓ` | lookup arguments; parallel lookups and tuple width of argument `ℓ` (`W` in 3.3) |
| `m_τ` | number of constraints of trash argument `τ` |
| `N_id` | number of identities combined with powers of `y` |
| `d`, `L` | maximal identity degree counted in committed factors; number of quotient commitments |
| `n_q`, `s_max`, `e_k`, `N_pt` | point sets; maximal number of polynomials in a set; size of set `k`; number of distinct query points |
| `η := 3/2^256` | maximal probability of one value of a full challenge (Keccak digest mod `r`; `≈ 1.36/r`) |
| `η_T := ⌈r/2^128⌉·3/2^256` | same for a truncated challenge (`≈ 1.36·2^{-128}`) |
| `B_tp(s)` | the bound of hypothesis (TP), section 6.5 (`s − 1` without truncated powers) |
| `k_rd` | number of rounds; `Q` (or `t`) the number of random-oracle queries |

### 8.1 (a) The overall soundness error, as a sum over rounds

All rows are [D] except where a source is named; each is "at most (bad count) × (max
point probability)". "max" inside a row is justified because, to move the state function
out of the doomed state, a challenge must mask *every* violation, so the bad set is
contained in the bad set of any single violated argument.

**PIOP rounds**

| # | Prover sends, then challenge | Doomed state before the challenge | Bad count `b_i` | Lemma |
|---|---|---|---|---|
| 1..P−1 | advice of phase `i−1`; `c_i` | `¬Alive_{i−1}` | `B_i` | (G2), user-supplied |
| θ | advice of the last phase; `θ` | the witness violates `Sat` | `max_ℓ (W_ℓ − 1)·u` | L4 |
| βγ | multiplicities `[m_ℓ]`; `(β, γ)` (one round, pair) | compressed lookups or copy constraints violated | `max( 2·M·u , max_ℓ 2(K_ℓ + 1)·u )` | 2.3 (permutation), L3 (LogUp) |
| r | `[Z_perm]`, `[h_a]`, `[Z_ℓ]`; trash `r` | a trash-selected constraint is violated | `max_τ (m_τ − 1)` | T |
| y | `[τ]`; `y` | some identity does not vanish on its row range | `N_id − 1` | 1.2 (GWC19 Claim 4.6 shape) |
| x | quotient commitments; `x` | `Σ_j y^j·id_j` does not vanish on `H` | `max( d·(D−1) , (L−1)(n−1) + n + D − 1 )`  `[+ n]`  `[+ (D−1)·Σ_ℓ K_ℓ]` | 1.3, 6.6 |

Bracketed terms in the `x` row are needed only if the verifier being verified *continues*
(instead of rejecting) when `x^n = 1`, respectively when a LogUp denominator vanishes at
`x` in the inversion form of `(H_a)`; see Z1. **For the pinned verifier the `+ n` term is
needed** (it continues at `x^n = 1`, see P6); the LogUp term is not needed for the Rust
verdict (it panics) and is not needed for a product-form verdict either (no partiality),
so it only matters for a port that inverts with `0⁻¹ = 0`.

```
ε_PIOP  ≤  η · ( Σ_{i=1}^{P−1} B_i  +  b_θ  +  b_βγ  +  b_r  +  b_y  +  b_x )
```

(Claim 31.1.3 of Chiesa-Yogev [V] for "sum over rounds"; for the pair round the count is
a total degree and Schwartz-Zippel over two independent coordinates gives the same
`degree × η`.)

**Multi-open rounds (KZG layer; listed so that the sum is complete)**

| # | Prover sends, then challenge | Bad count | Max point prob. |
|---|---|---|---|
| x₁x₂ | all evaluations; `(x_1, x_2)` | `B_tp(s_max)` for `x_1` (`s_max − 1` if untruncated)  +  `(n_q − 1)` for `x_2` | `η` |
| x₃ | `[f]`; `x_3` | `(D − 1) + Σ_k e_k`  `[+ N_pt]` | `η_T` (truncated), else `η` |
| x₄ | the `q_i(x_3)`; `x_4` | `B_tp(n_q + 1)` (`n_q` if untruncated) | `η` |
| — | opening proof `π` | — | `Adv^{DLog/AGM}` (KZG layer) |

```
ε_MO  ≤  η·( B_tp(s_max) + n_q − 1 )  +  η_T·( D − 1 + Σ_k e_k [+ N_pt] )  +  η·B_tp(n_q + 1)
```

**Interactive total and non-interactive total**

```
ε_int        ≤  ε_PIOP + ε_MO + Adv_KZG                                      (sum over rounds)
κ_NI(Q)      ≤  (Q + k_rd) · max_i ε_i  +  Q² / 2^256  +  Adv_KZG            (Chiesa-Yogev Thm 31.3.1 + Thm 16.1.1 shape [V]; hash chain, λ = 256)
```

with `max_i ε_i` the largest single-round term above; equivalently, GT20's
`q·ε + p_fail` as used by the halo2 book [V/S]. **Which term dominates:** with truncated
challenges the `x_3` round, about `D·2^{-128}` (for `D = 2^20`: `≈ 2^{-107.5}`), then
multiplied by `Q`. Every untruncated round is below `2^{-220}` for realistic sizes.
The (TP) hypothesis is needed for the `x_1` and `x_4` rows whenever `s_max ≥ 3` or
`n_q ≥ 2`.

Sanity checks against sources: with `P = 1`, no lookups/trash, `D = n`, `d = 3`,
`M = 3`, the rows reproduce the shapes of the verified bounds: Sefranek's
`k·n/|F|` for the permutation and `(k−1)/|F|` for identity combination (section 1), the
halo2 book's `n_g(n−1)/|Ch|` for `x` (section 2.5), and the `(u(K−1) + 4u)`-type and
`3Wu`-type terms of the delta-lean README (2.6; constants differ, theirs unverified).

### 8.2 (b) Side conditions the top-level theorem must carry

| Id | Condition | Where it is used |
|---|---|---|
| S1 | **Characteristic:** `K_ℓ·u < char F` for every lookup argument | L1/L3; without it LogUp is unsound |
| S2 | **Degrees:** all error terms are stated with the SRS length `D`, and the SRS hypothesis says which SRS the adversary holds | 6.6; rows `x`, `x_3` |
| S3 | **Cosets:** the `M` permutation columns use pairwise distinct cosets `δ^i·H`; chunking uses `chunk_len = cs_degree − 2 ≥ 1` and restarts `δ` powers consistently | 2.3 |
| S4 | **Domain:** `n = 2^k`, `k ≤ 2`-adicity, `ω` primitive; `u ≥ 1`; `t` as the constraint system requires | everywhere |
| S5 | **Partial arithmetic (Z1):** at `x^n = 1` (where the pinned verifier does *not* reject and computes all Lagrange values as 0), at `x_3` equal to a query point, and at a zero LogUp denominator: the event is in the bad set, or the verifier provably rejects; verifier-side completeness is stated outside these events | P6, P7, P11 |
| S6 | **Field vs error:** the bound is meaningful only if `Q·D·η_T ≪ 1`; state the theorem with the explicit expression, not with "negligible" | 8.1 |
| S7 | **Key predicate:** the key's commitments are those of the circuit named in the relation; `σ` is a permutation of usable cells, identity elsewhere; lookup selectors boolean on usable rows; table = usable rows of the table expression; trash selector is a fixed column | K3, B1, S-bool, L-table |
| S8 | **Row ranges:** gates on all `n` rows with cyclic rotations; trash and LogUp helper on all rows; permutation and LogUp accumulator on usable rows | P8 |
| S9 | **Transcript schedule:** the ordering table of 5.2 holds for the verifier's schedule | all "committed before" hypotheses |
| S10 | **Fiat-Shamir encoding:** hash-chain, single oracle: round recoverability and per-round injective encoding (6.2 items 1-2); canonical scalars and points | FS layer |
| S11 | **Challenge distribution:** per-round probabilities use `η` and `η_T`, not `1/r` | 6.2 item 4 |
| S12 | **Truncated powers:** hypothesis (TP) with an explicit `B_tp`, or a different model for `x_1`, `x_4` | 6.5 |
| S13 | **Instances:** canonical scalars; `len ≤ u`; one proof per transcript (or batch-aware counts) | P3, P14 |
| S14 | **Linearisation:** fixed columns kept as commitments occur affinely in the combined identity | P9 |
| S15 | **User challenges:** either the syntactic "no expression reads a user challenge" (plain corollary) or the bounds `B_i` with the game relation | 5.2 |
| S16 | **Multiplicities are field elements**; no integrality or range hypothesis is needed or should be assumed | L1 |

### 8.3 (c) Defensive properties derived from section 7

| Id | Property (to be proved of the verifier, or assumed of its inputs) | Pitfall |
|---|---|---|
| FS1 | statement binding: key digest, instance count/lengths/values, committed instances are in the first query | P1 |
| FS2 | each challenge is squeezed after, and depends on, everything it randomises (schedule of 5.2); FS2-acc for any pairing-batching scalar | P2, P12 |
| FS3 | read implies absorb; item counts depend on the key only; no trailing bytes | P10 |
| PI1-PI4 | canonical instance scalars; bounded instance length; injective instance polynomial; lengths hashed | P3 |
| MO1 | multi-open sound for arbitrary claim lists; duplicate (commitment, point) with different values rejected, points compared by value | P4 |
| G1-G3 | point decoding partial and canonical with subgroup membership; single identity encoding; SRS well-formed | P5 |
| Z1 | no acceptance through an inverse of zero outside the bad sets | P6, P7, P11 |
| B1-B4 | permutation supported on usable cells; row ranges per identity family; blinding-row count | P8 |
| S-bool, S-add, S-lin | boolean LogUp selector; additive selector enables at value 1 only; linearised columns affine | P9 |
| L-char, L-table, L-order | characteristic bound; exact table set; multiplicities before `β`, inputs and table before `θ` | P11 |
| K1-K4 | domain, cosets, key-circuit correspondence, `cs_degree ≥ 3` | P13 |
| TP | truncated-power combination hypothesis made explicit | 6.5 |
| ROM-rec | the recursion theorem states how a relation that evaluates the hash is modelled | P12 |

---

## 9. What still has to be confirmed against the primary PDFs

ePrint was unreachable for the whole session (section 0.1). Before any of the following
is cited in the spec with a number, someone with access should open the PDF:

| Item | What to confirm |
|---|---|
| GWC19 (2019/953) | numbering and exact wording of Definitions 4.1/4.2 (polynomial protocols), Claim 4.6, Lemma 4.7, Lemma 2.2, Claim A.1 with its threshold, section 4.2 on linearisation, and the changelog of versions (section 1.7 here is from memory and secondary sources) |
| Haböck (2022/1530) | Lemma 4 and Lemma 5 wording (only "characteristic `p > N`" was confirmed), and the protocol's soundness-error constant |
| Papini-Haböck (2023/1284), Eagen-Haböck (2024/2067) | statements (reported from memory/abstract only) |
| ProtoStar (2023/620) | the special-sound lookup and permutation protocols, the lemma that invokes Attema-Fehr-Klooß, and the treatment of challenge-dependent constraints |
| GT20 (2020/1351) | Theorem 1 hypotheses (reported through the halo2 book's use) |
| BGKTTZ (2023/1071) | the round-by-round errors of its Plonk-like PIOP, if they are to be compared with 8.1 |
| Dao et al. (2023/691), Ciobotaru et al. full version (2024/398), Khovratovich et al. (2025/118) | details beyond the abstracts / the FC 2026 short paper |
| delta-lean | the formula quoted in 2.6 is from its README only |

Statements in this report that are **original derivations** (tagged [D]) and therefore
need a proof in Lean rather than a citation: the halo2-style permutation lemma with the
`Num = 0` branch and count `2Mu` (2.3); L1-L4 for LogUp with a selector (3.3); Lemma T
for the trash argument (4.2); the relations (G1)-(G3) (5.2); the Fiat-Shamir encoding
remarks and the `η`, `η_T` constants (6.2, 6.5); the (TP) hypothesis (6.5); the degree
remark (6.6); and the whole table 8.1.
