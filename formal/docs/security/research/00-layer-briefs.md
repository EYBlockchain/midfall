# The per-layer tasks of the skeleton agents, as they were briefed (2026-12-24, 03:23)

Every agent first read [00-skeleton-brief.md](00-skeleton-brief.md) (shared context, deliverables,
rules, documentation standard, how to compile) and [../../SECURITY-SPEC.md](../../SECURITY-SPEC.md)
§1 to §6, then the paragraph for its layer below. This file exists so that any layer can be
restarted from scratch with the same task. `S` = `formal/security`, `R` = this directory.

## Core (SPEC §5), `S/MidfallSecurity/Core/`

On the critical path: the layers switch from their local stand-ins to these definitions as each
file compiles. Make each file importable as soon as it compiles and add a line to
`../core-status.md`. Order:

1. `Count.lean`: the counting interface (`AtMost`, unions, monotonicity, product sets, roots of a
   non-zero polynomial, the schema later layers apply). Reuse the proved lemmas of
   `formal/security-prototypes/counting-core/`.
2. `Sampler.lean`: `digestMult p`, fibre sizes of the real `frOfDigest` and of the real `truncate`,
   the count-to-probability step as a pure count on `H256`.
3. `Batch.lean`: `batchWeights` from the Reference's own `powers` / `truncatedPowers`,
   `batchErr` as a defined number, `batchErr_powers`, `batchErr_two` (prove both; R/11 §6c has the
   two-term argument), an `example` computing `batchErr` for three cut terms at a small prime.
4. `Circuit.lean`, `Relation.lean`: `Circuit`, `Assignment`, `n`, `usable` (row ranges exactly as
   Rust; R/12 reports an earlier off-by-one), `denote` on the real `Expression`, `Satisfied` with its
   four fields (R/02 §2, §5.1-5.2; R/03 §2, §5.4; R/04 §1, §2.2, §7.1-7.3). How the two instance
   columns are read. The plain relation for `numChallenges = 0` and the lemma that `Satisfied` then
   does not read `chal`, with the syntactic condition it needs.
5. `Key.lean`: `commit`, `SrsOf`, `EnvOk`, `DomainOk`, `KeyShape` (from the failure-site table of
   R/01 (e) and D8, D10, D15, D18), `SelectorsLinear` (R/04 §7.2), `QueriesConsistent`,
   `LookupSelectorsBoolean`, `PermutationOk`, `KeyOf`, `Rep`, `Reps`, `extract`.
6. `Challenges.lean`: the `Challenges` record.
7. `Examples.lean`: a toy circuit at a small prime with a gate, a copy constraint, a lookup and a
   trash argument; one satisfying and one non-satisfying assignment; `KeyOf` in the toy group.

Also `../core-compiled.md`: the compiled text of every Core definition and statement, in SPEC §5
order, with "Differences from SPEC §5 and why".

## A. Abstract verifier and refinement (T1), `S/MidfallSecurity/Abstract/`, chapter `../A-refinement.md`

Source: R/01 all of it, above all (e) and (c); R/13 §1.

1. `Abs.challenges`: the closed form of the hash chain from the messages, with the Reference's
   encoders, and `challenge_eq`; the list of hash inputs `queriesOf`; `verify_congr_of_queries`;
   injectivity of the absorbed encoding for a fixed key (R/01 c.4). Layer G consumes these three.
2. `Abs.Accepts`: a structure with one field per row M2 to M9e of R/01 (e.1), on field and group
   elements only, including the non-zero-denominator conjunct; a zero-safe variant without it.
3. The key-shape hypotheses the refinement needs (from Core, or `Abstract/Local.lean`).
4. T1 `verify_iff_abs` as an exact equivalence, for `Reference.verify` and the zero-safe verifier;
   per-stage lemmas M0 to M9e, each naming the existing theorem it will be proved from (checked
   with `#check`, with the prime and the hypotheses it is stated under). Prove M0 and M9e.
5. In the chapter, route A against route B per stage, after reading the statements in
   `Midfall/Proofs/Algebra/Stages/OpeningRef*` and `QuotientV/`, with costs.

Values only; which polynomial a value is the evaluation of belongs to layers B to E.

## B. Gates, trash, `y`, quotient at `x`, linearisation, `S/MidfallSecurity/Piop/Vanishing/`, chapter `../B-gates-trash-quotient.md`

Source: R/04 all of it; R/10 §8; R/08; the counting prototype.

1. `denotePoly` and its link with the row-level `denote`, rotations as the verifier does them.
2. Gates: the verifier's gate identity (first simple selector times the polynomial with simple
   selectors read as 1), `SelectorsLinear`, the lemma that under it vanishing on the domain is the
   gate constraint on every row, and the mis-verified gate as an `example`.
3. Trash: relation, identity `Σ r^(k-1-i)·C_i - (1 - q)·t`, count of bad trash challenges,
   converse, the example showing a non-boolean selector row is unconstrained.
4. Powers of `y`: the flat list in the verifier's order (the last gets `y^0`), count `m - 1`.
5. Quotient at `x`: degree bounds in `N`, the count of bad `x` including the domain, the step to
   divisibility by `X^n - 1`.
6. Linearisation: the claim is equivalent to the folded identity at `x` when the read evaluations
   are true; completeness direction.
7. The deterministic core of the layer (R/04 §7.7), handing the permutation and lookup identities
   to C and D as a predicate on values on the domain.
8. The non-vacuity examples of R/04 §7.8.

## C. Permutation argument, `S/MidfallSecurity/Piop/Permutation/`, chapter `../C-permutation.md`

Source: R/02 all of it; R/10 (cross-check of the count); R/08; the counting prototype
(`Permutation.lean`).

1. Cells, labels `δ^j·ω^r`, `LabelsOk`, injectivity, Rust's `DELTA` satisfies it.
2. Copy constraints as invariance under the key's permutation; `Joins`, `JoinsOnly`.
3. Row identities; Step 1 (`e·A = B` with `e ∈ {0,1}`); Step 2 in two stages (bad `β`, then bad `γ`
   for a good `β`) and as a joint count; Step 3. Settle the constant (`2·m·u - 1` or `2·M·u`).
4. Polynomial side and the bridge to `Permutation.expressions` (`perm_expressions`,
   `Entry.lagrangeTriple_eq`).
5. Completeness with its exact hypothesis; the example showing the `z(last) = 0` term is real.
6. What `KeyOf` must contain (R/02 §5.8), each with a one-line counterexample.
7. `#print axioms` on each ArkLib lemma used (`PermutationFingerprint`, `AffineFactorBadChallenge`,
   `CyclicProduct`).

## D. LogUp, `S/MidfallSecurity/Piop/Logup/`, chapter `../D-logup.md`

Source: R/03 all of it; R/10; R/08; the LogUp prototype.

1. The characteristic hypothesis and its counterexample.
2. `θ`-compression with the one-violation trick.
3. The core in numerator form (`logNum`, evaluation at `-v`, `card_bad_logSum_le`), multiplicities
   arbitrary.
4. Row identities (boundary, helper per chunk on all rows, accumulator on usable rows, selector);
   helpers to `Σ 1/(f_j + β)`; telescoping; `lookup_sound` with quantifier order tables, `θ`,
   multiplicities, `β`, then no helper and accumulator.
5. Soundness for the zero-safe form (decision S4), with what holds at a pole.
6. The boolean selector, the weighted statement without it, the cancelling example.
7. Bridge: identities as polynomials, `lookupVals` at `x` via `lookup_run` / `lookup_ok`.
8. Completeness with its exclusion; satisfiability lemma.
9. Union bound over lookups for the shared `β` and `θ`.

## E. Multi-point opening and pairing step, `S/MidfallSecurity/Opening/`, chapter `../E-opening.md`

Source: R/05 all of it; R/11 §6, §8c L1-L3; R/08 local bridges; R/01 (e.1) M9a-M9e. Pure algebra:
no probability, no adversary.

1. `commit` and linearity; the representation of a linear commitment reference.
2. The dichotomy at the final equation: `E = (X - x3)·w - c_fin + v` is zero, or non-zero of degree
   at most `N` with `E(τ) = 0`; the link from `DualMSM.check` under `SrsOf`.
3. The four rounds as counts: `x4` (`batchErr (s + 1)`), `x3` (on the raw challenge, with the fibre
   of the 128-bit cut), `x2` (`sets - 1`), `x1` (sum of `batchErr` terms). Conclusion: every claimed
   evaluation is true.
4. The conjuncts completeness assumes; `multiopen_complete`.
5. Truncation through `batchErr`; corollaries for both profiles.
6. `GuardHolds τ g` for a `DualMSM`, for the accumulator.
7. `#print axioms` on any ArkLib KZG theorem used; rely on no hardness assumption.

## G. Games, `S/MidfallSecurity/Game/`, chapter `../G-games.md`

Source: R/11 §5-8; R/07 (names at the pin, findings 4-6); R/09; R/01 a.1, c.4; R/P1.

A generic chained-hash protocol record (rounds, absorbed blocks, challenge as `frOfDigest` of the
chain digest possibly cut, bad sets with counts, acceptance, goodness), and for it:

1. The lazy random oracle `Bytes → H256` with query bound `Q`.
2. The setup game and the key as a function of the setup.
3. The algebraic adversary as a type, with coefficients for group elements in its output and in its
   hash queries (how a byte string "contains group elements": by the round's fixed-width layout).
4. The named straight-line extractor and the knowledge-soundness experiment.
5. The root game and the explicit reduction; an inequality, never an assumption over all
   adversaries.
6. Representation uniqueness; count to probability with `digestMult`; the chain bookkeeping lemma
   with its collision term; the union bound over `Q + k` moves.
7. T4 for the record, its instance for the Reference verifier, T4′, the bound evaluated.
8. What T4 says for keys with user challenges.
9. Vacuity: an adversary that knows `τ` wins; the experiment can be won by an honest run (layer I).

If VCVio blocks a statement, give it as a count over finite oracle tables.

## H. Accumulator and recursion, `S/MidfallSecurity/Accumulator/`, chapter `../H-accumulator.md`

Source: R/06 all of it; R/10 finding 9; R/12 finding 6; `formal/docs/accumulator-study.md`; the port
(`Exec/Accumulator.lean`, `AccumulatorVerdict.lean`) and the Rust (`circuits/src/verifier`,
`aggregation/`).

1. The pairing defect and the evaluation lemmas for `accumulate`, `collapse`, `fromDualMsm`,
   `trivial`, with their size hypotheses.
2. T5: defect of a fold = weighted sum with the Reference's weights; the count over the folding
   scalar with `batchErr`; corollaries for two-input and untruncated folds. No algebraic model.
3. The outermost level as `Reference.Accepts` runs it, Rust's `verify_final` batching, and the
   contract's batch scalar (A3, `a3_atMostOne`), each with its count.
4. T6: `InnerVerifier` as a parameter, `IvcCircuitSpec` in both directions, `ivc_unroll_core`,
   `ivc_depth_bounded` with per-level errors as hypotheses; the extra premises; what
   "depth-bounded" means without a depth counter.
5. In the chapter: the two reasons T6 is conditional, with sources; satisfiability examples.
6. Hazards with "Found by" (repeated labels in `from_dual_msm`; whether each batching scalar depends
   on every point it combines, with file and line).

## I. Non-vacuity (T8), `S/MidfallSecurity/Witness/`, chapter `../I-nonvacuity.md`

Not yet briefed when the agents stopped. Start from prototype P2
(`formal/security-prototypes/toy-accept/`, report `P2-toy-accepted-run.md`): its toy group at any
prime, the circuit at `p = 7681`, the honest-proof fixture, `decide +kernel` acceptance and the
flipped-evaluation control. Add a copy constraint, a lookup and a trash argument; prove `KeyOf`,
`EnvOk`, `SrsOf` on the instance; the forgery with a known secret; one falsifier per hypothesis
listed in SPEC §8 V3.

## The prototypes

- **P1** (`S` package and kernel audit; report `P1-package-and-arklib-audit.md`): sections 3 (audit
  of ArkLib and VCVio theorems by `#print axioms`), 4 (bridge from `AdmissiblePairing` to ArkLib's
  KZG; `S/MidfallSecurity/Audit/KzgBridge.lean`, left mid-edit) and 5 (build cost) were pending.
- **P2** (accepted toy run): sections 5 to 8 were pending (the full circuit in `Full.lean`; what
  the spec should claim).
- **P3a** (LogUp core): converse, counterexamples, non-vacuity examples, pole lemmas, telescoping
  were pending.
- **P3b** (counting core): all four files were written; the report was not.
