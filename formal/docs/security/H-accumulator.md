# H. Accumulator and recursion: T5, T6

Status (2026-12-27, wave 1): every statement below is **[compiled]**
(`cd formal/security && lake build MidfallSecurity.Accumulator.{Local,Fold,Outer,Ivc}`), and every
proof of the layer is **[proved]** except `eval_fromDualMsm` (`sorry`, not yet attempted). T5
(`deferredCheckSound`) and its corollaries have no `sorry` in their closure (`#print axioms`:
`propext`, `Classical.choice`, `Quot.sound` only). Phase 1 done: `batchWeights`, `batchErr` and
`batchErr_powers` are Core's (`Core/Batch.lean`); the `truncate` fibre count stays local (§6).
Source: [research/06-accumulator-ivc.md](research/06-accumulator-ivc.md) (R/06), whose file and
line references are not repeated here.

Files, all under `formal/security/MidfallSecurity/Accumulator/`:

| File | Content |
|---|---|
| `Local.lean` | What Core does not provide: `ncard_le_batchErr` (about Core's `batchErr`), `truncBits`, `truncate_eq_mod`, `truncate_fibre_atMost` |
| `Fold.lean` | the defect of a `KzgAcc`; Lemma A (fold), Lemma B (completeness), Lemma C (counts); T5 |
| `Outer.lean` | the outermost check in its three forms: V2 (`Accepts`), V1 (`verify_final`), V3 (contract, A3) |
| `Ivc.lean` | T6: `IvcApp`, `InnerVerifier`, `StepRel`, `IvcCircuitSpec`, `Unroll`, `ivc_unroll_core`, `ivc_bad_subset`, `ivc_depth_bounded`, `unroll_reaches_genesis` |

## 1. What the verifier computes

- `KzgAcc.accumulate F numBits r accs` (`Midfall/Reference/Exec/Accumulator.lean:810`): `accs[0] +
  Σ_{i≥1} w_i · accs[i]`, `w_i = r^i`, or `truncate numBits (r^i)` under `truncatedChallenges`.
  `r` is an argument: Rust's Poseidon sponge is not ported (hazard H1).
- `KzgAcc.check` (`:751`) = `kzgAcc_check_iff` (`AccumulatorVerdict.lean:906`): no panic and
  `rustPairingCheck` on the evaluated sides.
- `Reference.Accepts` (`Accepts.lean:88`) checks the proof and `accumulatorOk` **separately**: no
  fold happens at the outermost level of the Lean verdict.

## 2. The predicates

- `defect params fb a = pairingDefect params (a.lhs.eval fb) (a.rhs.eval fb)`; `check` is
  "defect is zero" (`check_iff_defect`).
- `foldBad F numBits δ = {r | Σ_i foldWeight F numBits r i • δ i = 0}`: the scalars that hide a
  non-zero vector of defects.
- `StepRel`: (R1)-(R6) of R/06 §2.3. `IvcCircuitSpec`: a circuit relation `Sat` decodes to
  `StepRel` (sound) and every `StepRel` has a witness (complete). `Unroll`: `d` steps back to
  genesis or to a still-valid inner instance.

## 3. The statements [compiled], with proof sketches and counts

**Fold.lean**

- `check_iff_defect (hs : WellSized a) (hn : NamesIn fb a) : a.check params fb = .ok true ↔
  defect params fb a = 0`. Sketch: `kzgAcc_check_iff`, `evalChecked_of`,
  `rustPairingCheck_iff_defect`.
- `defect_eq_zero_of_check` **[proved]**.
- `eval_accumulateWithR : (m.accumulateWithR o r).eval fb = m.eval fb * gsmul r (o.eval fb)`
  (well-sized). Sketch: `msmSpecific_eq_prod`, `List.zip_append`; induction on the fixed part,
  `accMapInsertAdd` adds `r * v` under its name.
- `defect_accumulate : WellSized out ∧ (names → NamesIn fb out) ∧ defect out = Σ_i foldWeight F
  numBits r i • defect accs[i]` (Lemma A). Sketch: `powers r n = (List.range n).map (r ^ ·)`,
  induction on the `foldl`, bilinearity of `P.e`.
- `defect_accumulate_two`, `defect_collapse`, `check_trivial`, `eval_fromDualMsm` (with
  `FixedLabelsDistinct`, hazard H6).
- `atMost_foldBad (hδ : δ ≠ 0) (hb : truncate fc.numBits 1 = 1) : AtMost (foldBad F fc.numBits δ)
  (batchErr F fc n)`. Sketch: a dual functional `φ` with `φ (δ k) ≠ 0`; `foldBad` lies in the set
  of `ncard_le_batchErr` for `φ ∘ δ`. Count: `batchErr`.
- `atMost_foldBad_two (h : δ₀ ≠ 0 ∨ δ₁ ≠ 0) : AtMost {r | δ₀ + foldWeight F numBits r 1 • δ₁ = 0}
  (fold2Bound p F numBits)`. Sketch: one bad weight `t` at most (`smul_eq_zero`); under truncation
  its preimage is a fibre of `truncate`. Count: `⌈p / 2^128⌉` truncated, `1` untruncated.
- **T5** `deferredCheck_sound (hfail : ¬ ∀ a ∈ accs.toList, a.check params fb = .ok true) : AtMost
  {r | ∃ out, accumulate F fc.numBits r accs = .ok out ∧ out.check params fb = .ok true}
  (batchErr F fc accs.size)`; corollaries `deferredCheck_two` (count `fold2Bound`) and
  `deferredCheck_powers` (untruncated, count `n - 1`). Sketch: Lemma A, `check_iff_defect`, Lemma C.
- `accumulate_check_of_all` (Lemma B, completeness). `DeferredCheckSound : Prop`, the T5
  proposition for `Statements.lean`, and `deferredCheckSound` from `deferredCheck_sound`.

**Outer.lean**

- `accumulatorOk_defect` **[proved]**: V2 gives a read accumulator of defect zero; no bad set.
- `verifyFinal_two_checks`: V1 → V2 outside `fold2Bound` scalars (`deferredCheck_two`).
- `a3_atMost : AtMost {α | batchedPairingCheck params α KL KR AL AR} 1` (from `a3_atMostOne`);
  `a3_alpha_atMost`: with the contract's `0 ↦ 1`, at most 2 reduced digests. Layer G multiplies by
  `digestMult`.

**Ivc.lean**

- `ivc_unroll_core`: a `Good` predicate stable one level down, plus an accepted top pair whose first
  word is `vk.transcriptRepr`, gives `Unroll … d s`. Sketch: induction on `d`; `S.sound`;
  genesis is a leaf; else Lemma A for two inputs and `¬ BadFold` give that `pa` and `prevAcc` pass;
  `pa_value` and `accumulatorOk_asPublicInput_iff` give inner validity. No probability.
- `ivc_bad_subset`: `IvcFails … ⊆ ⋃_{j<d} (KS fails at j ∪ BadFold at j)`, deterministic.
- **T6** `ivc_depth_bounded : μ (IvcFails …) ≤ Σ_{j<d} (εKS j + εFold j)` for any measure. Sketch:
  `ivc_bad_subset`, `measure_mono`, `measure_biUnion_finset_le`, `measure_union_le`.
- `unroll_reaches_genesis`: with a height the decider bounds, `Unroll` is reachability from genesis
  in at most `d` steps.
- `example`s: `IvcCircuitSpec` holds for the ideal relation; `IvcEncodingOk` holds for
  `AccumulatorEncoding.new (1 + fmtSize) 7 56`.

## 4. Hypotheses and why (one line each)

- `WellSized`, `NamesIn`: else `check` panics or `eval` mis-zips (`msmSpecific` truncates).
- `truncate numBits 1 = 1`: else weight 0 of `batchWeights` is not the fold's weight 1 (false only
  at `numBits = 0`).
- `FixedLabelsDistinct`: `accMapInsert` overwrites a repeated label (H6).
- `inst[0] = vk.transcriptRepr` (built into `IvcFails`): `Accepts` does not check it (H3).
- `hKS` for `j ≥ 1`: **the heuristic assumption**, for two reasons: the hash is inside a circuit (a
  random-oracle-relative circuit hypothesis would be vacuous), and extractor-derived adversaries
  are not algebraic, so T4 does not apply (decision S10).
- `1 ≤ d`: at `d = 0`, `Unroll 0` asks for an *inner* proof, the top one is an outer one.

## 5. Hazards (R/06 §6, each "found by reading the code" there)

H1 sponge not ported; H2 inner verifier is not `Reference.verify` (Poseidon transcript, no
end-of-proof check); H3 `Accepts` checks neither `vk_repr` nor the decider; H4 truncated powers, a
bound only for two inputs (every truncated fold in the repository has two); H5 the sponge input
omits the key, lengths and arity (injective only at a fixed shape); H6 `from_dual_msm` overwrites
where the circuit adds; H8 `prev_acc` unconstrained at genesis (caught by the final check, about
`2^-128`); H11 one vk prefix for two keys is unsound and untyped; H15 no depth counter.

## 6. Changes with respect to the SPEC

- `batchErr` as written in SPEC §5.3 does not elaborate (`j` is inferred as `ℕ`). Core's compiled
  `batchErr` binds `j : Fin n` and reads `getD ↑j 0`, the same meaning as the former stand-in
  (its `batchWeights` is `if … then A.toArray else B.toArray`, equal to the stand-in's
  `(if … then A else B).toArray`). Phase 1 therefore deleted the stand-ins `batchWeights`,
  `batchErr`, `batchErr_powers` (a rename to Core's, listed REMOVED by `freeze.py check`).
- The `truncate` fibre count is **not** replaced by Core's `card_truncate_fibre_le`
  (`Core/Sampler.lean`): Core's `truncMult p numBits` reads `8 · b` bits for
  `b = ⌈⌈numBits / 8⌉ / 2⌉`, but `truncate` cuts the 32-byte `frToRepr`, so it keeps
  `8 · min b 32` bits (`truncate_eq_mod`). Counterexample to Core's lemma: `numBits = 1000`,
  a prime `2 ^ 256 < p < 2 ^ 257`; then `truncMult p 1000 = 1`, but `0` and `2 ^ 256` both
  truncate to `0`. The two agree for `numBits ≤ 512`, hence at the deployed 255.
- `Statements.DeferredCheckSound batchErr` is **false** for every `batchErr` with
  `batchErr 2 < p`, so `deferredCheckSound` does not imply it. It has no shape hypothesis;
  counterexample: `a₀` with left side `bases #[1, 1]`, `scalars #[1]`, `a₁` with left side
  `bases #[]`, `scalars #[0]`, both right sides `bases #[1]`, `scalars #[1]` (resp. empty), no
  fixed bases. Both inputs panic in `check` (sizes differ), but the fold's left side is
  `bases #[1, 1]`, `scalars #[1, 0·w]`, well sized, evaluating to `1`, so the fold passes for
  every `r`. A second reason: `numBits` is quantified inside while the bound `batchErr k` cannot
  depend on it, and at `numBits = 0` with truncation every weight but the first is `0`. Our T5
  adds `WellSized`, `NamesIn`, `truncate numBits 1 = 1` and lets the bound depend on `F`, `fc`;
  with those, its conclusion is the Statements form (take `bad` the set of passing scalars).
- The circuit relation in T6 is an abstract `Sat` (stand-in for `C.Satisfied #[] inst`).
- T6 is a measure bound on top of a deterministic inclusion (`ivc_bad_subset`); the per-level
  errors are probabilities given as hypotheses, as SPEC T6 says.

## 7. Work breakdown

| Lemma or group | Lean lines | Difficulty | Depends on | Status |
|---|---|---|---|---|
| Phase 1: Core's `batchWeights`, `batchErr`, `batchErr_powers`; `ncard_le_batchErr` | 60 | easy | Core/Batch | **done** (W1.H, `ncard_le_batchErr` proved) |
| `truncate_fibre_atMost` (with `truncate_eq_mod`) | 80 | medium | `frToRepr`, `lowDigits` | **done** |
| `check_iff_defect`, `defect_collapse`, `check_trivial` | 80 | easy | `kzgAcc_check_iff`, `msmSpecific_eq_prod` | **done** (W2.H1) |
| `eval_accumulateWithR`, `defect_accumulate(_two)` | 200 | medium | `accMapInsertAdd` induction | **done** |
| `eval_fromDualMsm` | 150 | medium | `processMsm` induction | open (`sorry`) |
| `atMost_foldBad`, `_two`, T5 and corollaries, Lemma B | 120 | easy-medium | dual functional, `AtMost.preimage` | **done** (W2.H2, phase 4); T5 closure has no `sorry` |
| `a3_atMost`, `a3_alpha_atMost` | 40 | easy | `a3_atMostOne` | **done** (W2.H2) |
| `ivc_unroll_core` (with `step_back`, `ivcInst_inj`) | 200 | medium | `accumulatorOk_asPublicInput_iff`, `fmt_inj` | **done** |
| `ivc_bad_subset`, `ivc_depth_bounded` | 120 | medium | `ivc_unroll_core`, measure union bounds | **done** |
| `unroll_reaches_genesis` | 60 | easy | none | **done** (W2.H2) |
| A satisfiable `StepRel` (genesis step) example | 80 | medium | `accumulate_cons` | **done** (`unitApp`, `oneAcc`) |
| `Statements.DeferredCheckSound` as stated | n/a | n/a | n/a | false (§6); needs a statement change |
| T6 hypotheses `hKS` (j ≥ 1) | n/a | open | hash-in-circuit heuristic, non-algebraic extractors | stays an assumption |
| `batchErr` for 3+ truncated weights | n/a | open | SPEC §10.1 | not needed: all truncated folds have 2 inputs |
