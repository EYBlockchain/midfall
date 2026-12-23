# Plan: extract a patched Rust verifier with Aeneas, and prove it equal to the Reference

Written 2026-12-23, after the user's answers to a grilling (PLAN §3, decisions 133 to 137). It reopens the
track that decision 109 closed. `docs/AENEAS-PLAN.md` stays the record of the first attempt: its tables of
what the tools accept (§1.0, §1.3), of the differences between the two programs (§3) and its theorems (§4) are
used here and not repeated.

**Words.** *The Rust verifier*, *the port* (the Reference, `Midfall/Reference/`), *Charon*, *Aeneas*, *a model*
and *a dictionary* as in `AENEAS-PLAN.md`. *The patch*: the series of patch files of this plan. *The patched
crate*: a copy of the workspace at the pin `33281c58` with the patch applied. The real crates are never
changed.

## 1. The goal

**In the end:** the theorems `verify_same` and `gen_certified_extracted` of `AENEAS-PLAN.md` §4.3. The second
says that the deployed contract accepts exactly when the *translated patched Rust* accepts, outside the
events. The Reference stays the base of the generator's proofs (ADR 0006); `verify_same` joins the two.

**This plan's prototype:**

1. The whole patched verifier, from the proof's bytes to the verdict, goes through Charon, Aeneas and Lean,
   with no `sorry` and with every model listed.
2. The patched crate gives Rust's verdict on all 784 recorded calls (`corpus/plain-proofs`,
   `corpus/accumulator-proofs`), and on changed calls.
3. The extracted verifier, run in Lean, gives the Reference's verdict on the same calls.
4. One slice is proved equal to the Reference: the permutation argument (its reads, its evaluation, its
   expressions).

Then the user decides whether to go on to the whole proof.

## 2. Decisions from the grilling

| Question | Answer (user, 2026-12-23) | Consequence |
|---|---|---|
| How is the Rust changed? | **Patch files only** | `formal/extraction/patches/`, one file per change, each of a named kind (§4). A script applies them to a copy at the pin. Reviewers read the diff, not a second verifier |
| "Remove the generics" | **Flatten the traits** | Type parameters stay. The cyclic trait hierarchies are replaced by one small trait per role. In Lean the dictionaries are built from the Reference's mathematics (`Fr p`, any group `G₁`, the hash `H`), so the equality holds for every group, as the Reference does, with no axiom |
| Which Lean? | **Move the project to Lean 4.36.0** | Mathlib `v4.36.0` (`fc4f59e`, the commit Aeneas pins), ArkLib and VCVio at their `v4.36.0` tags, the vendored Yul semantics bumped. One Lean environment for the project, the extraction and the proofs |
| Prototype | **Whole extraction, one slice proved** | §1 |
| Downloads | **All approved** | §3, stage 2 |
| Trusted files that change for 4.36 | **Show the diff first** | the fingerprints are written only after the user has seen every changed line |
| Slice | **The permutation argument** | §5 |
| Merge | **Merge into the parent branch, ask before pushing** | §3, stage 8 |

**Decided by me, for veto (PLAN §3, decision 137):** Aeneas `nightly-2026.12.23-6aaefc2`, the newest build,
whose commit is the head of `main` on 2026-12-23; no bug report on Aeneas's public pages without the user's
yes; a tool bug on our path is worked around in the patch (kind K8) or in our own model, never by editing
the generated files.

## 3. Stages

| # | Stage | Done when | Stop and ask when |
|---|---|---|---|
| 1 | **Lean 4.36.** `lean-toolchain`, Mathlib, ArkLib, the Yul semantics; fix what breaks | the full check (`tools/gates.py`) passes except the fingerprints; the diff of the trusted files is shown to the user | a trusted file needs a change of *meaning*, not a rename |
| 2 | **Tools.** Aeneas and Charon of the nightly, Rust `nightly-2026-11-25`, all under `formal/.toolchain/` | Charon and Aeneas run on last time's wrappers (`prototype-extraction/rust/ex2.rs`, kept at commit a268dc8e since the prototypes left the tree) | – |
| 3 | **The patch** (§4), written in the order in which Charon and Aeneas refuse things | `extraction/apply.sh` makes the patched crate; it compiles with Rust 1.90.0 and with the nightly; Charon and Aeneas accept the whole verifier | the patch changes more than half of the verifier's lines (then the copy is a second port, `AENEAS-PLAN.md` §0) |
| 4 | **The link from the patched crate to the real one**: a Rust test that runs both on the recorded calls and on changed ones | the same verdict everywhere | a difference that the patch cannot explain |
| 5 | **The Lean package** `formal/extraction/lean`: the generated files, the models, the dictionaries; a runner | the extracted verifier gives the Reference's verdict on the recorded calls | – |
| 6 | **The permutation slice, proved** (§5) | theorems with Lean's three axioms (done; `expressions` also names five untranslated `Debug::fmt`, §5) | a proof passes 10 lines per line of Rust |
| 7 | **A gate.** `tools/gates.py` regenerates the extraction and compares, when the tools are present; otherwise it says "skipped" | done (decision 148): the build and the axioms on every check, the regeneration with `--regenerate` (on 2026-12-23 it gave the installed files byte for byte) | – |
| 8 | **Merge** into `claude/solidity-verifier-lean4-review-f84076`, through the session that has it checked out; the full check there | it passes | before any push |

Stages 1 and 2 are independent. Stage 3 needs 2; stage 5 needs 1 and 3.

## 4. The patch

**Where.** `formal/extraction/`:

- `patches/NN-kind-what.patch`: one change each, against the pinned workspace.
- `apply.sh`: copies the workspace at the pin (`git archive 33281c58`), applies the patches in order, and
  checks that each applies without fuzz.
- `README.md`: one line per patch: its kind, what it changes, why.

**The kinds of change.** A change of no kind on this list needs a written reason in the README.

| Kind | What | Example |
|---|---|---|
| K1 | **Flatten a trait.** A small trait of our own replaces a hierarchy whose associated types refer to each other. The real types implement it in the patched crate, so the patched crate still runs on real proofs | `PolynomialCommitmentScheme<F>` with `Guard<F, Self>`; `CurveAffine` with `CurveExt` |
| K2 | Iterator chain to a loop | `map`, `zip`, `chain`, `flat_map`, `fold`, `sum`, `max` |
| K3 | A closure that reads the transcript, to a loop | `(0..n).map(\|_\| transcript.read())` |
| K4 | A map to a sorted vector | `BTreeMap`, `HashMap` in the grouping and the linearization |
| K5 | Pointer equality to a slot number | `CommitmentReference::eq` |
| K6 | Rayon to the plain loop | `eval_polynomial`, `scale` |
| K7 | A panic's text dropped, the panic kept | `expect("…")` |
| K8 | Avoid a named tool bug, with its issue number | `Vec::insert` at index = length (#1288) |
| K9 | The entry point: the four calls of `test.rs:362-374` as one function | `verify_bytes` |
| K10 | Code of other builds removed: `cfg` blocks not in Nightfall's build | `solidity-verifier-trace` |

**The build.** Nightfall's: `truncated-challenges`, `keccak-transcript`, `committed-instances` (port-audit
F1). Not the dummy queries.

**What stays a model**, defined in Lean, not translated: Keccak (the Reference's hash parameter `H`), the
digest to a field element, the formats of points and scalars (`E.g1`, `hashableFr`), `msm_specific` (a sum),
the pairing (the Reference's `product`), and `verifier_params`.

## 5. The slice: the permutation argument

| Rust (`proofs/src/plonk/`) | The Reference | Theorem |
|---|---|---|
| `permutation/verifier.rs`, `read_product_commitments` | its permutation read | `SameM`: the same points, the same transcript |
| `evaluate` (common), `evaluate` (sets) | the reads of the evaluations | `SameM` |
| `permutation.rs`, `expressions` | the permutation's identities | `SameV`: the same list of field elements |

The relations `Same`, `SameV`, `SameM` are those of `AENEAS-PLAN.md` §4.1. The relation on transcripts ignores
the Reference's log.

**Result (2026-12-23): the slice is proved**, with no `sorry`, on the extraction of patches 01 to 05. The
theorems are in `extraction/lean/Equivalence/`; `lake build` in `extraction/lean` checks them.

| Theorem | File | Axioms (`#print axioms`) | Hypotheses |
|---|---|---|---|
| `read_product_commitments_same` | `Permutation.lean` | Lean's three | `ReadAs` (decision 146) |
| `VerifyingKey_evaluate_same`, `Committed_evaluate_same` | `Permutation.lean` | Lean's three | `ReadAs` |
| `expressions_same` | `Expressions.lean` | Lean's three, and five functions of `FunsExternal.lean` | `FieldAs`, `QueryIndexAs`, a size bound (decision 147) |
| `get_any_query_index_same`, `queryIndexAs` | `Queries.lean` | the same | `RelQueries`: the query lists (decision 149) |
| `expressions_same_of_queries` | `Queries.lean` | the same | `FieldAs`, `RelQueries`, a size bound |
| `evaluate_field_same` | `Evaluate.lean` | Lean's three | `FieldAs`, `EvalShape`, `RelExpr` (decision 150) |
| `trash_read_committed_same`, `trash_Committed_evaluate_same` | `Trash.lean` | Lean's three | `ReadAs` |
| `trash_expressions_same` | `Trash.lean` | Lean's three | `FieldAs`, `RelTrashArg` |
| `first_simple_selector_same` | `Gates.lean` | Lean's three | `RelSel`: the selectors |
| `gates_same` | `Gates.lean` | Lean's three | `FieldAs`, `RelGate`, a size bound (decision 151) |
| `partiallyEvaluateIdentities_eq` | `Gates.lean` | Lean's three | none: the Reference with its closures named, by `rfl` |

The five functions are the `Debug::fmt` of `str` and of the column kinds. The query lookup carries them in
dictionaries and never calls them; Aeneas declares them with their types and no body, they are functions,
not facts, and the theorems hold whatever they compute. The tuple's `PartialEq::eq`, which the lookup does
call, is a model (decision 149). The theorems are conditional: `ReadAs` stands for the transcript slice and
`FieldAs` for the field slice, neither proved; `QueryIndexAs` is discharged by `queryIndexAs`, so
`expressions_same_of_queries` assumes only data (`RelQueries`), the field and the size bound.

**The second slice, the query lookup (2026-12-23):** `get_any_query_index` and the three lookups it
dispatches to, proved against the Reference's `getAnyQueryIndex` and `findIdx?` (decision 149).

**The third slice, the expression evaluator and the trash argument (2026-12-23):** `evaluate_field`,
against `Expression.evaluate` with any closures of the verifier's shape (the gates' and the trash
argument's are shown to have it), and on top of it the trash argument's two reads and its identity
(decision 150). Its `queries` is left to the multi-open slice.

**The fourth slice, the gates (2026-12-23):** the loop over the gates and their polynomials and
`first_simple_selector` (`plonk/mod.rs` 662-668 and 726-733 of the patched crate, patch 03), against the
Reference's gate fold, named by `rfl` (decision 151). Started from the terms of the proofs before, Rust's
loop gives those terms followed by the Reference's `gateTerms`.

**Size, against the stop rule of stage 6** (10 lines of proof per line of Rust): `Expressions.lean` has 715
lines of Lean without comments for the 81 lines of `expressions` (8.8 a line); `Permutation.lean` 379 for
about 100 lines of `permutation/verifier.rs` (3.8 a line); `Same.lean` and `Rules.lean`, shared by every
slice, about 220 more. `Queries.lean` has 400 for the 43 lines of the four lookups (2123-2165 of
`plonk/circuit.rs`, 9.3 a line), under the rule but near it: the three kinds of column repeat the same
comparison, loop body and lookup, as three copies of about 80 lines each, which Lean's types keep apart.
`Evaluate.lean` and `Trash.lean` have 367 for 82 lines (`evaluate_field`, 34; the trash argument's reads,
28, and identity, 20): 4.5 a line.
`Gates.lean` has 301, of which 62 are the Reference written again with its closures named (no proof:
`rfl` checks it), so 239 for the 15 lines of the two loops and `first_simple_selector` and the four
accessors they call (`Gate::polynomials`, `queried_selectors`, `Selector::is_simple`, `index`, 12 lines):
8.9 a line, or 16 for the 15 lines alone, **over the rule** counted that way. The Rust is dense (two nested
loops, a call and a push in five lines), and the Reference computes in another order (all of a gate's
values, then the selector on each), so the loop invariants carry the terms before, the values so far and
the room left in Rust's vector. Of the 239, the two loops and the statement take 127, the selector 62,
the Reference's gate step and its two append lemmas 26, and the relations, imports and one `SameV` lemma
the other 24.

## 6. What is trusted afterwards, for the slice

- That the patch keeps the meaning: each change is of a named kind, and the patched crate gives Rust's
  verdict on every tested call. A test, not a proof.
- That Charon and Aeneas translate correctly, and that Aeneas's library describes Rust's.
- Our models (§4) and dictionaries. The dictionaries are Lean definitions from the Reference's mathematics,
  visible in the statements.
- The models of the external types, `extraction/lean/Extracted/TypesExternal.lean` (`Cursor`, `io::Error`,
  `HashMap`, `subtle`'s `Choice` and `CtOption`, …): written by hand in place of nine type axioms. The
  slice's theorems do not look inside them.
- The hypotheses of the slices' theorems (§5): until the slices they stand for are proved, the theorems
  say "if the transcript and the field behave as the Reference's, then …".
- The models of `Extracted/FunsExternal.lean`: the tuple's `PartialEq::eq` and `ne` (decision 149).

## 7. Risks

- **The move to 4.36 breaks many proofs.** Mathlib moved by a month. I count the errors after the first
  build and report them before fixing.
- **The Rust compiler crash under Charon at `verifier.rs:647`** (`AENEAS-PLAN.md` §1.0) may still be
  there with the newer nightly. Then the patch has to change that line.
- **The patch grows.** The first attempt's copy of `construct_intermediate_sets` was 2.5 times the
  original. The stop rule of stage 3 is there for that.
- **A tool bug gives wrong Lean without a warning** (`AENEAS-PLAN.md` §0). The run comparison of stage 5
  finds such bugs where the recorded calls reach them; the proofs of the slice find them there.
