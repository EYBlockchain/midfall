# The extraction track: the pinned verifier, translated into Lean

The plan is `../docs/EXTRACTION-PLAN.md`; the decisions are in `../docs/PLAN.md` §3, from 133 on.

The Rust verifier at the pin (`proofs/src/plonk` and `proofs/src/poly` of `33281c58`) is changed by the
patch files of `patches/`, on a copy, until Charon and Aeneas translate it into Lean without an error. The
generated Lean is then proved equal to the Reference (`../Midfall/Reference`), one part at a time. The real
crates are never changed: the deployed contracts are the Rust generator's text, and the patched copy is used
only to be translated and tested.

## What is here

| Path | What |
|---|---|
| `apply.sh WORK` | Copies the workspace at the pin into `WORK/rust` (a git repository; the pin is its first commit) and applies `patches/*.patch` in order, one commit each. It stops at a patch that does not apply exactly. |
| `extract.sh WORK [OUT]` | Charon, then Aeneas, on `WORK/rust`; the Lean goes to `OUT` (default `WORK/lean`). It prints the counts of errors and `sorry` and the axioms Aeneas leaves, and fails on any error or `sorry`. The script's header says which flags and why. |
| `install.sh OUT` | Copies the output of `extract.sh` into `lean/`: `Types.lean`, `Funs.lean` and `FunsExternal.lean` (the template, as Aeneas wrote it) to `lean/Extracted/`, and both templates to `lean/templates/`. It never touches `lean/Extracted/TypesExternal.lean`, written by hand; when the types template changes, it says so and shows the difference, which then has to be carried over by hand. |
| `patches/` | The patches, below. |
| `rusttest/` | The stage-4 test: the corpus helper's `Judge::proof`, built against a tree given as an argument, on every recorded call of `corpus/plain-proofs` and `corpus/accumulator-proofs`. `rusttest/run.sh TREE WORK [KEY...]` rebuilds each key as the recording did, rebuilds each call's calldata, and compares the verdict with the recorded `rust.proof`; it fails on any difference. `src/recheck.rs` says how. |
| `lean/` | The Lake package of the Lean side, a package of its own so that the main build does not need the Aeneas download. `Extracted/Types.lean` and `Extracted/Funs.lean` are Aeneas's output for patches 01 to 05; `Extracted/FunsExternal.lean` the functions it could not translate: the 29 axioms of its template, of which the tuple's `eq` and `ne` are replaced by models (27 axioms are left); `Extracted/TypesExternal.lean` the models of the nine external types, written by hand in place of their axioms. `Equivalence/` holds the proofs: `Same.lean` (the relations), `Rules.lean` (Aeneas's arithmetic), `Permutation.lean` and `Expressions.lean` (the permutation slice), `Queries.lean` (the query lookup), `Evaluate.lean` and `Trash.lean` (the expression evaluator, the trash argument), `Gates.lean` (the gates). `lake build` there checks the proofs; `Checks.lean` prints their axioms, which `../tools/gates.py` reads (decision 148). |

## The tools

Under `../.toolchain/` (not in the repository):

- `aeneas-6aaefc2/`: Aeneas `nightly-2026.12.23-6aaefc2` with Charon 0.1.343 (decision 137); its
  `backends/lean` is the Lean library the generated code imports, prebuilt for Lean 4.36.0 and Mathlib
  `v4.36.0`, the versions of the main package (decision 135).
- `rustup-charon/`: the Rust that Charon needs, `nightly-2026-11-25`.
- Rust 1.90.0 (the pin's) for building the patched copy and its tests.

## The patches

Each changed function says, where it is changed, which pinned lines it replaces, the kind of the change and
why it computes the same thing. The kinds are those of the plan's §4.

| Patch | Kind | What | Why |
|---|---|---|---|
| `01-K1-commitment-traits` | K1 | `Guard<F, CS>` becomes `Guard<VP>`; `CommitmentReference` and `VerifierQuery` are generic in the commitment type, not in the scheme | the four traits and types referred to each other, a cycle Aeneas refuses |
| `02-K5-query-slots` | K5, K2, K4 | a `CommitSlot` number in each one-piece commitment, compared in place of `std::ptr::eq` (the Reference's `CommitSlot`); the query lists, the permutation and lookup reads and the linearization as loops; the linearization's `BTreeMap` as a sorted vector | Aeneas has no pointer equality, no iterator adapters, no `BTreeMap` |
| `03-K2-plonk-loops` | K2, K3, K8, K9, K10 | the rest of `plonk/` as loops (`parse_trace`, `verify_algebraic_constraints`, the identities, the lookup and trash arguments, the constraint system's helpers, `l_i_range`); `prepare_owned`, the body of `prepare` on owned columns; the order of the bounds; `CommitmentBounds`; `ParamsFromCircuit` and `GuardBatch`; `plonk::read_values` | decisions 140, 141, 142 and the K8 notes below |
| `04-K2-kzg-transcript` | K2, K4, K7 | the multi-open (`multi_prepare`), the query grouping, the MSM collapse, `truncate`, `lagrange_interpolate` and the transcript as loops; the grouping's `HashMap`, `BTreeSet` and `BTreeMap` as vectors; `H: TranscriptHash` on the methods of `Hashable` and `Sampleable` | decision 144 |
| `05-K1-kzg-engine` | K1, K2, K8 | `KzgEngine`, one trait of ours for the pairing, with an impl for every `MultiMillerLoop`; `MSM` and `DualMSM` generic in the field and the group; the bounds of `Query`'s types as the traits `QueryCommitment` and `QueryEval`; `pi_label`, the label `"π"`, as a function of its own (left opaque by `extract.sh`); `read_evals` in place of a call to `read_n`; `compute_inner_product` and `eval_polynomial_seq` as loops | decision 143; Aeneas refuses text that is not ASCII, and two bounds of one trait would give one Lean structure two fields of the same name |

**K8, `CommitmentBounds` (patch 03).** Aeneas names the field of each bound in the Lean structure of a trait
after the bound's trait. `PolynomialCommitmentScheme` has `Clone + Debug` itself and on its `Commitment`, so
its structure had two fields called `corecloneCloneInst`, which Lean refuses. The pinned bounds of
`Commitment` are now the supertraits of one trait, `CommitmentBounds<F>`, implemented for every type that has
them; Rust sees the same bounds.

**K8, `read_values` (patch 03).** Aeneas writes a call to a free function as its module path, so a call to
`crate::transcript::read_n` is `transcript.read_n` in Lean. Inside a function whose parameter is called
`transcript`, Lean reads that as a field of the parameter. The plonk code calls `read_n` through
`plonk::read_values`, whose parameter has another name.

**K8, `GuardBatch` and `ParamsFromCircuit` (patch 03).** A provided method is translated with its trait
even when nothing calls it. `Guard::batch_verify` needs `ExactSizeIterator::len` and `Iterator::zip` on
generic iterators, which Aeneas's Lean library does not model. `Params::downsize_from_circuit` brings in the
prover's `Circuit` trait. Each moves, with its pinned body, to a trait of its own with an impl for every
`Guard` or `Params`.

**K8, `Vec::insert` (patches 03 and 04).** An insert at the end is a push (Aeneas issue #1288).

## The order of the work

1. `apply.sh` and `extract.sh` until there is no error (stage 3).
2. The patched copy against the pin on the corpus's recorded calls and on changed proofs (stage 4): the
   corpus helper, built against `WORK/rust`, calls `prepare`, which the patch keeps as a wrapper of
   `prepare_owned`. **Result (2026-12-23), patches 01–04:** 784 of 784 recorded calls give the recorded verdict,
   and so does the pin itself (the control); every rebuilt key equals the recorded one. One text differs: on
   `ethereum-signature`, the pin's panic message "insertion index (is 24) should be <= len (is 22)" is the
   patch's "explicit panic" (K8 split of `Vec::insert`, K7). **Again with patches 01–05:** 784 of 784, the
   same panic text apart (`verifier.rs:223`); each patch applied in the tested tree has the patch id of
   its file. Not yet covered: changed proofs, and the `rust.accumulator` verdict.
3. The Lean package: the generated code compiles; the models; a run against the Reference (stage 5).
   **Result (2026-12-23), patches 01–05:** Aeneas translates the whole verifier with no error and no
   `sorry` (376 s); the package builds with Lean 4.36.0. The run against the Reference is not written yet.
4. The permutation argument proved equal to the Reference (stage 6). **Result (2026-12-23):** proved, with
   no `sorry`: `read_product_commitments`, both `evaluate` and `expressions`. The theorems, their axioms and
   their hypotheses are in the plan's §5; the hypotheses are decisions 146 and 147.
5. The query lookup proved equal to the Reference, with a model of the tuple's `==` (decision 149); it
   discharges the hypothesis `QueryIndexAs` of `expressions`.
6. The expression evaluator `evaluate_field`, and the trash argument's reads and identity, proved equal to
   the Reference (decision 150).
7. The gate terms of `partially_evaluate_identities_verifier` (the loops over the gates and their
   polynomials, and `first_simple_selector`) proved equal to the Reference's, whose gate step is named by
   a definition that `rfl` proves to be the Reference's (decision 151).
