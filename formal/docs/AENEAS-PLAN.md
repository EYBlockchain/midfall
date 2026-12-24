# Plan: prove that the translated Rust verifier and the Lean port give the same verdict

> **Closed on 2026-12-22, kept as a record.** The user decided against this track after reading the results (PLAN §3
> decision 109). Only step 1 of §0 was done: the comparison tests of the real Rust functions
> (`corpus/function-runs/README.md`). Nothing else here is planned, and the questions of §10 are no longer open.

Written 2026-12-22 for PLAN §3 decision 67, and revised the same day after the prototype of §8 was run.
The prototype was in `formal/prototype-extraction/`, which is kept at commit a268dc8e (`git checkout a268dc8e --
formal/prototype-extraction` restores it); its `run.sh` repeats it from the Rust sources in 40 s.
**What the prototype changed: the recommendation (§0), and the table of what translates (§1.0).**

**How to read the marks.** **Tried**: done in the prototype. **Fact**: read in the code or on a public
page, and the place is given.
**Judgement**: my opinion. **Unknown**: not checked, or not checkable without the tools.

**Words used.**

- *The Rust verifier*: `prepare` in `proofs/src/plonk/verifier.rs` and all it calls, then the check
  that no proof byte is left, then `Guard::verify`.
- *The port*: the Lean functions in `Midfall/Reference/`, written by hand from the Rust. Every
  theorem of this project speaks about the port.
- *Charon*: a program that runs the Rust compiler and writes the code in a simpler form.
- *Aeneas*: a program that turns Charon's output into Lean functions.
- *The extraction*: the Lean functions that the two programs produce.
- *A model*: a Lean definition, written by hand, of something that is not translated.
- *The copy*: a copy of some Rust files, changed so that the tools accept them. The real crates are
  never changed.
- *A dictionary*: the Lean record that stands for a Rust trait implementation. Aeneas passes it as an
  ordinary argument.

**The Rust read here is the pinned code. Fact:** `git diff --stat 33281c58 HEAD -- proofs circuits
curves` is empty, and `git status` is clean on those three folders.

Paths without a folder are relative to `proofs/src/`. Port paths are relative to
`Midfall/Reference/Exec/`.

## 0. The answer in short, and a challenge to the goal

**Recommendation (revised).** Do the track in this order, and do not try to translate the whole verifier now:

1. **First, comparison tests of the real Rust functions against the port** (§7, option F), for all functions
   of option C. This needs no new tool and covers the functions that the tools refuse.
2. **Then, equality proofs for the functions that translate without a change** (§7, option C1): about 235
   lines of Rust. Two of them are proved already.
3. **Then small copies only** (option C2): a function is copied only if a person can check the difference by
   eye, as for `read_n`, where one closure becomes a loop.
4. **The rest waits for the tools.** The wrappers in `prototype-extraction/rust/ex2.rs` are the test: run them
   on each new Aeneas release, and move a function to step 2 when it passes.

**Why not a large copy (Judgement, from trial T6).** The copy of `construct_intermediate_sets` has 154 lines
of code where the original has 62, and only 10 lines are the same. A proof that this copy equals the port
says something about the real Rust only through the test that compares the copy with the original. The same
test can compare the *port* with the original directly, and then the copy, the tools and the proof are not
needed. A chain is as strong as its weakest part. A copy is worth its proof only if the step from the original
to the copy is stronger than a test, that is, if the difference is small enough to be read.

**This is less than decision 67 asks for** ("the port is proved equal to an Aeneas extraction"). Only about a
tenth of the verifier (235 of 2,503 lines) can have that today. So the decision goes back to the user (§10,
question 2).

**What the track buys is less than it seems.** Decision 67 says that trust "moves from the port to
Aeneas's translation and to the models of library code". That is right, but the list is longer:

- **The real crate does not translate whole (Tried, §1.0).** `prepare` stops Aeneas at its signature and
  stops Charon in its body, where the Rust compiler itself crashes. So a copy is needed, and then a person's rewriting of Rust into simpler
  Rust stands where a person's rewriting of Rust into Lean stood. That is better, because both sides
  are Rust and can be run against each other millions of times. It is not nothing.
- **The tools have open bugs that give wrong Lean without a warning. Fact**, three examples open on
  2026-12-22: a loop that exchanges three `&mut` borrows gives the values back to the wrong ones
  (aeneas #1675); `Cell::set` is treated as if it changed nothing (#1525); the library's model of
  `Vec::insert` fails when the index equals the length, where Rust appends (#1288).
- **The last one is on our path. Fact, computed from the recorded keys:** `verifier.rs:408-412` inserts
  a 1 for each simple selector. In 7 of the 28 recorded keys an insert happens at index = length
  (17 of 125 inserts, among them 11 in `sha-preimage`). With Aeneas's model as shipped, the
  extraction would reject every valid proof for those keys. **Tried:** the translated loop fails there, where
  Rust gives `[5, 1]`.
- **Some of the verifier is not one Rust function. Fact:** the sequence `init_from_bytes`, `prepare`,
  `assert_empty`, `verify` is test code (`proofs/solidity-verifier/src/test.rs:362-374`). The crate has no
  function that decodes an accumulator from the public inputs; `readAcc` in the port is a definition.
- **Some stays outside for good:** `VerifyingKey::from_parts` (`plonk/mod.rs:223-280`), which hashes the
  `Debug` text of the constraint system; `blst`; Keccak; the Rust compiler.

**What it does buy (Judgement).**

- A second reading of the Rust, made by a machine that does not know the port. A wrong translation or
  a wrong model nearly always makes the equality proof *fail*, as with `Vec::insert`. It hides an error
  only if the port has the same one.
- This protection is lost for whatever we write ourselves to match the port. So the copy and the
  models must be written from the Rust and from its documentation, not from the port.
- The gain is largest for index arithmetic, grouping and long products, where a reader's eye tires.
  It is small for the order of reads, which the audit checked statement by statement and which the
  recorded runs exercise at once.

## 1. The boundary

### 1.0 What the tools accept today (Tried)

Each function was given to Charon, Aeneas and Lean without a change, unless the table says "copy".

| Function | Charon and Aeneas | Lean | Proved equal to the port |
|---|---|---|---|
| `compute_inner_product` | yes | yes | **yes** |
| `rotate_omega`, with `pow_vartime` of the crate `ff` | yes | yes | **yes**, for every `i32` |
| `read_n` | yes | **no**: closure, `map`, `collect` | – |
| `read_n`, copy: the closure as a loop | yes | yes | **yes**, if one read agrees |
| `Expression::evaluate` (ten closures), `Expression::degree` | yes | yes | not tried |
| `required_degree` (permutation), `evals_inner_product` | yes | yes | not tried |
| `get_advice_query_index`; `has_simple_selector_col` | yes, an error only in a `Debug` text; yes | yes, with models to write (`any`) | not tried |
| the loop that inserts ones (`verifier.rs:408-412`) | yes | yes | **no: it differs from Rust** (`Vec::insert`) |
| `l_i_range` | yes | **no**: `iter_mut`, `zip` | – |
| `l_i_range`, copy: loops, the inversion opaque | yes | yes | not tried |
| `construct_intermediate_sets` | **no**: internal error at `find` | – | – |
| `construct_intermediate_sets`, copy | yes | yes | no; run on 5,000 random inputs, 0 differences |
| `nb_parallel_lookups_per_chunk`, `num_chunks`, `chunk_by_degree`, `degree_batched_argument`, `ConstraintSystem::degree`, `blinding_factors` | **no**: a closure that returns an iterator | no | – |
| `lagrange_interpolate` | **no**: the same | no | – |
| lookup `expressions`, trash `expressions` | **no**: internal errors in closures | no; **yes, but with the function missing** | – |
| permutation `expressions` | **no**: the cyclic traits, through the key's type | – | – |
| `prepare`, signature only | **no**: the cyclic traits | – | – |
| `prepare`, with its body | **Charon stops**: the Rust compiler crashes at `verifier.rs:647` | – | – |

So 235 lines of the 2,503 to translate pass as they are: `evaluate` 106, the four query indices 40,
`required_degree` 34, `degree` 14, `evals_inner_product` 12, `compute_inner_product` 11, `rotate_omega` 9,
the insertion loop 5, `has_simple_selector_col` 4. (Of the four query indices one was tried; the other three
have the same text.)

### 1.1 Function by function

The column "Treatment" is the expectation from before the prototype. Where §1.0 says something else, §1.0 holds.

Sizes are lines of source from the signature to the closing brace, comments and test-only blocks
included. **Fact:** the ranges were computed from the files at the pin. "Copy" means: I expect the
real text to be refused, for the reason given (**Judgement**, unless §1.3 gives a page).

There are 86 functions: 74 translated (2,503 lines), 11 given by a model, 1 out of the configuration.

**Top level**

| Function | Place | Lines | Treatment | Why |
|---|---|---|---|---|
| `prepare` | `plonk/verifier.rs:659-696` | 38 | copy | its trait bounds are cyclic (§1.3, row 1) |
| `parse_trace` | `:24-231` | 208 | copy | the same; closures that read the transcript; `?` inside three nested loops (`:112-144`) |
| `verify_algebraic_constraints` | `:238-652` | 415 | copy, cut in four | the same; a 7-way `zip` with `flat_map`, `chain`, `filter_map` (`:580-647`) |
| `partially_evaluate_identities` | `plonk/mod.rs:488-608` | 121 | copy | arguments of type `impl Iterator<Item = impl Iterator<…>>`; 5-way `zip` |
| `compute_linearization_commitment` | `plonk/linearization/verifier.rs:45-104` | 60 | copy | `BTreeMap` with `entry`; vectors of references |
| `hash_into` | `plonk/mod.rs:283-290` | 8 | copy | cyclic bounds only |

**The key** (`plonk/circuit.rs` unless said)

| Function | Place | Lines | Treatment | Why |
|---|---|---|---|---|
| `Expression::evaluate` | `:907-1012` | 106 | **as is (tried)** | recursion, ten `&impl Fn` arguments |
| `Expression::degree` | `:1206-1219` | 14 | as is | recursion only |
| `has_simple_selector_col`, `num_simple_selectors` | `:1838-1847` | 8 | copy | `any`, `filter`, `count` have no model |
| `get_{advice,fixed,instance,any}_query_index` | `:2067-2109` | 40 | try as is | `return` inside one `for`: supported; `panic!` with text: row 11 |
| `phases` | `:2435-2439` | 5 | copy | `max`, `map` |
| `ConstraintSystem::degree` | `:2443-2468` | 26 | copy | `flat_map`, `filter_map`, `max` |
| `blinding_factors` | `:2472-2513` | 42 | copy | `map`, `sum`, `max` |
| `required_degree` (permutation, trash) | `plonk/permutation.rs:46-79`, `plonk/trash.rs:31-34` | 38 | as is, copy | the second has `map().max()` |

**The three arguments**

| Function | Place | Lines | Treatment | Why |
|---|---|---|---|---|
| `read_product_commitments` | `plonk/permutation/verifier.rs:27-61` | 35 | copy | `chunks`; a closure that reads the transcript |
| `evaluate` (common), `evaluate` (sets) | `:65-90`, `:94-141` | 74 | copy | the same; `while iter.next().is_some()` |
| `queries` (sets), `queries` (common) | `:145-182`, `:186-197` | 50 | copy | `rev().skip(1).flat_map`, returned iterators |
| permutation `expressions` | `plonk/permutation.rs:187-282` | 96 | copy | a lazy `chain` of `Option::map`, `skip`, `chunks` |
| `nb_parallel_lookups_per_chunk`, `degree_batched_argument`, `num_chunks`, `chunk_by_degree` | `plonk/logup.rs:223-238`, `241-270`, `316-319`, `326-337` | 62 | copy | `max`, `chunks` |
| lookup `expressions` | `plonk/logup.rs:400-482` | 83 | copy | closures that change a captured variable; `product`, `sum`, `swap_remove` |
| `read_multiplicities`, `read_commitment`, `evaluate`, `queries` | `plonk/logup/verifier.rs:53-69`, `77-110`, `118-168`, `173-211` | 141 | copy | transcript closures, returned iterators |
| trash `expressions`, `read_committed`, `evaluate`, `queries` | `plonk/trash.rs:58-88`, `plonk/trash/verifier.rs:22-38`, `42-62`, `66-74` | 78 | copy | `map`, `fold`; cyclic bounds |

**Domain, arithmetic, queries**

| Function | Place | Lines | Treatment | Why |
|---|---|---|---|---|
| `rotate_omega`, `get_quotient_poly_degree` | `poly/domain.rs:410-418`, `476-478` | 12 | as is | field operations and casts |
| `l_i_range` | `:448-473` | 26 | **copy (tried)** | `iter_mut().batch_invert()`, `zip(iter_mut())` |
| `compute_inner_product` | `utils/arithmetic.rs:81-91` | 11 | as is | `assert_eq!`, one `zip` loop |
| `evals_inner_product` | `:306-317` | 12 | **as is (tried)** | index loops |
| `eval_polynomial` | `:53-76` | 24 | copy | Rayon; the copy is the one-thread loop |
| `lagrange_interpolate` | `:172-226` | 55 | copy | `flat_map` over `iter_mut`, `windows`, `sort`, `mem::swap` |
| `inner_product`, `msm_inner_product` | `:263-273`, `275-299` | 36 | copy | `reduce`, `for_each`, `extend` |
| `powers`, `truncated_powers`, `truncate` | `:247-261` | 12 | copy | `iter::successors`; `BigUint` through a decimal string |
| `CommitmentReference::eq`, `as_terms`, `VerifierQuery::new`, `new_linear` | `poly/query.rs:120-132`, `148-163`, `185-197`, `208-232` | 67 | copy | `std::ptr::eq` (row 9) |

**The opening check**

| Function | Place | Lines | Treatment | Why |
|---|---|---|---|---|
| `multi_prepare` | `poly/kzg/mod.rs:321-574` | 254 | copy, cut in three | cyclic curve bounds; `for_each(MSMKZG::collapse)` over `iter_mut` |
| `construct_intermediate_sets` | `poly/kzg/utils.rs:37-133` | 97 | copy | `HashMap`, `BTreeMap<BTreeSet<usize>, usize>`, pointer equality |
| `compute_dummy_queries` | `:152-189` | 38 | **out** | compiled out in the build that Nightfall uses (port-audit F1) |
| `MSMKZG::{init, from_base, collapse, append_term, add_msm, scale, eval}` | `poly/kzg/msm.rs:38-146` | 54 | copy | `scale` uses Rayon; the rest is close to as is |
| `DualMSM::{new, verify, check}` | `:228-233`, `249-251`, `284-308` | 34 | copy | `check` calls the pairing, which is a model |
| `msm_specific` | `:163-191` | 29 | **model** | `unsafe`, `TypeId`, `transmute_copy`, `blst` |
| `verifier_params` | `poly/kzg/params.rs:313-321` | 9 | **model** | three points of G2; the port's `ParamsVerifierKZG.ofParams` |

**Transcript and accumulator**

| Function | Place | Lines | Treatment | Why |
|---|---|---|---|---|
| `init_from_bytes`, `squeeze_challenge`, `common`, `read`, `assert_empty`, `read_n` | `transcript/mod.rs:132-184` | 37 | copy | `Cursor`, `&mut impl Read`; the copy has the bytes and a position |
| Keccak `init`, `absorb`, `squeeze` | `transcript/implementors.rs:191-212` | 20 | **model** | calls `sha3`; the port has the hash as a parameter `H` |
| digest to field element: `sample_keccak_digest_be_mod_r`, `sample` | `:20-41`, `:339-341` | 25 | **model** | `BigUint`, parses the modulus from text |
| `to_input` and `read` for G1 and for `Fq` | `:284-334` | 37 | **model** | point and scalar formats of `blst`; the port's `G1Codec`, `hashableFr` |
| `Accumulator::check`, `Msm::eval` | `circuits/src/verifier/accumulator.rs:139-149`, `msm.rs:149-161` | 24 | copy | generic over `SelfEmulation`; `BTreeMap<String, _>` |

**Not in the table at all:** `from_parts` (§3, row 10), `EvaluationDomain::new` (`poly/domain.rs:37-142`; it
makes the key, the verifier only reads the result), and every block under
`cfg(feature = "solidity-verifier-trace")` (compiled out).

### 1.2 The good news in the shape of the code

**Fact:** the verifier is generic. `prepare<F, CS, T>` never names BLS12-381 or Keccak; they come in as
type parameters. **Fact:** Aeneas turns a trait into a Lean structure and passes the implementation as
an argument.

**Judgement, and the main design choice of this plan:** we do not need axioms for the field, the group
or the hash. We build the dictionaries ourselves, from the port's own mathematics: `Fr p` for `F`, the
abstract `G₁` for the points, the port's transcript with its hash parameter `H` for `T`. The models are
then Lean *values*, visible in the statement. The rule "only Lean's three axioms" can hold for the
extraction too.

**Tried, and it works.** The dictionary `frField p` is a definition of 40 lines, and each operation needs one
lemma, proved by `rfl`. The two theorems about the field, and the one about reads, use Lean's three axioms only.
One caution: an operation that the verifier does not need is given as "fails". If the Rust *did* use it, and
the port fails on the same input, the two would agree by accident. So the final list of such operations must
be checked against the translated text.

### 1.3 Constructs on the path, and what the tools do with them today

"At the chosen version" means Aeneas commit `5a392f4` (§2). Issue and pull-request numbers are those
of `AeneasVerif/aeneas` on GitHub, read 2026-12-22. All are open on that day unless said.

| # | Construct | On the path | Support, with the source |
|---|---|---|---|
| 1 | Traits whose associated types refer to each other | `PolynomialCommitmentScheme::VerificationGuard: Guard<F, Self>` and `Guard<F, CS: PolynomialCommitmentScheme<F>>` (`poly/commitment.rs:16-94`); `CurveAffine<CurveExt = E::G1>` and `CurveExt<AffineExt = …>` (`poly/kzg/mod.rs:141-142`, `624-625`) | **Fact:** a small example of this kind stops Aeneas with an internal error (#1493, also #1491). A comment there reports the same on another proof system's field traits. **Fact:** a public BLS12-381 extraction had to exclude `group::Curve` and `group::CurveAffine` for this reason (`verification/EXTRACTION.md` of `Beneficial-AI-Foundation/bls12_381`, 2026-10-19). **Judgement:** **Tried:** this stops `prepare` and permutation `expressions`; so, all functions with a `CS` parameter or a `VerifyingKey` |
| 2 | Replacing generics by the concrete types first (Charon's `--monomorphize`) | would avoid row 1 | **Fact:** "Aeneas generally doesn't support `--monomorphize`" (a maintainer, #1240, 2026-07-31). Not an option |
| 3 | Closures that change a captured variable, given to an iterator | every `(0..n).map(\|_\| transcript.read())`: `transcript/mod.rs:178-184`, `verifier.rs:155-212`, `351-376`, `379-439`; `logup.rs:400-482` | **Fact:** translated to Lean that does not type-check (#1576) |
| 4 | Generic code used at a type that holds a `&mut` | `iter_mut().zip(…)`, `iter_mut().for_each(…)`: `domain.rs:463-470`, `kzg/mod.rs`, `arithmetic.rs:275-299` | **Fact:** a documented limit (README; tracking issue #1215). `iter_mut` in a plain `for` works; with `enumerate` it does not (#1610) |
| 5 | Closures that only read | the ten arguments of `Expression::evaluate` | **Fact:** supported; the test file `closures.rs` of Aeneas has such cases. **Tried:** ten generic ones with recursion work (`evaluate`). But a closure that *returns an iterator* (`flat_map(\|e\| e.iter().map(…))`) stops Aeneas: "Can't end abstraction". No model can repair that |
| 6 | Iterator methods | about 75 `map`, 44 `collect`, 38 `zip`, 25 `chain`, 13 `flat_map`, 10 `fold`, and others (counted by text search in the ranges of §1.1) | **Fact**, from `Std/` and `ExtractBuiltinLean.ml` at the chosen version. Models exist for `next`, `zip`, `enumerate`, `rev`, `take`, `take_while`, `step_by`, `collect` into `Vec`. None found for `map`, `chain`, `flat_map`, `filter`, `filter_map`, `fold`, `skip`, `max`, `sum`, `count`, `position`, `find`, `any`, `for_each`, `reduce`, `successors`, nor for the slice methods `chunks` (only `chunks_exact`), `windows`, `sort`. Pull requests #1542, #1573, #1510 add `fold`, `map`, `chain`, `position`; none is merged |
| 7 | `return` or `?` inside nested loops | `verifier.rs:112-144` (three deep) | **Fact:** not supported in the inner loops (README). In one loop it works, but `break` in a `for` over a slice can fail (#1604) |
| 8 | `HashMap`, `BTreeMap`, `BTreeSet` | `kzg/utils.rs:37-133`, `linearization/verifier.rs`, `circuits/…/msm.rs`; also an unread field of `ConstraintSystem` (`circuit.rs:1678-1727`) | **Fact:** no model in the library, no open pull request found |
| 9 | `std::ptr::eq` | `poly/query.rs:120-132`: two single commitments are equal if they are at the same *address* | **Judgement:** cannot be expressed. Aeneas translates `&T` to the value, so the address is gone. The copy must carry a number for the place, as the port does (`CommitSlot`, `Query.lean`) |
| 10 | Vectors and slices of references | `Vec<&'com Commitment>`, `&[&[CS::Commitment]]` | **Fact:** `vec![x]` with a reference inside crashes (#1653); a plain `if` with a `&[&u8]` argument in scope fails (#1648) |
| 11 | Text in `panic!`, `expect`, `assert_eq!`; `format!` | about 48 `panic!`, `assert`, `unwrap`, `expect` in the ranges of §1.1; labels such as `"π".into()` | **Fact:** a string literal brings in an axiom from native evaluation (#1372). The copy drops the texts. Labels do not affect the verdict (`eq` ignores them) |
| 12 | Rayon | `arithmetic.rs:53-76`, `msm.rs:130-134` | **Fact:** concurrency is not supported (README). The copy uses the plain loop |
| 13 | `unsafe`, `TypeId`, `transmute_copy`, `blst` | `msm.rs:163-191` | **Fact:** unsafe code is not supported (README). A model |
| 14 | `Cell` in a thread-local | `kzg/mod.rs:31-64` | Out: only used with `fewer-point-sets`. **Fact:** the model of `Cell` is wrong (#1525), so it must stay out |
| 15 | `RefCell`, `dyn` | not on the path, as far as I read | **Fact:** calls through `dyn` are refused (#1500) |
| 16 | `std::io::Cursor`, `Read` | `transcript/mod.rs:109-176` | **Fact:** almost no model (`Std/Io.lean` is 213 bytes). Rewritten in the copy |
| 17 | Machine integers and casts | everywhere | **Fact:** supported, with overflow as a failure. See §3 row 1 |
| 18 | `cfg` features | §1.1 | **Fact:** Charon sees one build. See §3 row 8 |

## 2. The tools now

All **Facts** of this section were read on GitHub or on `static.rust-lang.org` on 2026-12-22.

### 2.1 Versions

| | Newest | **Chosen: release `nightly-2026.11.09-5a392f4`** | This project |
|---|---|---|---|
| Aeneas commit | `6aaefc2` (2026-12-20) | `5a392f4b80a4` (2026-11-09) | |
| Lean | 4.36.0 | **4.35.0** | **4.35.0** |
| Mathlib | `fc4f59e577fe` | **`56a005855ea1`** | **`56a005855ea1`** |
| Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, Cli, LeanSearchClient | | the same commits as ours | |
| Charon commit | `bea3fcc27f62` | `454586e9b770` (version 0.1.315) | |
| Rust used by Charon | nightly-2026-11-25 | nightly-2026-09-17 | 1.90.0 |

**The chosen release fits this project exactly. Fact:** Aeneas was on Lean 4.35.0 from 2026-10-15 to
2026-11-09. This is its last release there. Its Mathlib commit is ours, and so are all the shared
packages in `lake-manifest.json`.

**The price. Fact:** corrections made after 2026-11-09 are missing. **Judgement:** acceptable. The bugs
of §1.3 are open on the newest version too, so a newer one would not remove the copy.

### 2.2 One Lean project or two

**One Lean process, two packages (Judgement).** A new package in its own folder requires this project
by path and Aeneas by path. The theorem of §4 needs both in one environment, so an export between two
Lean versions would be a poor substitute. With equal versions no patch and no export is needed.

- Nothing in `Midfall.*` imports the new package, so our build and gates stay as they are.
- **Fact:** `import Aeneas` adds 15 axioms, nine of them from tests and native evaluation (#1516). Our gate
  `tools/AxiomWalk.lean` looks at what `Midfall.*` *uses*, so it is not affected. The new package gets the
  same check, with the same three axioms. Some native lemmas are marked for the simplifier (#1516), so the
  new package must switch them off.
- **Tried:** Aeneas, Mathlib, ArkLib and `Midfall.Proofs.Main` can be imported together: 13 s, no name clash.
- **Tried:** no Lake package and no clone is needed for a trial. A search path (`LEAN_PATH`) that names the
  compiled folders is enough, and nothing in this project's folders is written. The real track should still
  be a Lake package, so that its build is checked like the rest.

**Rules for using the tools, learned in the prototype.**

- **Three checks, not one.** Aeneas can end with exit code 0 and Lean can then refuse the file (`read_n`).
  Aeneas can report an error and Lean can accept the file, because the function is missing or is an axiom (trash
  `expressions`). A definition can contain `sorry`. So the gate checks: Aeneas's exit code, Lean's, no
  `sorry`, and the axioms of each theorem.
- **Unknown library items become axioms.** With `-split-files` they come in a separate file that we replace by
  definitions. The eight functions of the prototype needed 4 types and 3 functions.
- **Code of a dependency can be translated too**, with `--include`. `pow_vartime` of the crate `ff` is Rust's
  own text in our theorem, not a model.
- **`--start-from` takes no methods.** Each method needs a function of one line that calls it.

### 2.3 Downloads (approved by the user and done, 2026-12-22, in a scratch folder)

| What | Source | Size | Prebuilt for Apple silicon |
|---|---|---|---|
| `aeneas-macos-aarch64.tar.gz`, release `nightly-2026.11.09-5a392f4` | github.com/AeneasVerif/aeneas | 158.3 MB | yes |
| Rust `nightly-2026-09-17`: `rustc` 51.0, `cargo` 8.9, `rust-std` 30.5, `rustc-dev` 99.9, `llvm-tools` 26.8, `rust-src` 5.9, `miri` 1.6 | static.rust-lang.org, through `rustup` | 224.7 MB | yes |
| **Not needed (Tried).** `lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz`, the same release | github.com/AeneasVerif/aeneas | 67.5 MB | yes, its name says Darwin 24.6 |

- **Fact:** the first archive contains both programs. The release step copies Charon's release next to
  Aeneas (`flake.nix:154-178` at that commit). It also contains the Lean library with compiled files
  (`release.yml`, steps "Pre-compile Lean Library" and "Re-package Tarball").
- **Not needed:** OCaml, opam, nix, Mathlib, Lean 4.35.0 (installed), Rust crates (**Fact:** the sources
  of 312 crates, `ff`, `group`, `pairing`, `blst`, `rayon`, `sha3` among them, are in
  `.toolchain/cargo-home`; **Tried:** that is all the nightly build needs).
- **A warning to know:** Charon also tries to build Rust's own library from source, needs a crate that is not
  here (`wasip1`), and then goes on without. No trial was harmed. If a later one needs the texts of library
  functions, that is one more small download and one more question.
- **Judgement:** give `rustup` (installed) its own home folder in the scratch area, so that the user's Rust
  setup does not change. **Tried:** unpacked, the tool has 549 MB, the Rust nightly 1.1 GB,
  the whole folder 2.7 GB.

## 3. Where the two versions differ, and what connects them

The two texts will not look alike. The relation `Same` is defined in §4.1.

| # | Difference | In the extraction | In the port | What must be proved |
|---|---|---|---|---|
| 1 | **Integers** | `Usize`, `I32`, `U64`; `a + b` *fails* on overflow | `Nat`, `Int`; in a few places the wrap of a release build (`readFixedEvals`, `wrapI32`; port-audit F8) | for keys within the size bounds, no operation overflows, so the value is the `Nat` or `Int`. See 3.1 |
| 2 | **Failure** | three outcomes: `ok`, `fail`, `div` (does not end). A Rust `Result` sits *inside* `ok`: `ok (Ok a)`, `ok (Err e)` | `Except Fault`, with `Fault.error` and `Fault.panic site` | `ok (Err _)` and `fail _` both correspond to *some* fault; `div` never happens. See 3.2 |
| 3 | **Loops** | a `loop` combinator, or a recursive function with `partial_fixpoint` | `foldlM`, `mapM`, recursion on lists | one lemma per kind of loop: a loop over the items of a list is `List.foldlM` of its body |
| 4 | **Iterators** | a state and a `next` function, chained by adapters | a list | for each adapter: the items that it yields are `List.zip`, `List.reverse`, and so on. **Fact:** pull request #1573 contains such a predicate (`Yields`), not merged; ideas may be reused |
| 5 | **Mutable state** | `&mut T` becomes: take the old value, return the new one, sometimes also a function that puts a part back | `StateT Transcript`; new arrays | the state returned is the port's state. For a part put back: it changes only that part |
| 6 | **The transcript** | bytes, position, hash state | the same, and also a *log* of what was read, which Rust does not have | a relation on states that ignores the log. All reads advance both sides alike |
| 7 | **Field and group** | dictionary fields, each returning `Result`; Rust writes the group with `+` | `ZMod p` with Mathlib's operations; an abstract group written with `*` and `1` | one simplification lemma per dictionary field: `add x y = ok (x + y)`, and for points `add P Q = ok (P * Q)`. True by unfolding, because we build the dictionary |
| 8 | **Features** | one build only | `Features` and `dummyQueries` as values | the theorem has the hypotheses `F = Extracted.features` and `E.dummyQueries = false`. See 3.3 |
| 9 | **Accumulator** | `Accumulator::check` with ordered maps | `KzgAcc.check`, sorted arrays; `readAcc` has no Rust counterpart | equality for the check. Nothing can be proved about `readAcc`; it stays a definition to be read by a person |
| 10 | **The verifying key** | a record of the copy | a record with more freedom: `domain`, `csDegree`, `transcriptRepr` are free, column kinds are not typed (port-audit F2, F10) | a relation `RelKey` between the two records, and: a key that passes the generator's checks has a Rust counterpart |
| 11 | **Pointer equality** | equality of slot numbers in the copy | equality of `CommitSlot` | that the two numberings give the same groups. That slot equality is address equality is *not* proved: a person's argument about allocations, and a test |
| 12 | **Maps** | a list of pairs, or a sorted list, from our model | arrays and sorted lists | the lookups agree, and the order of `HashMap` iteration does not matter. **Fact:** the verifier iterates over a `HashMap` only to build the inverse map (`utils.rs:69-70`) |
| 13 | **Order of evaluation** | the order of the copy | the audit found the order of transcript operations and of checks equal | for reads: part of the same proof. For pure code: two failures in another order are still two failures, so `Same` does not see it |
| 14 | **What the port leaves out** | trace blocks, `debug_assert!` in `collapse`, the multi-threaded polynomial evaluation, the fast multi-exponentiation | sums | the first three: absent from the extracted build or from the copy. The last: the model `msm_specific = sum` is an assumption, as today |

### 3.1 Integers: why overflow does not spoil the theorem

**Fact:** the release profile does not check overflow; the debug build does. **Fact:** Aeneas's default is
the checked form. So the extraction describes the debug build.

- We prove that no overflow occurs for a key within the bounds. Then both builds behave the same, and the
  theorem covers both. **Fact:** the generator refuses keys whose counts add up to more than 2^15
  (`docs/COVERAGE.md`, conjunct `size`), so for the last theorem the bound comes from `gen H I = .ok A`.
- **Open:** `rotate_omega_same` needs the rotation to be an `i32`. I found no such bound in
  `Spec/Supported.lean` or `Spec/Input.lean` (text search). If there is none, the last theorem needs one
  more hypothesis on the key.
- Outside the bounds the two builds differ. Example: with more simple selectors than fixed columns, the
  release build wraps, reads past the end of the proof and returns an error; the extraction fails at once.
  Both reject here, but no general argument says so.

### 3.2 Failure: what the port distinguishes and we do not

- The port records *which* fault (`Error.opening`, or the site of a panic). The extraction has other
  names. We compare only "accepts" with "does not accept". This is all that `Reference.Accepts` uses.
- **Fact:** at the chosen version Aeneas's `Result` is not an ordinary inductive type. It is built on
  interaction trees, and one matches through a function `Result.match` (`Std/Primitives.lean`). So
  relations must be written with equations such as `x = .ok a`, not with `match x`.
- `div` is excluded by proof: every loop on the path runs over a finite list or range.

### 3.3 Features

**Fact** (port-audit F1): Nightfall builds the verifier with `truncated-challenges` and
`keccak-transcript`, and with the default `committed-instances`. The extraction uses these three and no
other. `poseidon--no-truncated-challenges` in the corpus is another build. It would need a second
extraction, or the copy can take the switch as an ordinary `bool` argument (**Judgement:** do that; it
costs one `if` at each place).

## 4. Theorems

Three were compiled and proved in the prototype, in the form that Aeneas's names give them:
`compute_inner_product_same`, `rotate_omega_same`, `read_n_same`. The others were not compiled, and their names
after `Extracted.` are my guess at what Aeneas prints.
Names of the port are real (**Fact**). `Fr p` is `ZMod p`.

### 4.1 The relation

```lean
/-- A Rust function that can return `Err`, against the port: both succeed with related values,
    or neither succeeds. `div` is not allowed. -/
def Same {α β ε : Type} (R : α → β → Prop)
    (x : Aeneas.Std.Result (core.result.Result α ε)) (y : Except Fault β) : Prop :=
  match y with
  | .ok b    => ∃ a, x = .ok (.Ok a) ∧ R a b
  | .error _ => (∃ e, x = .ok (.Err e)) ∨ (∃ e, x = .fail e)

/-- The same for a Rust function without `Err`. -/
def SameV {α β : Type} (R : α → β → Prop) (x : Aeneas.Std.Result α) (y : Except Fault β) : Prop :=
  match y with
  | .ok b    => ∃ a, x = .ok a ∧ R a b
  | .error _ => ∃ e, x = .fail e

/-- The same for a Rust function with a `&mut transcript` argument. `RelT` relates the two
    transcripts and ignores the port's log. -/
def SameM {α β ε : Type} (R : α → β → Prop)
    (x : ExtTranscript → Aeneas.Std.Result (core.result.Result α ε × ExtTranscript))
    (y : TranscriptM β) : Prop :=
  ∀ t u, RelT t u →
    match y.run u with
    | .ok (b, u') => ∃ a t', x t = .ok (.Ok a, t') ∧ R a b ∧ RelT t' u'
    | .error _    => (∃ e t', x t = .ok (.Err e, t')) ∨ (∃ e, x t = .fail e)
```

**Tried:** `SameV` and `SameM` were used as written, with one change: `SameM` relates two *results* and gets the
relation `RelT` as an argument, so the lemma for a loop can be used in the middle of a run.

### 4.2 One theorem per layer

```lean
-- Layer 1, arithmetic (the same shape for `lagrangeInterpolate` and the others). `frField p` is the
-- dictionary of `Fr p`; no other hypothesis.
theorem compute_inner_product_same (a b : Slice (Fr p)) :
    SameV (· = ·) (Extracted.compute_inner_product (frField p) a b)
      (computeInnerProduct a.val.toArray b.val.toArray)

-- Layer 2, the domain.
theorem l_i_range_same {d d'} (hd : RelDomain d d') (x xn : Fr p) (lo hi : I32) :
    SameV (fun v a => v.val.toArray = a) (Extracted.l_i_range (frField p) d x xn ⟨lo, hi⟩)
      (.ok (d'.lIRange x xn (intRange lo.val hi.val)))

-- Layer 3, the key. `Small cs'` bounds the counts, so that nothing overflows.
theorem blinding_factors_same {cs cs'} (h : RelCs cs cs') (hs : Small cs') :
    SameV (fun u n => u.val = n) (Extracted.blinding_factors cs) cs'.blindingFactors

-- Layer 4, grouping. `slotEq` compares slots, as the port does.
theorem construct_intermediate_sets_same {qs qs'} (h : RelQueries qs qs') :
    Same RelSets (Extracted.construct_intermediate_sets (frField p) qs)
      (constructIntermediateSets slotEq qs')

-- Layer 5, the identities: the same shape for `Permutation.expressions`, `Logup.expressions`,
-- `Trash.expressions`, then `partiallyEvaluateIdentities`.

-- Layer 6, reading.
theorem parse_trace_same {vk vk'} (h : RelKey vk vk') (hs : Small vk'.cs) (com inst) :
    SameM RelTrace (Extracted.parse_trace (dict E H) vk com inst)
      (parseTrace E.g1 Extracted.features vk' (toArr com) (toArr inst))

-- Layer 7, the opening check.
theorem multi_prepare_same {qs qs'} (h : RelQueries qs qs') :
    SameM RelDual (Extracted.multi_prepare (dict E H) qs)
      (multiPrepare E.g1 E.field Extracted.features false qs')

-- Layer 8, the accumulator check.
theorem accumulator_check_same {a a' fb fb'} (h : RelAcc a a') (hf : RelBases fb fb') :
    SameV (· = ·) (Extracted.accumulator_check (dict E H) a params fb)
      (KzgAcc.check a' params' fb')
```

### 4.3 The verdict, and the last theorem

`Extracted.verify_bytes` is a short function of the copy: the four calls of `test.rs:362-374`. It is ours,
because the crate has no such function.

```lean
/-- The extraction accepts the proof `π`: there are Rust values for the key, the inputs and the
    bytes, and the translated code returns `Ok(())` on them. -/
def ExtractedVerdict (S : Setting) (H : Halo2.Hash) (inst : Array (Fr r)) (π : Bytes) : Prop :=
  ∃ vk params i b, RelKey vk S.vk ∧ RelParams params S.params ∧ RelInst i inst ∧ RelBytes b π ∧
    Extracted.verify_bytes (dict S.E H) vk params i b = .ok (.Ok ())

theorem verify_same (S : Setting) (H : Halo2.Hash) (F : Features) (inst : Array (Fr r)) (π : Bytes)
    (hF : F = Extracted.features) (hd : S.E.dummyQueries = false) (hk : RustKey S.vk)
    (hc : RustConstants S.E) :
    ExtractedVerdict S H inst π ↔
      Reference.verify (Gₜ := S.Gₜ) S.E H F S.params S.vk inst π = .ok ()

/-- `Reference.Accepts` with the port's `verify` replaced by the extraction. -/
def ExtractedAccepts (S : Setting) (H : Halo2.Hash) (I : GenInput) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr r)), inst.size = I.ni ∧ ExtractedVerdict S H inst π ∧
    Reference.repack (Gₜ := S.Gₜ) S.E H (Features.of I.render) S.vk inst π = some cd ∧
    Reference.accumulatorOk S.E S.params S.vk I.config.accumulator inst

/-- The main theorem of the project, about the translated Rust code. -/
theorem gen_certified_extracted
    (S : Setting) (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call) (hg : gen H I = .ok A) (hl : Linked A W)
    (hS : S.Faithful I P) (hx : ¬ S.Excluded H I call.calldata)
    (hf : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase)
    (hF : Features.of I.render = Extracted.features) :
    Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ ExtractedAccepts S H I call.calldata
```

**Proof of the last one, in words.** `gen_certified` (`Midfall/Proofs/Main.lean:105`) gives the statement
with `S.RustAccepts`. `verify_same` replaces the one conjunct that differs. `S.Faithful` contains the
switch for dummy queries and `RustConstants`; `RustKey S.vk` should follow from `gen H I = .ok A`
(**Unknown**, §3.1).

**Which hypotheses are about library models.**

- As Lean hypotheses: none, if §1.2 works. The dictionaries are definitions. A reader must still agree
  that they describe Rust's field, group, hash and formats. `RustConstants` and `Faithful.codec` say a
  part of it, as today.
- `repack` and the excluded events are still defined with the port, because Rust keeps no log of its
  reads. So the port does not vanish from the statement: it still says which calldata encodes which
  proof. Its *verdict* does vanish.

### 4.4 The generator is not based on the extraction

The extraction does not take the place of the port, now or after the whole track (ADR 0006, decision 67). The
two stand side by side, joined by `verify_same`:

- **The final statement can change.** `gen_certified_extracted` speaks of the verdict of the translated Rust.
  A reader of that theorem no longer has to trust that the port says what Rust does.
- **The proofs do not change.** The existing proofs are about the port, and 34 files under `Midfall/Proofs`
  name its main functions. `gen_certified_extracted` follows from `gen_certified` and `verify_same`.

Why not replace it:

1. **It is not possible today (Tried).** `prepare` does not translate. A verifier made of a large copy would be
   another hand-written text (§0).
2. **The proofs need what the port has and Rust has not:** the log of what was read. It defines which calldata
   encodes which proof (`repack`) and the excluded events.
3. **The port is easier to reason about:** field elements, natural numbers and lists, where the extraction has
   machine words, iterator states and failures at every step. The proof that relates the two forms is needed
   in either case. With `verify_same` it is written once and stays apart from the algebra.
4. **The extraction changes with the tools and with the Rust text.** A new Aeneas version may print other
   definitions. Then only the equality proofs are repaired, not the project.
5. **Two independent readings of the Rust find errors.** With the port gone, an error of the tools, such as
   `Vec::insert`, would be harder to notice: nothing would disagree with it.

## 5. What is trusted afterwards

| | Today | After the whole track | After the recommended steps (F, C1, C2) |
|---|---|---|---|
| The port says what Rust does | trusted; audited line by line; tested on recorded runs | **no longer trusted** for the verdict | trusted, except for the translated functions |
| Charon and Aeneas translate correctly | – | **new** | new, for those functions |
| Aeneas's Lean library describes Rust's `std` | – | **new**; each model used is listed and tested | new, fewer models |
| Our models: maps, slots, dictionaries | – | **new** | new: maps, slots, field |
| The copy behaves as the real crate | – | **new**; recorded as a diff, tested against it | new, for those functions |
| The four calls that make up the verifier; `readAcc` | trusted | the same | the same |
| The key's parts are those that Rust computes | trusted | the same | the same |
| `blst` computes the group, the pairing and the point format; `sha3` is the chain's Keccak | trusted (`E`, `H`) | the same | the same |
| The `Fq` arithmetic is the field | trusted | the same | the same |
| `rustc` compiles correctly; its flags and features are those assumed | trusted | the same, for 1.90.0. Charon uses *another* compiler, nightly-2026-09-17: both must read the source alike | the same |
| Lean's kernel, three axioms | trusted | the same | the same |

**Judgement on the balance.** For the whole track, one trusted text of about 2,300 lines is exchanged for
two public tools, some 20 to 40 small models and a diff. The exchange is good only if the diff is small and
the tests against the real crate are strong. If more than about half of the lines must change, the copy
is in effect a second port, and most of the gain is gone.

## 6. How the proofs are made

**One relation, few rules.** All proofs use the relations of §4.1 and one lemma for each of: sequencing
(`do`), `?`, `if`, `match`, a loop over a slice, over a range, over two zipped slices, a transcript read, a
challenge, an index, `unwrap`, `assert`. About fifteen rules (**Judgement**), applied by a small tactic that
looks at the shape of the goal. This is the method of `docs/WP.md`, with two programs instead of one.

**Aeneas's own automation helps only in part. Fact:** its `step` tactic proves statements
`f x ⦃ r => … ⦄`, and such a statement is *false* when `f x` fails (`spec_fail`, `Std/WP.lean:103`). Our
relation must also cover "both fail". So `step` and `scalar_tac` are used where failure is impossible
(integer facts, index bounds, inner loops), and our rules for everything that can fail.

**Tried: the loop rules are short, the iterators are not.** Three rules for a loop (`loop_cont`, `loop_done`,
`loop_fail`) and an induction over what is left were enough for all three proofs. Most of the other lines are
facts that the library does not have: the next item of a slice, of a range, and of a reversed range of signed
integers; casts of negative numbers; the form "it returns some value" of the library's `⦃ … ⦄`. They are
reusable. Lean checks each proof in about 2 s.

**Order, and what several agents can do at once.** The relations, dictionaries and rules have one owner and
are fixed first. Then each function of layers 1 to 5 is independent. Layer 6 splits by argument (permutation,
lookup, trash). Layer 7 splits into the port's three phases. Only layer 8 and §4.3 wait for all.

**Long proofs.** Four functions are too long for one proof: `verify_algebraic_constraints` (415 lines),
`multi_prepare` (254), `parse_trace` (208), `partially_evaluate_identities` (121).

- The copy cuts them where the port already cuts: `readAlgebra`, `linearize`, `collectQueries`,
  `lagrangeTriple`; `phaseA`, `phaseB`, `phaseC`.
- If a function is translated as is, Aeneas's `#decompose` command can cut it inside Lean, with a proof
  that nothing changed. **Fact:** the command is described in arXiv 2609.15648 §5.3, and was
  in the release of 2026-10-30 (#1516 names its test module).
- **Judgement:** with these cuts no single proof should pass about 200 lines. The two at risk are
  `construct_intermediate_sets` (invariants on three maps) and `lagrange_interpolate` (nested loops with
  two exchanged buffers).

## 7. Alternatives

| | What | For | Against |
|---|---|---|---|
| A | The real crate as is, large parts opaque | nothing to trust about a copy | **Tried: impossible today.** Aeneas stops at the signature of `prepare`, Charon in its body |
| B | A copy of the whole verifier, with the changes recorded as a diff and tested | reaches the theorem of §4.3 | the largest effort. **After T6:** the copy is in large parts a second port, so the theorem would rest on tests (§0) |
| **C1** | **Functions that translate as they are** (§1.0) | a proof about the real text; no copy to trust; one can stop at any point | 235 lines only, and not the ones where an error is hardest to see |
| **C2** | Copies whose difference from the original can be read by eye | the same, with a short diff to trust | few functions: `read_n`, `l_i_range`, perhaps `blinding_factors`, `phases` |
| C3 | The other functions where a port error matters most, as large copies | a proof for all inputs, up to the copy | the link from the copy to the original is a test; F gives that link directly |
| D | hax, another tool | – | **Fact:** hax now recommends Charon and Aeneas for Lean (`cargo hax into lean`; its README, read 2026-12-22). Its own engine is called "legacy" there. So it is no independent choice |
| E | Not doing it | no cost; today's evidence stays | decision 67 asks for more |
| **F** | **Run the port and the real Rust functions on many random and changed inputs, function by function** | cheap; finds real differences; needs no new tool; needed for B and C anyway | tests, not proof |

**Recommendation: F first, then C1, then C2. Not C3 and not B before the tools accept more.**

**The functions where an error in the port would be hard to see** (called "the functions of option C"). All of
them go into F. Of these only `rotate_omega` and `Expression::evaluate`, `Expression::degree` are in C1:

| Function | Why an error in the port would be hard to see |
|---|---|
| `construct_intermediate_sets` | comparing commitments by value instead of by place rejects a valid proof of a recorded key, and the port's examples were first written that way (**Fact:** `CommitSlot` in `Query.lean`; `eqNatRefOld`, `fixtureShape_old_rejects_ok` in `Kzg/Utils.lean`) |
| `lagrange_interpolate` | nested loops, two buffers, an early return |
| permutation `expressions` | powers of `DELTA`, chunk boundaries, the last set |
| lookup `expressions` | products without one factor, a first helper treated apart |
| `degree`, `blinding_factors`, `num_chunks`, `chunk_by_degree`, `nb_parallel_lookups_per_chunk` | rounding; every opening position depends on them |
| `rotate_omega`, `l_i_range` | signs of rotations, the window of Lagrange values |
| `Expression::evaluate` | every gate goes through it |

**What connects a copy to the real code (B, C2, C3).**

1. *Files.* `formal/extraction/`: the unchanged files named by their path and hash at the pin, the changed
   functions, and the diff between them. A gate recomputes the diff and fails if it changed.
2. *Rules for changes.* Each change belongs to a named kind: iterator chain to loop; closure to its body;
   map to our map; address to slot number; Rayon to loop; cyclic bound removed; text of a panic removed.
   A change of no named kind needs a written reason.
3. *A test in Rust*, with compiler 1.90.0. It runs the real `prepare` and the copy on the same inputs and
   compares the verdict and the transcript position. **Fact:** the material exists: 698 calls for 18 keys
   (`corpus/plain-proofs`), 120 calls for 3 keys with an accumulator (`corpus/accumulator-proofs`), all
   with Rust's verdict. To these, add changes at every message of a proof, which is cheap in Rust.
   Functions that are private to the crate are reached through a test-only copy of the whole crate with
   wider visibility and nothing else changed. **Tried** for `construct_intermediate_sets`: 200,000 random
   lists of at most 8 queries, 65,531 of them refused by both, 0 differences, in under a second.
4. *A test in Lean.* The extraction is executable. Run it on the same calls. This also tests Charon,
   Aeneas and the models. **Tried:** it is fast enough for single functions (5,000 runs of the
   grouping function in about 2 s, not compiled).

**Precedents (Facts).** The curve25519-dalek verification keeps its changes in one diff against a tagged
version, and replaces iterator chains by `while` loops (`src-modifications.diff`, `extraction_notes.md` of
`Beneficial-AI-Foundation/curve25519-dalek-lean-verify`). For a Plonky3 folding step the authors wrote a
version without generics, because the original would not translate (arXiv 2605.30106). SymCrypt was verified
without changing its Rust (arXiv 2609.15648 §5.3), but it is code on arrays and machine words
(**Judgement:** unlike ours). I found no translation of a complete PLONK or halo2 verifier.

## 8. Stages

### Stage 0. The prototype: done, 2026-12-22

| Trial | Expected | Found |
|---|---|---|
| Installation, one import | risk of a clash of versions or names | no problem; the prebuilt files are accepted |
| T1. `prepare`: signature, unchanged | refused | **refused**, and worse: with the body the Rust compiler crashes |
| T2. `compute_inner_product`, unchanged | translates, provable | **proved** |
| T3. `rotate_omega`; `l_i_range` | the first translates, the second perhaps | **the first is proved**, with Rust's own power function; the second needs a copy |
| T4. `read_n`; then as a loop | the first refused by Lean | as expected; **the loop is proved** |
| T5. The insertion of ones | fails at index = length | **as expected: it fails where Rust appends** |
| T6. `construct_intermediate_sets`, copy | translates; the diff unknown | translates at the first attempt and agrees with the port; **but the copy is 2.5 times as long and 10 of 62 lines are kept** |
| T7. `Expression::evaluate` | unknown | **translates unchanged**, and so does `degree` |
| Added: the other functions of option C | copies | two more translate unchanged, nine are refused (§1.0) |

- **By the rules set before:** success (T2 and T4 proved, T6 agrees). Option A is dropped (T1 failed).
- **What the rules did not foresee:** that a copy can translate and agree, and still be worth little (§0).
- **What was not tried:** a proof about `evaluate` or `degree`; a proof about a copy with maps; a replacement of
  the wrong `Vec::insert`; the newest Aeneas version.

### Stages 1 to 3, and what waits

| Stage | Result, useful alone | Success test | Stop when | Main risk |
|---|---|---|---|---|
| **1. Comparison tests** (option F). Can start at once | a Rust program that writes inputs and outputs of the functions of option C, and a Lean runner that compares the port with them | 10,000 random inputs per function without an unexplained difference; every error planted in the port is found | a private Rust function cannot be reached even in a copy with wider visibility. Then compare only `prepare` as a whole | inputs that miss the interesting cases; use few points and commitments, so that repetitions are frequent |
| **2. Foundations and C1** | a Lake package with a gate; one theorem for each function of C1 | theorems with three axioms only; no copy except one-line wrappers and our own `insert` | a proof passes 10 lines per line of Rust | `evaluate`: ten closures and recursion |
| **3. C2** | `read_n`, `l_i_range`, and others with a short diff | each diff fits on one page and names its kind of change; the copy is tested against the original | the diff of a function passes a quarter of its lines. Then it stays in stage 1 only | the temptation to accept long diffs |
| *Waiting for the tools* | the wrappers of `ex2.rs` run on each Aeneas release that has our Lean version | a function moves to C1 when it passes the three checks of §2.2 | – | releases move to newer Lean versions; then either this project moves too, or the trial stays on `5a392f4` |
| *Not planned now: B* | `parse_trace_same`, `multi_prepare_same`, `verify_same`, `gen_certified_extracted` (§4) | | | |

## 9. Effort

**Measured in the prototype.** Lines of Lean without blank and comment lines.

| Proof | Rust lines | Lean lines | of these, reusable facts about iterators and integers |
|---|---|---|---|
| shared: dictionary, relation, loop rules | – | 91 | 91 |
| `compute_inner_product` | 11 | 57 | 24 |
| `rotate_omega` and `pow_vartime` | 9 + 14 | 122 | about 35 |
| `read_n` as a loop | 10 | 80 | 32 |

So 350 lines for 44 lines of Rust: **8 lines per line**, or 4 without the reusable part. These are small
functions, where the fixed cost weighs most. Generated Lean: 2,000 lines for the eight functions.

**How the older figures were got (Facts, then a Judgement).**

- The 74 functions to translate have 2,164 lines without blank and comment lines; the twelve of option C
  have 468 of them (counted by script). Roughly 300 of the 2,164 are trace-only and compiled out.
- SymCrypt: 16,680 lines of Rust, 30,253 generated lines of Lean, 206,907 written ones, of which 124,777
  are proofs (arXiv 2609.15648, Figure 4). That is 1.8 generated and 12.4 written lines per line of Rust.
  Its proofs go from bit operations to a standard. Ours go from one program to another with the same steps,
  so we should need fewer.
- In this project, `TranscriptLog.lean` and `TranscriptLogSized.lean` carry four facts through the whole
  port: 4,603 lines, 3,088 without comments, 270 theorems. That is about 2 lines per line of port, for
  something easier than equality.
- **Judgement:** 3 to 6 lines per line of Rust for B; 4 to 8 for C, whose functions are the harder ones.

| | Functions | Rust lines | Written Lean | Written Rust |
|---|---|---|---|---|
| Stage 0 (done) | 8, and 15 translations tried | 44 proved | 411, tests included | about 330 |
| Stage 1 (F) | 12 | – | 300 to 600 | 400 to 800 |
| Stage 2 (C1) | 11 more | about 215 | 900 to 1,700 | about 20 |
| Stage 3 (C2) | 3 to 6 | 60 to 120 | 300 to 900 | the copies |
| C3, for comparison | 9 | about 400 | 3,000 to 6,000 for the copies, which are longer | about 1,000 |
| B, for comparison | all others | about 1,400 | 6,000 to 11,000 | about 3,000 |

**Judgement:** the figures for C3 and B are higher than in the first version, because a proof is about the
lines of the copy, and the copy of T6 is 2.5 times as long as the original.

## 10. Questions for the user

1. *Answered: yes.* The two downloads of §2.3.
2. **Decision 67 asks that the port be proved equal to a translation of the Rust verifier. The prototype shows
   that this can be had today for about a tenth of it. May the track become: comparison tests for all the
   critical functions, proofs for those that translate unchanged or nearly so, and the rest when the tools
   accept it?** *Recommendation:* yes. The alternative is option B: 6,000 to 11,000 lines of proof about a
   rewritten verifier, whose equality with the real one is then only tested.
3. **May tool bugs be reported on Aeneas's public page?** *Recommendation:* yes. Three would help us: the crash
   of the Rust compiler under Charon, the closure that returns an iterator, and `Iterator::find`. Each with an
   invented example of a few lines that names neither the project nor its code, and each shown to you first.

**Decided here, for your veto:** stay at Aeneas `5a392f4` and do not move this project to a newer Lean for
this track; keep the rule of three axioms for the new package too; keep the port as the Reference verifier
(ADR 0006).

## Appendix. What was read, and what was not

- **Read here:** the Rust functions of §1.1; the definitions of `Midfall/Reference/`; `Spec/Setting.lean`;
  the main statement; PLAN decisions 67 and 68; ADR 0006; `port-audit.md`; `COVERAGE.md`; `corpus/*/README.md`.
- **Read on the web:** the pages named in the text. Of arXiv 2609.15648 only parts, of 2605.30106 only a
  summary.
- **Not found out:** how Aeneas treats a build with overflow checks off; whether later versions mended bugs that
  we met at the chosen one; the exact cause of the compiler crash at `verifier.rs:647`.
