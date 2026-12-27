# 15. The panic sites of `Reference.verify`, for T10 (`Statements.NoPanic`)

Research note, 2026-12-27. Read-only survey of the port; no file other than this one was changed.
"Read" means found by reading the code; "run" means confirmed by evaluating the port with
`lake env lean` on a scratch file (section 4).

## 0. Summary

`Statements.NoPanic` (`security/MidfallSecurity/Statements.lean:319-324`) says: for every `E` with
`EnvOk E F`, every `H`, `F`, `params`, every `vk` with `KeyShape vk F`, every `inst` and every
`π`, `verify E H F params vk inst π ≠ .error (Fault.panic site)`.

**As written, the statement is false.** Three independent reasons, each enough on its own:

1. **A proof can make the lookup denominator zero** (`plonk/logup.rs:460`, the known event A1).
   For every key with a lookup whose input reads an evaluation from the proof, a prover replays
   the transcript up to `β`, then writes that evaluation so that `f(x) + β = 0`. Rust panics
   there too. Cheap, deterministic, a real denial of service on the Rust verifier.
2. **2^31 or more public inputs** make the instance window of `plonk/verifier.rs:345-370`
   wrap (`max_instance_len as i32`), and the slice at `:370` panics. Rust panics too. Needs a key
   that queries the public-input column, which is every key that has public inputs.
3. **The statement quantifies over every hash `H`.** For a constant `H` every challenge is the same
   value `c`; then `x3 = x` (with `c < 2^128`, or with truncation off), and `x3 - x = 0` is
   inverted at `poly/kzg/mod.rs:479`, a panic in Rust too. At `H = keccak256` the same event needs
   `x3` to hit an opening point: about `2^-128` per try with truncation, so infeasible to find, but
   by counting such proofs almost surely exist, and no proof of their absence is possible without a
   model of Keccak.

Besides these, **`KeyShape` as written lets in keys on which every readable proof panics**: a
virtual selector or an unnumbered or out-of-range query in a gate, lookup or trash expression
(`mod.rs:532-536`, `logup.rs:422-426`, `trash.rs:70-74`), a permutation column with no query in the
current row (`circuit.rs:2074-2094`), a gate selector or a fixed query whose column has no
commitment (`linearization/verifier.rs:84`, `verifier.rs:640`), an advice query of a column that
does not exist (`verifier.rs:605`). The planner rejects all of these (`Gen.ProtocolPlan.of`:
`keyChecks`, `permQueried`, the lowering of every expression); `KeyShape`'s own docstring says that
these conditions are still to be added. They are not attacks: Rust's key generation cannot build
such a key.

Counts: 78 Rust panic sites lie on the call graph of `verify` (section 1 lists them, with the
Lean line of each). Of these, 16 are excluded by `KeyShape` or `EnvOk`, 38 by an earlier check or
an invariant of the same run, 21 only by a key condition that `KeyShape` does not carry yet, and
3 are reachable: 2 by choosing `π` or `inst`, 1 by choosing `H` (or, at Keccak, by an infeasible
grind). Another 24 code sites (construction, the accumulator, unused helpers) are not on the call
graph of `verify`. The rest of the 137 lines of `Midfall/Reference` that mention `Fault.panic` are
helpers that take the site as an argument (`atIndex`, `queryEvalsAt`, `i32Abs`, `listInsertAt`),
comments, known-answer checks, and the mirrors of two sites in the proofs of
`Exec/TranscriptLog*.lean`.

## 1. The call graph and the table

`verify` (`Midfall/Reference/Verdict.lean:88-94`) runs `Verifier.prepare` (`Exec/Verifier.lean:1108`)
with one proof, the committed instance `#[#[1]]` and the one public column `#[#[inst]]`, then
`assertEmpty` (an error, never a panic) and `DualMSM.check` (a `Bool`, never a panic).

    prepare
    ├─ parseTrace (Verifier.lean:148)
    │   ├─ shape checks (errors), hashInto, absorbs
    │   ├─ phase loop: tmReadN, tmSqueezeChallenge (no panic)
    │   ├─ LogupBatchedArgument.chunkByDegree (Circuit.lean:1016) ── nbParallelLookupsPerChunk, rustChunks
    │   ├─ Permutation.readProductCommitments (Permutation.lean:189)
    │   └─ readMultiplicities, readCommitment, Trash.readCommitted (no panic)
    └─ verifyAlgebraicConstraints (Verifier.lean:1052)
        ├─ readAlgebra (Verifier.lean:881): i32Abs, the instance window, computeInnerProduct,
        │   readFixedEvals (listInsertAt), the four `evaluate` reads (no panic)
        ├─ linearize (Verifier.lean:985)
        │   ├─ partiallyEvaluateIdentities (Verifier.lean:334)
        │   │   ├─ lagrangeTriple: blindingFactors (Circuit.lean:1588), lIRange, the :511 length check
        │   │   ├─ gates: Expression.verifierCallbacks (Circuit.lean:1729)
        │   │   ├─ Permutation.expressions (Permutation.lean:375): columnEval ── getAnyQueryIndex
        │   │   ├─ chunkByDegree again, Logup.expressions (Logup.lean:255)
        │   │   └─ Trash.expressions (Trash.lean:169)
        │   ├─ computeLinearizationCommitment (Linearization.lean:88) ── VerifierQuery.newLinear
        │   └─ collectQueries (Verifier.lean:774): atIndex, blindingFactors, Evaluated.queries
        └─ Pcs.kzg.multiPrepare = multiPrepare (Kzg/MultiOpen.lean:389)
            ├─ phaseA: addDummies (only if E.dummyQueries), constructIntermediateSets (Kzg/Utils.lean:153),
            │          buildQ (asTerms, evalsInnerProduct)
            ├─ phaseB: fEval (lagrangeInterpolate, evalPolynomial, the inversion of `den`)
            └─ phaseC: finalCom (collapse ── evalChecked), vCalc (innerProduct)

Classes. **(a)** excluded by `KeyShape` or `EnvOk` (field named). **(b)** excluded by an earlier
check of the same run, or by an invariant of the values the run builds (named). **(a✗)** not
excluded by `KeyShape` as written: it fires on every readable `π` for a key that satisfies
`KeyShape` but violates the named planner condition; not reachable for a key the planner accepts.
**(c)** reachable by choosing `π` or `inst` for a well-formed key. **(cH)** reachable by choosing
`H`. **(d)** unclear: none.

Paths are relative to `formal/` for Lean and to `proofs/src/` for Rust, unless they start with
another crate. The Rust source in this worktree is the pin `33281c58` (`git diff 33281c58 HEAD --
proofs/src` is empty).

### 1.1 Reached before any proof byte matters (static in the key)

| Rust site | Lean | Fires when | Class | Excluded by |
|---|---|---|---|---|
| `plonk/logup.rs:237` | `Exec/Circuit.lean:960` | a lookup's inputs all have degree 0 | (a) | `TraceKey.chunks` (parseTrace), `KeyShape.blinding` (via `cs.degree`) |
| `plonk/logup.rs:329` | `Exec/Circuit.lean:907` (via `:1019`) | `chunks(0)` in `chunk_by_degree` | (a) | `TraceKey.chunks` |
| `plonk/logup.rs:318` | `Exec/Circuit.lean:998` | `chunks(0)` in `num_chunks` (inside `blinding_factors`) | (a) | `KeyShape.blinding` (`blindingFactors = .ok b`) |
| `plonk/circuit.rs:2510` | `Exec/Circuit.lean:1607` | blinding factors above `i32::MAX` | (a) | `KeyShape.blinding` |
| `plonk/permutation/verifier.rs:45` | `Exec/Permutation.lean:195` | `cs_degree - 2 = 0` | (a) | `TraceKey.degree` (`3 ≤ csDegree`) |
| `plonk/permutation.rs:237` | `Exec/Permutation.lean:385` | the same, in `expressions` | (a) | `TraceKey.degree` |
| `plonk/verifier.rs:348` | `Exec/Verifier.lean:708` (via `:919`) | an instance rotation of `i32::MIN` | (a) | `TraceKey.rotations` (all 0, so `minRot = 0`) |
| `plonk/verifier.rs:366` | `Exec/Verifier.lean:942` | an instance query of a column past the public ones | (a) | `TraceKey.instances` (index `< 2`) with the one public column `verify` passes |
| `plonk/verifier.rs:410` | `Exec/Verifier.lean:697` (via `:748`) | `Vec::insert` past the end, while back-filling the simple-selector evaluations | (a) | `TraceKey.counts` (first conjunct: one evaluation read per non-simple fixed query), after the `:400` error check |
| `plonk/mod.rs:511` | `Exec/Verifier.lean:304` | `l_i_range` returns the wrong number of values | (b) | `lIRange` is a `zipWith` over the rotations: one value per rotation |
| `poly/kzg/mod.rs:349` | `Exec/Kzg/MultiOpen.lean:123` | a dummy query indexes past the queries | (a) | `EnvOk.dummy` (the pass does not run) |
| `poly/kzg/utils.rs:156`, `:160`, `:168` | `Exec/Kzg/Utils.lean:269`, `:272`, `:281` | `compute_dummy_queries` | (a) | `EnvOk.dummy` |

### 1.2 Reached after the reads: the identities and the queries

| Rust site | Lean | Fires when | Class | Excluded by |
|---|---|---|---|---|
| **`plonk/verifier.rs:370`** | **`Exec/Verifier.lean:953`** | **the instance slice overruns the Lagrange window** | **(c)** | **reachable: `inst.size ≥ 2^31` (§2.2)** |
| `utils/arithmetic.rs:83` | `Exec/Arith.lean:197` | `compute_inner_product` lengths differ | (b) | the `:370` check just before makes the slice exactly `col.size` long |
| `plonk/mod.rs:532` | `Exec/Circuit.lean:1733` | a virtual selector in a gate | (a✗) | `QueriesConsistent` (`readable`: no `.selector` node); planner: lowering `CError.expr` |
| `plonk/mod.rs:533`, `:534`, `:535` | `Exec/Circuit.lean:1699`, `:1702` | a gate query with no index, or an index past the evaluations | (a✗) | `QueriesConsistent` (`namesQuery`), with `TraceKey.counts` for the fixed case |
| `plonk/mod.rs:536` | `Exec/Circuit.lean:1739` | a gate challenge past `numChallenges` | (a✗) | `QueriesConsistent` (challenge declared) |
| `plonk/circuit.rs:2074`, `:2084`, `:2094` | `Exec/Circuit.lean:1290`, `:1298`, `:1306` (via `Permutation.lean:324`) | a permutation column with no query at `Rotation::cur` | (a✗) | planner `permQueried` (`PlanError.permutationQuery`) |
| `plonk/permutation.rs:246`, `:266` | `Exec/Permutation.lean:141` (via `columnEval`, `:321`) | advice evaluation index past the end | (b) | the index is a position in `adviceQueries`, and one evaluation is read per advice query |
| `plonk/permutation.rs:249`, `:269` | same | fixed evaluation index past the end | (a) | `TraceKey.counts`: after the back-fill there is one fixed evaluation per fixed query |
| `plonk/permutation.rs:252`, `:272` | same | instance evaluation index past the end | (b) | one instance evaluation per instance query |
| `plonk/permutation.rs:225` | `Exec/Permutation.lean:400` | a set but the last has no `last_eval` | (b) | `Committed.evaluate` reads a `last_eval` for every set but the last, and the zip skips the last |
| `plonk/permutation.rs:240` | `Exec/Permutation.lean:141` (via `:406`) | chunk index past the sets | (b) | `n ≤ sets.size` by the `min` |
| `plonk/logup.rs:422` | `Exec/Logup.lean:136` | a virtual selector in a lookup expression | (a✗) | `QueriesConsistent` |
| `plonk/logup.rs:423`-`:426` | `Exec/Logup.lean:109`, `:119` | as `mod.rs:533`-`536`, in a lookup | (a✗) | `QueriesConsistent` |
| `plonk/logup.rs:443` | `Exec/Logup.lean:231` | `swap_remove(0)` of an empty vector | (b) | the vector is the evaluation of a one-element list |
| **`plonk/logup.rs:460`** | **`Exec/Logup.lean:287`** | **`f_j(x) + β = 0` for an input of a chunk** | **(c)** | **reachable by `π` (§2.1); event A1** |
| `plonk/trash.rs:70` | `Exec/Trash.lean:111` | a virtual selector in a trash expression | (a✗) | `QueriesConsistent` |
| `plonk/trash.rs:71`-`:74` | `Exec/Trash.lean:87`, `:95` | as `mod.rs:533`-`536`, in a trash argument | (a✗) | `QueriesConsistent` |
| `plonk/linearization/verifier.rs:84` | `Exec/Linearization.lean:96`, `:121` | a gate's first simple selector names a column with no fixed commitment | (a✗) | planner `keyChecks` "fixed commitments" with `QuotientReadable.selectors`; `KeyOf.fixed` |
| `poly/query.rs:217`, `:222` | `Exec/Query.lean:189`, `:191` | `new_linear` lengths differ | (b) | points, scalars and labels are built in lockstep (`Linearization.lean:104-128`) |
| `plonk/verifier.rs:605` | `Exec/Permutation.lean:141` (via `Verifier.lean:801`) | an advice query of a column past `numAdviceColumns` | (a✗) | planner `keyChecks` "advice queries" |
| `plonk/verifier.rs:606` | same (via `:802`) | advice evaluation by query position | (b) | one evaluation per advice query |
| `plonk/verifier.rs:616` | same (via `:809`) | committed instance by column | (b) | guarded by `index < nbCommitted = 1 = committed[0].size` (`EnvOk.committed`) |
| `plonk/verifier.rs:617` | same (via `:810`) | instance evaluation by query position | (b) | one evaluation per instance query |
| `plonk/verifier.rs:640` | same (via `:838`) | a fixed query of a column with no commitment | (a✗) | planner `keyChecks` "fixed queries" and "fixed commitments" |
| `plonk/verifier.rs:641` | same (via `:840`) | fixed evaluation by query position | (a) | `TraceKey.counts` (one fixed evaluation per fixed query after the back-fill) |
| `plonk/permutation/verifier.rs:161`, `:167`, `:173`, `:177` | `Exec/Permutation.lean:141` (via `:278`-`:287`) | product commitment or set index past the end | (b) | `Committed.evaluate` makes one set per product commitment |
| `plonk/permutation/verifier.rs:178` | `Exec/Permutation.lean:289` | `last_eval` missing on a set but the last | (b) | as `permutation.rs:225` |

### 1.3 The multi-open (`multi_prepare`)

| Rust site | Lean | Fires when | Class | Excluded by |
|---|---|---|---|---|
| `poly/kzg/utils.rs:55`, `:96`, `:103`, `:104`, `:107`, `:112` | `Exec/Kzg/Utils.lean:175`, `:206`-`:218` | a lookup into the maps `construct_intermediate_sets` just built | (b) | each map is populated from the same query list in the pass before |
| `poly/query.rs:154` | `Exec/Query.lean:158` | `as_terms` of a `Linear` with lengths that differ | (b) | the only `Linear` is made by `newLinear`, which checks the lengths |
| `poly/kzg/mod.rs:386` | `Exec/Kzg/MultiOpen.lean:173` | a set index past the point sets | (b) | `pass3` sets every set index from the list of sets |
| `poly/kzg/mod.rs:391` | `Exec/Kzg/MultiOpen.lean:184` | more evaluations than x1 powers in a set | (b) | `q_coms` and `q_eval_sets` are pushed together, so the sizes are equal |
| `utils/arithmetic.rs:310`, `:313` | `Exec/Arith.lean:384`, `:391` | `evals_inner_product` of an empty or ragged set | (b) | every set has a commitment, and every commitment of a set has one evaluation per point |
| `utils/arithmetic.rs:173`, `:182`, `:218`, `:219` | `Exec/Arith.lean:285`, `:291`, `:262`, `:264` | the shapes inside `lagrange_interpolate` | (b) | points and evaluations of a set have one length; the product loop adds one coefficient per point |
| `utils/arithmetic.rs:177` | `Exec/Arith.lean:287` | two equal points in a set | (b) | `construct_intermediate_sets` deduplicates the points by value (`Utils.lean:170-171`), so a set never holds one value twice; a commitment queried twice at one point is the error `DuplicatedQuery` (`Utils.lean:176-177`). At `x = 0` all points coincide, and a commitment queried at two rotations gets this error, not a panic |
| `utils/arithmetic.rs:62` | `Exec/Arith.lean:182` | `div_ceil` by 0 threads | (b) | `numThreads = 1` (`MultiOpen.lean:101`) |
| **`poly/kzg/mod.rs:479`** | **`Exec/Kzg/MultiOpen.lean:214`** | **`x3` equals a point of a set** | **(cH)** | **reachable by choosing `H` (§2.3)** |
| `poly/kzg/msm.rs:142` | `Exec/Kzg/Msm.lean:161` (via `MSMKZG.collapse`, `Msm.lean:179`, from `collapseSkip1`, `MultiOpen.lean:221`) | scalars exactly `[1]` and no base | (b) | every MSM the run builds is `MSMKZG.Wf` (scalars and bases in lockstep) |
| `utils/arithmetic.rs:272` | `Exec/Arith.lean:359` (via `vCalc`) | `inner_product` of an empty zip | (b) | the list is `q_evals_on_x3 ++ [f_eval]`, never empty, with as many powers |

### 1.4 Not on the call graph of `verify`

| Rust site | Lean | Why not reached |
|---|---|---|
| `plonk/circuit.rs:1340`, `:1377`, `:1414` | `Exec/Circuit.lean:592`, `:604`, `:618` | `Expression` `+ - *`, called only by `replaceSelectors` (key construction) |
| `plonk/circuit.rs:2166`, `:2176`, `:2216`, `:2219` | `Exec/Circuit.lean:1447`, `:1467`, `:1361`, `:1364` | `directly_convert_selectors_to_fixed` (key construction; only KATs call it) |
| `plonk/circuit.rs:1637`, `:2035` | `Exec/Circuit.lean:797`, `:1253` | `Gate::constraint_name`, `query_advice_index` (construction, diagnostics) |
| `poly/domain.rs:53`, `:98`, `:117` | `Exec/Domain.lean:136`, `:154`, `:185` | `EvaluationDomain::new`: the key carries the domain; only KATs call it |
| `poly/commitment.rs:88` | `Exec/Pcs.lean:74` | `Guard::batch_verify`, unused |
| `poly/kzg/msm.rs:286` | `Exec/Kzg/Msm.lean:299` | `DualMSM.verify`; `verify` inlines the `Bool` `check` |
| `circuits/src/verifier/msm.rs:88`, `:118`, `:153`; `curves/src/msm.rs:461`; `circuits/src/verifier/accumulator.rs:105`, `:110`, `:114`, `:232` | `Exec/Accumulator.lean:488`-`818` | the accumulator check, a separate conjunct of `Accepts` (`AccumulatorVerdict.lean`), not part of `verify` |
| `plonk/logup.rs:460` (copy) | `Reference/ZeroSafe.lean:90`, `:260` | the zero-safe twin `prepareVia`, not `verify` |
| `poly/kzg/mod.rs:349`, `plonk/verifier.rs:366` (mirrors) | `Exec/TranscriptLog.lean`, `TranscriptLogSized.lean` | proof terms that mirror the two sites, not code |

The Rust verifier also has two `invert().unwrap()` that the port omits with evidence
(`Exec/Verifier.lean:672-684`): `verifier.rs:311` (cannot fail) and `verifier.rs:450`, which panics
when `x^n = 1` (event A2), but only in a build with the cargo feature `solidity-verifier-trace`
(`proofs/Cargo.toml:119`, off by default). The port models the build without it; in a build with
it, A2 is a fourth reachable panic (by `H`, or at Keccak with probability about `n / r` per try).

## 2. The reachable sites

### 2.1 `plonk/logup.rs:460`: a lookup denominator of zero, by the proof

*Where.* `Exec/Logup.lean:283-287` (`expressions`, the loop over the chunks): for every input
`f_j` of a chunk the verifier inverts `f_j(x) + β`, and a zero raises
`Fault.panic "proofs/src/plonk/logup.rs:460"`. Rust at the pin, `proofs/src/plonk/logup.rs:460`:
`.map(|f| product * f.invert().unwrap())`, a real panic (`CtOption::unwrap` on zero), in debug and
in release builds.

*Recipe.* Any key with a lookup whose compressed input `f = Σ θ^(w-i) e_i` depends on an
evaluation the proof supplies (every lookup on advice, fixed or committed-instance columns). The
order of the transcript does the rest: `θ` and `β` are squeezed in `parseTrace`, right after the
multiplicity commitments; the evaluations are read later, in `readAlgebra`, after `x`.

1. Write any valid points for the advice and multiplicity commitments; replay the transcript to
   get `θ` and `β` (the verifier's own `parseTrace` does it).
2. Write any valid points for the rest of the first round and the quotient limbs.
3. Write the evaluations; for one evaluation `e*` that enters `f` with a non-zero coefficient `c`,
   write `e* := (-β - rest) / c`, where `rest` is the part of `f(x)` that the other evaluations
   give. For an input that is one advice column at the current row, `f(x) = a(x)` and the
   recipe is `a(x) := -β`.
4. Anything after that: the run stops in `linearize`, before the multi-open reads a byte more.

*Consequence.* `verify` returns `Fault.panic "proofs/src/plonk/logup.rs:460"` (run, §4: the toy key
with a gate and a lookup, the honest proof with its 8th message replaced by `-β`). The proof is
not accepted, so this is no soundness issue; it is a denial of service on every Rust caller that
runs `verify_proof` on untrusted bytes, at the cost of one transcript replay. This is the known
exclusion A1: `Spec/Exclusions.lean` (`LookupZeroDenominator`, `verify_of_lookupPanic`, which
already shows that a panic of `linearize` is a panic of `verify`), and
`Proofs/Algebra/Stages/QuotientV/Linearize.lean` (`linearize_panics_iff`: under `QComp` the
linearization panics exactly when `SomeDenominatorZero`). What is new here is only that T10 as
written does not exclude it.

*Narrowest hypothesis that excludes it.* A hypothesis on the run, not on the key: the event A1
does not happen on `(H, inst, π)`, for instance "for the `(tr, alg)` that `runUpToAlgebra E H F vk
inst π` returns, `¬ SomeDenominatorZero vk tr alg`". No hypothesis on `E`, `F` or the key excludes
it short of "the key has no lookup".

*Found by:* reading `Exec/Logup.lean:287` against `logup.rs:460`, and the order of the squeezes in
`parseTrace`; confirmed by a run.

### 2.2 `plonk/verifier.rs:370`: 2^31 public inputs, by the instance

*Where.* `Exec/Verifier.lean:912-953` (`readAlgebra`). The Lagrange window is
`[-maxRot, asI32 maxInstanceLen + |minRot|)`; `asI32` is Rust's `as i32`, which wraps. With the
rotations all 0 (`TraceKey.rotations`), the window is `[0, inst.size)` when `inst.size < 2^31`,
empty when `2^31 ≤ inst.size < 2^32`, and `inst.size mod 2^32` long beyond. The slice of
`inst.size` values out of it then has fewer values than `inst`, and the check at `:952-953` raises
`Fault.panic "proofs/src/plonk/verifier.rs:370"`. Rust at the pin, `proofs/src/plonk/verifier.rs:345-370`:
`max_instance_len as i32` truncates, the range `0..i32::MIN` is empty, `l_i_range` returns an
empty vector, and `&l_i_s[offset..offset + instances.len()]` panics (slice index out of range).
A real panic, in debug and in release builds (`+ min_rotation.abs()` adds 0, so no overflow
check fires first).

*Recipe.* Any key that satisfies `KeyShape` and has an instance query on column 1 (the public
inputs), that is, every key with public inputs; `inst` of any `2^31` or more values; `π` any bytes
whose commitments and quotient limbs are valid points (the window is computed right after `x`,
before the first evaluation is read). No check before it bounds `inst.size`: `parseTrace` checks
the number of columns only, and `InstanceTooLarge` is raised by the prover only
(`proofs/src/plonk/prover.rs:558`).

*Consequence.* Theoretical for the deployed path: the contract fixes the number of public inputs,
and a Rust caller would have to accept 64 GiB of public inputs (`2^31` scalars of 32 bytes) from
the attacker. But it is the finding SPEC §10.7 and T10's docstring ask for: the bound is needed,
and it is `inst.size < 2^31`, not `inst.size ≤ n` (that bound is enough only when `n < 2^31`, and
`KeyShape` does not bound `k`). T1 (`Statements.Refinement`, SPEC §6) already carries
`inst.size < 2 ^ 31`, and `Exec/VerifyingKey.lean:210-219` already names it as "a calldata fact".

*Narrowest hypothesis that excludes it.* `inst.size < 2 ^ 31` (with the rotations all 0, exactly
`Permutation.asI32 inst.size = inst.size`). Below the bound no site depends on `inst.size`: the
window has exactly `inst.size` values, `computeInnerProduct` gets two arrays of one length, and
more than `n` inputs alias modulo `n` (SPEC §10.7) without a panic.

*Found by:* reading the window arithmetic of `Exec/Verifier.lean:912-922` (its own comment says the
slice check is "reachable rather than merely theoretical") against `verifier.rs:345-370`; the
wrap evaluated by a run (§4); the full run with `2^31` inputs was not attempted.

### 2.3 `poly/kzg/mod.rs:479`: `x3` at an opening point, by the hash

*Where.* `Exec/Kzg/MultiOpen.lean:205-214` (`fEval`, phase B): for every point set the verifier
inverts `den = ∏ (x3 - point)` and a zero raises `Fault.panic "proofs/src/poly/kzg/mod.rs:479"`.
Rust at the pin: `den.invert().unwrap()`, a real panic.
`Proofs/Algebra/Field/SetValue.lean` (`refStep_bad`) already proves that a set with `x3` among
its points fails there, and `Abs.Accepts` carries the condition as M9c `x3Fresh`
(`security/MidfallSecurity/Abstract/Accepts.lean:133-134`).

*Recipe.* `NoPanic` quantifies over every `H : Hash`, and `EnvOk` says nothing about `H`. Take
`H := fun _ => c` with `0 < c < 2^128`. Every challenge is `frOfDigest c = c` (truncated or not),
so `x = x3 = c`. The linearization query is always at `x` (`Spec/Schedule.lean`, `queryShape`), so
some point set holds `x3`, and `den = 0`. `π`: any bytes that parse and pass the lookup
denominators, e.g. an honest proof made under another hash. (`c = 0` gives `x = 0`, where a key with a commitment queried at two rotations gets the error
`DuplicatedQuery` first; `c^n = 1` makes no difference, A2 is no panic in the default build.)

*At `H = keccak256`.* Per try, `x3` is one hash output; with the deployed truncation to 128 bits
it equals `x` (also below `2^128`) with probability about `2^-128`, and the other opening points
`ω^r x` are almost never below `2^128`. So finding such a proof costs about `2^128` hashes:
infeasible. But the prover writes the commitment `f` (about `2^255` choices) just before `x3` is
squeezed, so, if Keccak behaves like a random function, about `2^127` such proofs exist for every
prefix. `NoPanic` at Keccak is then almost surely false, and in any case not provable without a
model of Keccak.

*Consequence.* Not an attack at the deployed hash; the statement is false because of its
quantifier over `H`. Run (§4): the toy key with a gate only; its honest bytes, accepted under the
toy hash, panic at `kzg/mod.rs:479` under the constant hash 5.

*Narrowest hypothesis that excludes it.* A hypothesis on the run, like A1: `x3` is no point of any
point set of the run (M9c `x3Fresh`, or `x3 ∉ Γ.allPts` in `security/MidfallSecurity/Opening/Guard.lean:75`).
A hypothesis on `H` alone that excludes it for every `π` would have to say that the hash of a
transcript state never lands on a point the state determines, which no concrete hash is known to
satisfy.

*Found by:* reading `Exec/Kzg/MultiOpen.lean:214` and asking what `NoPanic`'s `∀ H` allows;
confirmed by a run.

### 2.4 Not reachable, though they look so

* **`x^n - 1` and the Lagrange denominators.** `lIRange` uses a batch inversion that skips zeros
  (`Exec/Arith.lean`, `batchInvert`), so at `x^n = 1` (A2) the values are wrong but nothing
  panics. Rust's own `invert().unwrap()` of `x^n - 1` (`verifier.rs:450`) is compiled only with
  `solidity-verifier-trace` (§1.4).
* **`x = 0`.** All points coincide; `construct_intermediate_sets` keeps one copy of a value per
  set, so `lagrange_interpolate` never sees a repeated point (`arithmetic.rs:177`), and a
  commitment queried at two rotations gets the error `DuplicatedQuery`.
* **Challenges at 0** (`θ`, `β`, `γ`, `y`): no step divides by a challenge
  (`Linearize.lean`'s header says so, and the survey found no other inversion).
* **Arrays sized by the proof.** No array length is read from the proof: every count comes from
  the key, and the codec reads fixed widths. A short `π` ends in an `Error` from the transcript,
  a long one in the error of `assertEmpty`.
* **`E.field.numBits`, `E.delta`, `params`.** Truncation clamps any width; `delta` only multiplies;
  `params` is read by the `Bool` `DualMSM.check` only.

## 3. Keys that `KeyShape` lets in, and every proof panics on

These are not attacks (Rust's key generation and the planner never make such a key), but they
make `NoPanic` false as written for a reason of its own: `KeyShape`'s docstring (`Core/Key.lean:102-105`)
says the failure-site conditions of `Linearize.lean` "are still to be added". For each, the field
that `KeyShape` lacks:

| Sites | Key that `KeyShape` admits | The missing condition (already stated elsewhere) |
|---|---|---|
| `plonk/mod.rs:532`, `logup.rs:422`, `trash.rs:70` | a virtual selector (`.selector`) in a gate, lookup or trash expression | `QueriesConsistent vk.cs` (`Core/Key.lean:145`), i.e. `Expression.readable`; part of `KeyOf` and `Spec.QuotientReadable`, not of `KeyShape` |
| `mod.rs:533`-`535`, `logup.rs:423`-`425`, `trash.rs:71`-`73` | a query with `index = none`, or an index past the queries of its kind | the same (`readable`: the index names the query) |
| `mod.rs:536`, `logup.rs:426`, `trash.rs:74` | a challenge past `numChallenges` | the same (every challenge declared) |
| `linearization/verifier.rs:84` | a gate whose first simple selector names a column with no fixed commitment | `vk.fixedCommitments.size = numFixedColumns` (planner `keyChecks`, "fixed commitments") with `QuotientReadable.selectors` |
| `verifier.rs:640` | a fixed query of a column with no commitment | the same "fixed commitments" check, with "fixed queries" in range |
| `verifier.rs:605` | an advice query of a column `≥ numAdviceColumns` | planner `keyChecks`, "advice queries" |
| `circuit.rs:2074`, `:2084`, `:2094` | a permutation column with no query at the current row | planner `permQueried` (`Gen/Plan/Protocol.lean:294`) |

Run (§4): the toy gate key with its fixed switch replaced by a virtual selector, and with one
advice query that names no index. Neither change touches a field `KeyShape` reads (the plan, the
query lists, `csDegree`, the counts, `numSimpleSelectors`); on the toy's honest bytes `verify`
panics at `mod.rs:532` and `mod.rs:534`.

*Narrowest hypothesis that excludes them:* the conjunction of the conditions in the last column.
`QComp` in `Linearize.lean`, which carries the planner's acceptance, implies all of them; "the
planner accepts the key" (`ProtocolPlan.of vk F = .ok P`) is the convenient form, and it is
stronger than needed.

*Found by:* reading each site's firing condition against the fields of `KeyShape` and `TraceKey`
(`Proofs/Algebra/Stages/TranscriptStep.lean:266-302`); two confirmed by a run.

## 4. Runs

Scratch files in `/private/tmp/claude-501/s/138256459595/scratchpad/panic/`, evaluated from
`formal/security` with `lake env lean`, the toy prototypes on `LEAN_PATH`
(`security-prototypes/toy-accept/.build`). The toy: `ZMod 7681`, `n = 16`, `Features.solidity`,
`toyEnv` (no dummy queries), the keys of `security-prototypes/toy-accept/Gate.lean` and `Full.lean`.
That the toy keys meet `KeyShape` is checked by reading, not proved.

| File | Evaluates | Result |
|---|---|---|
| `T5.lean` | `Reference.verify env toyHash … vk inst (wire env msgs)`, the gate key's honest proof | `ok` |
| `T5.lean` | the same bytes under `H := fun _ => 5` | `panic proofs/src/poly/kzg/mod.rs:479` |
| `T5.lean`, `T4.lean` | the gate key with a virtual selector; with an advice query of index `none` | `panic …/plonk/mod.rs:532`; `panic …/plonk/mod.rs:534` |
| `T2.lean` | `Full.lean`'s gate-and-lookup key (`setupOf false true false`): `β = 2731` by `parseTrace`; the honest proof, then the same proof with scalar message 7 (`a(x)`) replaced by `-β` | `honest ok`; `forged panic proofs/src/plonk/logup.rs:460`. Replacing any other scalar message by `-β` gives an ordinary `error` |
| `T3.lean` | `wrapI32 (asI32 m + 0)` for `m = 2^31 - 1, 2^31, 2^32 + 3` | `2^31 - 1`, `-2^31`, `3`: the window is full, empty, 3 long |

## 5. What `NoPanic` needs

### 5.1 The statement as written

**False.** Each of §2.1 (by `π`), §2.2 (by `inst`), §2.3 (by `H`) and §3 (by the key) is a
counterexample on its own; §2.1 and §3 are exhibited by runs of the port on toy keys, §2.3 too,
§2.2 by the arithmetic of its window. Of the four, §2.1 is a denial of service on the Rust
verifier at the pin; §2.2 is one in principle (64 GiB of inputs); §2.3 needs a hash nobody uses;
§3 needs a key nobody can generate.

The narrowest set of hypotheses that excludes every site of §1, as far as this survey finds
(not proved):

1. key: `KeyShape vk F` and the conditions of §3 (`QueriesConsistent vk.cs`, fixed commitments
   for every fixed column, advice and fixed queries in range, `permQueried`);
2. instance: `inst.size < 2 ^ 31`;
3. run: no lookup denominator is zero on the run (¬ A1);
4. run: `x3` is no opening point of the run (M9c `x3Fresh`).

`DomainOk`, `SrsOf`, `DeltaOf` are not needed: no site reached from `verify` depends on the
domain's values, the SRS or `δ` (the domain's constructor, the only domain site, is not reached).
1 and 2 are hypotheses of the kind `NoPanic` already has. 3 and 4 are not: they are about the
run, the same exclusion events that T1 and the zero-safe twin (`Proofs/ZeroSafe/Bridges.lean`,
`accepts_or_a1_of_zeroSafe`) carry, and with them the statement says "the only panics are A1 and
`x3` at an opening point".

### 5.2 The lemmas a proof would need

On the pattern of T1 (`prepare_split`, `Spec/Exclusions.lean:190`): walk `prepare` stage by stage,
and for each stage show "no panic, or one of the named events".

| Stage | Lemma | Rests on | Exists? |
|---|---|---|---|
| `parseTrace` | its only panics are `logup.rs:237`, `:329`, `permutation/verifier.rs:45`, and none fires under `TraceKey` | `TraceKey.degree`, `.chunks`, `KeyShape.blinding` | in part: the first half's walk (`Stages/TranscriptStep.lean`) runs `parseTrace` under `TraceKey`; a no-panic corollary is to be stated |
| `readAlgebra` | no panic when `inst.size < 2^31` | `TraceKey.rotations`, `.instances`, `.columns`, `CountsAgree` (for `listInsertAt`), the window has `inst.size` values | no; `TranscriptLogSized.lean` mirrors `verifier.rs:366` in a proof, the window is new |
| `linearize` | the only panic is A1 | `QComp` | yes: `linearize_err`, `linearize_panics_iff`, `linearize_zeroSafe` (`Stages/QuotientV/Linearize.lean`); needs `QComp` from hypothesis 1 and the run |
| `collectQueries` | no panic (`verifier.rs:605`-`641`, the permutation's `queries`) | hypothesis 1, one evaluation per query, one set per product commitment | in part: `linearize_ok` says the queries are the plan's |
| `constructIntermediateSets`, `buildQ`, `asTerms`, `evalsInnerProduct` | no panic; a repeated pair is the error `DuplicatedQuery` | the maps are built from the list they are read with | in part: `Stages/OpeningRef/Found.lean` (`groups_ok`, `groups_err`), `Stages/OpeningRef/BuildQ.lean` |
| `fEval` | panics iff some set has `x3` among its points (the points are distinct) | the previous row; `SetValue.lean` `refStep_ok`, `refStep_bad` | yes, per set; `OpeningRef.lean` `V6Hyp.opening_ok` gathers them under `V6Hyp` |
| `finalCom`, `vCalc` | no panic (`msm.rs:142`, `arithmetic.rs:272`) | `MSMKZG.Wf` of every MSM the run builds; the list `q_evals ++ [f_eval]` is not empty | yes for `Wf` (`Stages/OpeningMsm.lean`, `eval_final`) |
| `verify` | `assertEmpty` and `DualMSM.check` raise no panic | they are an error and a `Bool` | by definition |

The rows marked "yes" all need hypotheses (`QComp`, `V6Hyp`) that are stated for keys the planner
accepted; the missing step is that hypotheses 1 and 2 give them, for every `π`, up to the events
3 and 4.

## 6. Pointers

* `security/MidfallSecurity/Statements.lean:307-324` (T10), `Core/Key.lean:70-110` (`EnvOk`,
  `KeyShape`), `Proofs/Algebra/Stages/TranscriptStep.lean:266-302` (`TraceKey`).
* `Midfall/Reference/Exec/Verifier.lean`, `Logup.lean`, `Trash.lean`, `Permutation.lean`,
  `Circuit.lean`, `Linearization.lean`, `Query.lean`, `Arith.lean`, `Kzg/MultiOpen.lean`,
  `Kzg/Utils.lean`, `Kzg/Msm.lean`: the sites of §1.
* Rust at the pin: `proofs/src/plonk/logup.rs:460`, `proofs/src/plonk/verifier.rs:345-370`,
  `proofs/src/poly/kzg/mod.rs:479`, `proofs/src/plonk/mod.rs:532-536`.
* SPEC §7.8 (T10), §10.7 (public inputs), §10.8 (A2); `Spec/Exclusions.lean` (A1, A2).
