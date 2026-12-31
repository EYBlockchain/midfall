# Repair plan for the Reference verifier and Solidity generator

**Proposal against `3a936316`.** Keep the current results available under their exact
hypotheses. Defer a production knowledge-soundness claim until the probability,
implementation and deployment obligations below have evidence for the same profile.
These files add reviewable statements and sample proofs. They do not change the
library, generator, frozen declarations or security baselines.

Start with [the combined call theorem](Composition.lean).
It binds the digest and call value. Outside the explicit cancellation case it
also retains the actual calldata, accumulator check and T3 alternatives. For the
statistical claim, start with [the native experiment](Native.lean).

## Checking the proposal

From the repository root, with the pinned Lean toolchain and Lake dependencies available, run

```bash
python3 formal/docs/security/repair-plan/check.py
```

The [checker](check.py) builds the required modules, then compiles these eight files in
a temporary directory with warnings treated as errors. It checks every sample theorem's
printed axiom list against `propext`, `Classical.choice` and `Quot.sound`.
This version checks 40 theorems. Use `--no-build` only with current objects
for this revision. The first build includes
the large literal witnesses. The script defaults to one Lean thread unless configured.

**What a pass means.** A `theorem` in the samples is proved under its printed hypotheses.
A `def` or `structure` returning `Prop` describes a proposition. Giving it
as a parameter to a theorem does not prove it. The examples have no imports from a
separate audit checkout. They are outside the default library roots.

| Order | Review unit | Sample proves | Required before promotion |
|---|---|---|---|
| 1 | [Native.lean](Native.lean) · T3, T4, T4′ | Round envelope, exact integer comparison, challenge-free transfer and conditional error accounting | Prove the public experiment inequality for legal native producers and exhibit a nonempty profile |
| 2 | [Draws.lean](Draws.lean) · VCVio and CSLib | Equality of finite counting and uniform sampling, plus transfer from a close joint law | Prove adaptive oracle correspondence and justify the actual randomness model |
| 3 | [Key.lean](Key.lean) · T9 and ArkLib | Exact remaining key conditions after the checks, and transport from public commitments | Authenticate circuit synthesis, tables, serialization and the setup |
| 4 | [Reference.lean](Reference.lean) · T1, T2 and Rust | T2 on producer outputs, failure-count transport and a conditional Rust verdict equivalence | Instantiate the producer and relate the original Rust entry points |
| 5 | [Calldata.lean](Calldata.lean) · T7 | Recover the exact decoded call from the generated text and modeled run | Justify the execution model, representation data and cancellation term |
| 6 | [Release.lean](Release.lean) · generation and deployment | Conditional source pairing, per-access controls, linkage and one-way verdict transport | Supply the actual compiler, runtime, access trace and Rust emission relations |
| 7 | [Composition.lean](Composition.lean) · combined claim | One application of the key, deployment and T7 lemmas to the same call | Produce all evidence for a named build and world |
| 8 | [History.lean](History.lean) · T5 and T6 | Transfer length-aware T6 to exact depth under authenticated height laws | Discharge application, decoder, inner verification and fold assumptions |

Work on key export, Rust and compiler evidence can start immediately. The quantitative
and deterministic claims can land separately. Avoid making a deterministic theorem
depend on a conjectured security parameter.

## 1. Replace the statistical statement first

**Problem.** The challenge term of the current T4 and T4′ already exceeds one.
The full scalar-field count makes the per-query allowance at least one. With
at least ten rounds, the challenge term alone is at least ten, so counting all
possible tapes suffices. This remains true even though the proof also contains
a substantive event decomposition. The concrete strategy receives the setup secret,
and the root experiment uses `id`. The existing explanation rule can ask one byte
string to explain incompatible message lists.

**Proposed change.** In [Game/Experiment](../../../security/MidfallSecurity/Game/Experiment.lean)
and [Assembly/KnowledgeSound](../../../security/MidfallSecurity/Assembly/KnowledgeSound.lean),
introduce a versioned public experiment, then add its exact type to
[Statements](../../../security/MidfallSecurity/Statements.lean).
Keep the existing theorem as a historical comparison.

* Sample one setup and one independent uniform reply tape. Publish only the powers and verifier parameters.
  The same issuer produces the key used by the strategy, verifier and reduction.
  The producer's inputs are public. The experiment can use the secret internally to
  check the representation relation.
* Check a query at **each eligible round** with that round's prefix length and slot
  shape. Preserve the round-indexed explanations. Include the final opening after
  the last squeeze. Prove coverage of actual scheduled queries, including repeats.
* Use native bytes, inputs and coefficient annotations. Require every decoded proof
  to have matching representations. The producer and verifier share one lazy cache.
  Charge the joint event of acceptance and failure to extract a satisfying matching
  witness. This is a probability over all draws, without conditioning on acceptance.
* Prove that fixing the acceptance-only protocol parameter to zero preserves the
  candidate on every tape. The candidate must use the published setup. The quantifier in `T4`
  includes unbounded computation between queries. A computational claim needs
  a restricted class, efficient implementations and a bound on their costs.

The [sample](Native.lean) uses these definitions under its section variables.

```lean
def numerator : ℕ :=
  let T := Q + roundsC C
  T * degreeMax E C F N * digestMult p + T^2

def Budget (bits : ℕ) : Prop :=
  0 < bits ∧ numerator C N Q E F * 2^bits ≤ 2^256
```

Prove `Native.T4 false` under `FamilyOK`, `ni ≤ C.n` and `ni < 2^31`.
Use `degree_bound` and `badSets_small` for the per-round envelope, then `t4_plain` with
`C.ChallengeFree`. It changes the extraction relation to `C.Satisfied #[]`.
The proposed statistical numerator covers the bad-challenge and chain terms.
The full bound still includes `rootRisk`. In this folder `Profile.quantitative`
is an obligation. The accompanying audit separately checks `MidfallAudit.Proposal.t4`
and `t4_plain` at exactly these types under the three hypotheses above and, for
the latter, `C.ChallengeFree`. Port and independently review those proofs before
promoting the claims. The contract version must additionally
charge the probability of possible zero-safe A3 cancellation under the **same**
oracle. A consistent extension may already fix the batch digest. Do not assert
that this digest is fresh without proving it.

**Acceptance criteria**

1. Instantiate `Profile` with one legal accepting producer and a real key family.
   Exhibit a repeated query and the ambiguous point versus scalar encoding under
   the schedule rule. Include an ineligible-shape control. Check that changing
   coefficients invalidates the corresponding representation evidence.
2. Run `reject_unit_bound` as a regression. A positive statistical target must
   fail on a numerator at least `2^256`. Require a numerical cap for every round,
   including the long truncated combinations. The two-term lemma is insufficient.
3. Compute separate, reviewable budgets for B8 and B64 with their actual features,
   setup length, query cap and target. For the generator modulus, 255 declared
   bits, `N ≥ 2^21` and `Q ≥ 2^32`, the truncated x3 term alone prevents this
   formula certifying a target above 74 bits. This provides no 74-bit guarantee.
   A full-width experiment would be a distinct profile, requiring fresh fixtures.
4. State the issuer and producer costs, reduction costs and residual assumptions.
   Use `total_bound` only when the residual and statistical terms fit together.
   Report the total shortfall if those terms exceed the target.

## 2. Connect probabilities to the implemented transcript

Use [Draws.lean](Draws.lean) to put **the same event** in VCVio and CSLib.
`native_count` identifies the finite denominator with a VCVio uniform draw.
`native_transfer` adds a CSLib statistical-distance allowance for the joint
setup and tape law. Close marginals alone do not establish the premise.

Next, prove a simulation of the stateful hash interface using VCVio oracle
computations. Couple the producer and verifier in order. Preserve cache hits,
the query cap, the exact number of fresh replies and the terminal event.
Test repeat, out-of-order and already-cached batch queries. Keep Keccak execution
vectors as implementation checks. They cannot prove the random-oracle assumption.

## 3. Certify the actual circuit and key

[T9](../../../security/MidfallSecurity/Code/KeyCheck.lean) covers a subset of
`KeyOf`. The VK export does not contain the full fixed and permutation tables.
Use `Key.keyOf_iff` to separate the checks from the outstanding equalities.

1. Export a canonical circuit identifier, features, domain, arity, fixed table,
   permutation map and column order from the same synthesis run. Bind those
   bytes to the intended release. Define the transcript digest independently of
   the field holding the claimed digest.
2. Run the supported-class checks, four additional checks in `extraTest`, full
   `keyCheck` on the supplied tables, size checks and every commitment equality.
   For each of the two reviewed fee-12345 keys there are 27 fixed and 18 sigma
   commitments. Reject reordered columns, inconsistent dimensions and wrong
   parameter encodings.
3. Use the [ArkLib bridge](Key.lean) with exactly `n + 1` public powers and
   degrees below that length. Establish the G1 vector and G2 parameters for the
   same setup index, including the prepared field. Verify the provenance,
   subgroup and encoding assumptions separately. A commitment equality says
   nothing about which circuit produced the table.
4. Extend the bridge through query grouping, multi-opening and the accumulator
   fold. Record every convention at the interface, including the sign of the
   setup point and the challenge profile.

**Exit** when the build can supply `Key.Evidence`, `SrsOf`, faithful decoding and
the authenticated table origin for each exact artifact pair.

## 4. Separate producer completeness from Rust equivalence

T1 refines the Lean verdict to equations. T2 starts from an honest construction
with evaluation, quotient and opening data. T3 gives a satisfying extraction,
a bad challenge or a nonzero polynomial with the setup index as a root.
Continue to state these alternatives explicitly.

[Reference.lean](Reference.lean) gives two independent specifications.

* `ProducerSpec` asks for an actual satisfiable input, a nontrivial seed budget
  and a construction matching the assignment on usable advice rows. Count missing
  outputs and failures to construct the required polynomial data. `failure_count`
  transfers this to rejection using T2. `producer_witness` proves that the same
  assumptions give a successful input and seed. Start with the challenge-free case.
  Generalize to phases with a separate adaptive witness relation.
* `RustRefines` covers verifier results, conversion to calldata and accumulator
  acceptance at a fixed build. Instantiate it from the original entry points.
  Prove the byte and field adapters, termination, error mapping and initial
  transcript. The four extracted comparisons that reach external debug
  formatters need a separate axiom check. Relate the extraction patches back
  to the unmodified code. Do not conflate an error, a panic and divergence.

Keep T8's concrete accepting example and the separate known-secret control.
Neither establishes a production key family or an error budget.
Retain T10's allowed panic labels, T11's fixed-schedule canonicality and T12's
digest-list collision alternative as distinct assertions. Add tests that isolate
the final unsqueezed message, the schedule, input arity and the error path.

## 5. Strengthen T7 and close the deployment boundary

[Calldata.lean](Calldata.lean) uses the reader's uniqueness proof and the actual
generator theorems. A successful modeled read and run gives the explicit
cancellation alternative or the stronger conclusion below.

```lean
def Bound : Prop :=
  call.value = 0 ∧ (∃! d, decodes S I call d) ∧
    ∀ d, decodes S I call d → consequence S H I C τ N d
```

`decodes` pins the original calldata and the key's schedule. `consequence` uses
those same inputs for the arity, accumulator, zero-safe verifier and T3.
It quantifies over supplied representations. The wire format does not provide
the coefficients. Keep ordinary and zero-safe comparators separate, including
their distinct failure events. A one-way true-return implication is insufficient
for claims of availability or equivalence in both directions.

For [Release.lean](Release.lean), implement the following checks separately.

* Prove `SameSources` for each Rust adapter in scope. The original pin supports
  VM. Direct output has a separate patched reference. The raised layout needs a
  behavioral argument and its own deployment checks. A finite byte comparison
  does not quantify over every supported key.
* Preserve the current relational memory theorem. Add `AllAccesses` on **every
  finite execution prefix**. Give `mainPrefix` a semantics that records all reads,
  writes, copy ranges and call buffers, and prove erasure and trace coverage
  against the Yul relation. The interval `[0x80,0x80)` is empty for pin.
  The sample rejects a store at `0x80` when the entry pointer is `0x8e0`.
  Its policy is conservative. Validate guard, key and constructor blocks
  independently. Prove the optimizer respects the chosen allocation policy.
* Pin compiler digest, settings, fork, creation images, constructor inputs,
  addresses and runtime bytes. Validate the immutable and the full key payload.
  A successful `gen` does not imply successful compilation. Keep the three VM
  fixtures `gen-065`, `reduced-065` and `reduced-065-proved` as regressions for
  the via-IR stack-depth failure at 200 optimizer runs.
* Instantiate the abstract backend with a specified operational semantics.
  Prove `sourceRefinement` for every relevant gas limit and call. The successful
  example rules out an empty accepting relation. It cannot validate a backend
  by itself. Distinguish compiler correctness, tested bytecode, chain identity
  and live wrapper configuration in release notes.

**Exit** when [accepted_call](Composition.lean) applies to a particular release.
Name the proof for each discharged hypothesis. Identify any assumptions that
remain in the published claim and keep the scope of supporting tests explicit.
A finite execution log cannot discharge a universal premise.

## 6. Make the recursion claim precise

Promote [the length-aware T6](../../../security/MidfallSecurity/Assembly/T6.lean)
to the default root and theorem checks. Keep its public input length in the event
and in the circuit-to-step argument. Zero padding prevents the bare circuit
relation from enforcing the exact length for a fixed decoder.

The existing `Unroll` permits an earlier genesis or a still-valid inner instance.
[History.lean](History.lean) proves a sufficient condition for exact depth.
Bind an authenticated natural height to the public state, fix a unique genesis,
check the claimed height at the top and prove that a step ending at positive
height has a predecessor exactly one level below it. A strictly increasing rule
on **all** steps would exclude a total transition on a nonempty finite state space
with an available witness. `finite_example` checks a two-state instance of the
local rule. The theorem permits a reset to the origin before the resulting trace.
To claim an entire chain history, exclude resets and counter wraparound in the
application and bind the existential witnesses to the posted transactions.
For applications without the height laws, retain the weaker conclusion.

Supply the inner verifier statement and per-level error budgets. T5 counts bad
folding scalars. Connecting that count to the in-circuit sponge requires a
distribution argument. Test first block and continuation through the real wrapper,
including wrong length, public digest, state and history controls.

## 7. Land the changes without weakening the checks

1. Add the proposed statements beside the current ones. Record old and new
   quantifiers, domains, failure events and hypotheses in
   [the statement change log](../statement-changes.md). Review before changing
   the frozen baseline.
2. Build the main, security and extraction packages in CI. Include off-root
   checks, the axiom traversal and the replay. Require nonempty inventories and
   keep explicit negative controls isolated. Run this proposal checker until
   each relevant sample has a permanent home.
3. Fix literal extraction regeneration at its source. Separate absolute Cargo
   paths in comments from semantic differences. In the release self-test,
   assert the substituted key is refused and check the actual constructor
   diagnostic. Preserve an independent control for unexecuted IR.
4. Publish one evidence record per release profile. Include source revisions,
   compiler and settings, image identities, complete theorem types and axioms,
   sources of assumptions, the empirical test denominator and all residual budgets.
   Keep unsupported, failed, untested and proved cases separate.
