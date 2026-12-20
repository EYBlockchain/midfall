# M9 · Certify the IVC decider verifier

This is a **required release milestone** of the [compiler plan](EXECUTION.md).
It brings [PLAN-V3 M9](../plans/PLAN-V3.md#L999) and [D-P72](../design.md#L2461)
into the checked source compiler. The proof must cover every successful
build in the widened profile. The two-leaf IVC decider (F2) is a required
witness. M9 also requires [compilation coverage](SPEC.md#required-compilation-coverage)
on the full advertised domain. A theorem specialized to the F2 verifying
key cannot close M9.

## 1. Supported builds

Keep accumulator encoding, quotient lowering and evaluator placement
separate. Use a tagged output type so a pinned build always carries its
evaluator source and an inline build never accepts a third file. All
builds use a separate VK, production flags and the existing verifier ABI.

| Lowering and placement | No accumulator | Point-and-scalar accumulator | Ordered Solidity files per generator |
|---|---|---|---|
| QVM inline | Required, F1 | Required, F2 | Verifier, VK |
| QVM external pinned | Required, F1 | Required, primary F2 path | Verifier, VK, evaluator |
| Direct inline, literal | Required, F1 | Required, F2 | Verifier, VK |
| Direct inline, optimized | Required, F1 | Required, F2 | Verifier, VK |
| Direct external | Refuse | Refuse | None |

This covers the four QVM cases in [`SupportedW`](../../Midfall/LoweringV3/Widening.lean#L110)
and separates the two [Direct variants](../../Midfall/Compiler/Decider/Outline.lean)
for each accumulator setting. The [Rust builder](../../../proofs/solidity-verifier/src/builder/render.rs#L48)
rejects external Direct. No silent fallback between modes or placements.

Each of the eight required cells needs a generic coverage theorem,
a [closed witness](SPEC.md#kernel-checked-non-vacuity) and independent
Rust parity evidence. Use the same Poseidon F1 input and setup across
the first column and the same two-leaf F2 input and setup across the
second. Preserve the [pinned QVM](../../../proofs/solidity-verifier/tests/ivc_keccak_solidity.rs#L1144)
and [inline Direct](../../../proofs/solidity-verifier/tests/ivc_keccak_solidity.rs#L1804)
regressions. Bind Direct options in both runs. Where F1 or F2 does not
trigger an optimization family, add a compatible input and prove the
optimizer selected that rewrite. An enabled flag alone is insufficient.
If a required variant is unavailable in either generator, keep that cell open.

## 2. Exact equivalence claim

Use [SPEC sections 3 and 4](SPEC.md#3-two-acceptance-interfaces) unchanged
for builds without an accumulator. For accumulator builds use these
reference predicates, defined independently of emitted code execution.

- `Dacc(R, cd)` is [`LeanAcceptsAcc R keccak256 cd`](../../Midfall/LoweringV3/Widening.lean#L181).
  Decode caller bytes strictly, retain the raw instance words, enforce
  scalar canonicality, run the native message preparation and perform the
  accumulator-aware final check.
- `Nacc(I, π, u)` runs the [native preparation and transcript exhaustion](../../Midfall/Halo2/Exec/Native.lean#L213)
  on the original compressed proof and field instances. Decode the
  accumulator from the canonical words of `u` at the configured offset.
  Use the input key digest, KZG parameters and collapsed points for the
  batched final check. Any decoding or native error rejects. Prove the
  digest, words and parameters agree with the checked render. Never
  define this predicate through the calldata encoder or source execution.

Extend the existing release theorem uniformly over the supported builds.
In the formulas below `A` contains the exact source bundle, `R` is its
checked render, and `C` ranges over matching initialized source contexts.
Use `Nacc, Dacc` for accumulator builds and `N, D` otherwise.

```text
compileW fuel I requested = some A →
  InputOKW I ∧ ProvenanceW I requested A ∧ ValidForW I requested A ∧
  SourceCorrectW I requested A

∀ cd, Method(cd) → Exact(fresh(C,cd), Run(A,C,cd), Dacc(R,cd))
∀ π u, u.size = I.numInstances →
  (Nacc(I,π,u) ↔ ∃ cd, Enc(R,π,u) = .ok cd ∧ SourceYes(A,C,cd))
∀ cd, SourceYes(A,C,cd) ↔
  ∃ π u, u.size = I.numInstances ∧ Enc(R,π,u) = .ok cd ∧ Nacc(I,π,u)
```

Prove totality, rollback, constructor behavior and the public interface as
in the base profile. Derive encoding success from **batched** acceptance.
Revisit any read-schedule lemma that starts from `verifyNative = .ok ()`.
A batched success need not give a separate successful opening check.
Prove cross-mode agreement for the same input and setup, including the
call layout, independent key addresses and any evaluator address. For
the base case recover [the existing theorem](../../Midfall/Compiler/Public/Correct.lean#L91)
via [the no-accumulator reduction](../../Midfall/LoweringV3/Widening.lean#L204).

**Two different Rust comparisons.** Require exact [source parity](SPEC.md#10-rust-and-lean-source-parity)
modulo comments and formatting for each build. Separately, the Rust test
checks the decider proof and `final_acc.check` individually. The generated
contract combines their pairing equations. Reuse and audit the existing
[two implications and uniqueness lemma](../../Midfall/LoweringV3/Widening.lean#L253).

```text
RustAcceptsBoth → Dacc
Dacc → RustAcceptsBoth ∨ AlphaCollision
```

Here `RustAcceptsBoth` models the two separate checks in Lean. Connect it
to the concrete test inputs, shared setup and actual Rust verdicts. For
fixed prepared points and accumulator, at most one field value of α can
mask failed checks. Do not assume away this case, infer a probability
bound, or claim an unconditional iff with the two separate checks.
Exact equivalence is to the Lean batched reference.

## 3. Proof work

The identifiers below match the [dependency table](EXECUTION.md#work-packages-and-dependencies).
The original [WID cards](../plans/PLAN-V3-cards.md#L3642) specify the
milestone. Use [the reusable proof rules](EXECUTION.md#proof-automation)
for shared code and keep fixture computations outside the generic proof.

### I0. Profile and reference

Cover WID.1, GEN.2 and RECON.3. Factor [the current profile check](../../Midfall/Compiler/Input.lean#L112)
into shared invariants and explicit accumulator and placement checks.
Preserve every other shape, domain, layout, VK, setup and feature check.
Produce a per-clause report for F1 and F2 from their actual keys. Reconcile
the Rust feature string, runtime settings and build ID with the Lean
feature profile. The current profile pins a literal feature string.
Document and check the mapping for F2 instead of bypassing that test.

Support the point-and-scalar encoding with seven 56-bit limbs per
coordinate, two packed words per coordinate, one flag and one carried
scalar per point. Check both points, the starting offset, exactly 12
words through the end of the public inputs, no fixed-base tail and no
overflow. Reject point-pair, other limb shapes and missing or unpinned
external evaluators. Derive the identity codec law from the backend
round-trip law. Define the widened invariants using
[`StageInvW`](../../Midfall/LoweringV3/WideningStages.lean#L449) or prove an
equivalent source-level relation. The old invariant is
[inconsistent after accumulator entry](../../Midfall/LoweringV3/WideningStages.lean#L362).

### I1. Independent F2 inputs

Cover WID.2–4. Start from the [existing production export](../../fixtures/conformance/ivc/build.json)
and [Rust exporter](../../../proofs/solidity-verifier/tests/ivc_keccak_solidity.rs#L2396).
Verify the manifest. Its [parameters](../../fixtures/conformance/ivc/params.json)
record 16 instance words, offset 4, leaf `k = 19` and decider `k = 20`.
Derive these values from the input for other circuits. Preserve this
historical bundle as a baseline. Retain the [seven template checks and
F1 negative control](../../Midfall/Generator/IvcPartialKats.lean) as
regression tests. Regenerate fresh sources for the repaired generators.
A production setup export alone supplies no acceptance witness.

Create `formal/fixtures/conformance/ivc-testsrs/` using one seeded test
setup at `k = 20`, downsized to 19. Check the same G2 generator and
`[s]₂` in Rust and Lean for both the test and production paths. Reject a
mismatched setup. Keep the public test secret separate from production.

Extract the input export from the Rust test's `solc` check so it can
run before the widened renderers are ready. Generate two IVC leaves,
the decider proof, raw instances and calldata in one run. Record the
keys, constraint system, setup provenance, feature flags, proof, Rust
verdicts, collapsed points, α preimage, α, pairing inputs and mutations.
Require explicit success and a complete input manifest even if an
upstream test can skip missing inputs. I7 binds both sets of generated
sources and the pins from I2 to this manifest. Keep diagnostic traces
separate from uninstrumented release sources.

### I2. Generate and bind every file

Cover WID.5–7. Extend the [release API](../../Midfall/Compiler/Public/Build.lean#L52)
with the widened profile. Derive the VK, memory, proof schedule, evaluator
frame and all source files from one typed input. Construct the evaluator
tree from the actual plan, independently of the parsed text. Use the
[renderer](../../Midfall/Generator/Contracts.lean#L490) with derived data.
Do not reconstruct its inputs from a fixture. Require a full parse and
binding check against the intended tree for each role.

Extend the [request and receipt API](../../Midfall/Compiler/Codegen/Receipt.lean)
to preserve the accumulator, placement, options, pins and all file roles.
Bind the native reference and setup format in the manifest. Prove exact
decoding and receipt identity before C2 proves these operations succeed.

The external bundle adds `Halo2QuotientEvaluator.sol` after the verifier
and VK. Generate it first. Accept the expected runtime length and code hash
as versioned input data for the verifier. Validate the pins and record the
exact evaluator source associated with them. Re-rendering with the pin
must preserve the evaluator source. Keep independent byte bindings for
every file. The source proof makes no claim that a particular binary
implements those bytes. No release check may require compiling bytecode.

### I3. Decode the accumulator and preserve it

Cover WID.11–14. Prove the [emitted helpers](../../../proofs/solidity-verifier/templates/partials/verifier/AccumulatorHelpers.yul)
implement [the Lean decoder](../../Midfall/Halo2/Exec/Accumulator.lean) on
the raw instance words. Include the shifted coordinate encoding, the
limb crossing bit 256, range and flag checks, field and subgroup checks,
point multiplication and collapse, including zero and unit scalars.
Match the identity branch exactly. The flag can make coordinates irrelevant
to decoding while the original public words still enter the transcript.
Prove the memory relation before assuming any accepted proof. Preserve
both accumulator slots through transcript, Lagrange, quotient including
external return data, and opening verification. Account for failed paths.

### I4. Execute the external evaluator

Cover WID.6, WID.16–17 and the evaluator part of WID.19.

1. Prove the [two-address constructor](../../../proofs/solidity-verifier/templates/partials/verifier/Constructors.sol#L9),
   immutable getters, address separation and both dependency checks.
   Derive the VK and evaluator bindings at entry. Prove the verifier
   repeats the size and hash checks before each external evaluation.
2. Execute the [evaluator fallback](../../../proofs/solidity-verifier/templates/contracts/Halo2QuotientEvaluator.sol#L109)
   with fresh memory. Prove exact frame length, copying, reserved memory
   safety, helper scope, termination and all return or rejection paths
   for arbitrary calls. Prove frame contents agree with the verifier on
   reachable calls. Derive the free-memory bound from the source model
   or add and prove a matching guard in both emitters.
3. Reuse [QVM execution](../../Midfall/Compiler/VmExecution/Certificate.lean)
   over a parameterized memory window. Cover the actual F2 program,
   including [MODARITH7](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/vm/mod.rs#L596)
   and all operand shapes, callbacks and selectors. Establish the same
   numerator and frame postcondition as inline execution.
4. Prove the [caller](../../../proofs/solidity-verifier/templates/partials/verifier/QuotientAndLinearization.yul#L21)
   handles `staticcall`, failure, exact return length, magic, negated
   numerator and ordered selector results. Prove no world changes.
   Separate adversarial response tests from equivalence under a matching
   evaluator environment. Cover both failed and successful continuations.

Compose with the generated evaluator directly in the source model.
If the environment abstracts a pinned account, state and witness
[`EvaluatorTrust`](../../Midfall/LoweringV3/Widening.lean#L404) explicitly.
It connects the account to the generated evaluator's execution. Prove
the evaluator's mathematical result and totality independently. Quantify
over admissible gas observations with sufficient resources. Preserve the
source-only scope of [SPEC section 8](SPEC.md#8-external-operations-in-the-source-model).

### I5. Prove the batched pairing

Cover WID.11 and WID.15. Derive the [exact Keccak preimage](../../../proofs/solidity-verifier/templates/partials/verifier/FinalPairing.yul#L18)
from the live memory. Check domain tag, VK digest, KZG right and left
points, accumulator right and left points, order and lengths. Prove
reduction modulo the scalar field and the zero-to-one rule. Match each
G1 MSM and addition, then the single pairing with the correct signs
and shared parameters. Reuse [the batching algebra](../../Midfall/Lowering/Accumulator.lean#L1194).
Handle failed calls, cancellation and identity inputs. Prove both
directions for the batched reference and the two separate-check corollaries.

### I6. Compose the widened theorem

Cover WID.19 and WID.H. Derive the widened stage contracts, progress
and final observations from successful checked generation. Prove
`lowering_correctW` for the generated, bound evaluator and the corresponding
source theorem in section 2. The current [legacy statement](../../Midfall/LoweringV3/WideningStages.lean#L948)
has an admission and takes `EvalContracts`. Its [empty-body counterexample](../../Midfall/LoweringV3/WideningStages.lean#L959)
rules out dropping that premise without binding the evaluator. Strengthen
the generation evidence, prove `EvalContracts` for that body and discharge
the premise internally. If a new theorem name is needed, supply the
explicit bridge to [`LoweringEquivalenceW`](../../Midfall/LoweringV3/Widening.lean#L548)
on generated QVM renders. Use the mode-indexed source theorem for Direct.
Keep the base theorem and its tests green. No assumed stage result,
collision exclusion, successful encoding or fixture-specific proof.

Use [`Decider.generate`](../../Midfall/Compiler/Decider/Compile.lean)
as the widened entry point. Its `compile` helper already takes a bundle.
Start from the original input and target. Apply C2 to the I2 receipt
to eliminate generation premises from the advertised-domain corollary.
Use [`Decider.verify` and `plain`](../../Midfall/Compiler/Decider/Native.lean)
to identify the two native references.

### I7. Parity and F2 evidence

Cover WID.7–9 and P0–P4. Extend the verified file comparison, parser,
consumer and semantic transfer to each bundle in section 1. Run both
generators independently with the same profile, pins, setup and input.
Require the three [common repairs](EXECUTION.md#rust-and-lean-parity-work)
and any IVC repairs in both languages. Compare all files including the
evaluator and both constructor forms. Check optimized Direct against
the actual Rust output. Keep exact file identity separate from parity.

## 4. M9 release gate

Require all of the following in CI before R1 can pass.

- Close [C0–C2, N1–N2 and B1](EXECUTION.md#coverage-and-closed-witnesses)
  and the [independent audit](EXECUTION.md#independent-release-audit).
  For every required cell prove that the original input belongs to the
  frozen domain and satisfies all obligations together. Include the
  evaluator's own execution and a concrete matching account environment
  in each pinned witness. Prove refusal of unsupported combinations.
- Audit the widened lowering, compiler, file consumer, transport,
  Rust comparison and transfer theorems. Require zero admitted
  dependencies, zero native axioms and only the standard Lean axioms
  allowed by [SPEC section 9](SPEC.md#9-certificate-contents-and-release-gates).
  Publish exact theorem names, hypotheses, test commands and artifacts.
- Require a concrete accepted call satisfying **all** hypotheses together
  in each supported case. For QVM, exhibit [`HypothesesInhabitedW`](../../Midfall/LoweringV3/Widening.lean#L720)
  and validity for the generated render and evaluator. For Direct, prove
  the corresponding source theorem's hypotheses on the same input.
  Bind these witnesses and all required files to the release certificate.
- Regenerate F2 and prove the observations for the complete source bundles
  in the kernel. Exhibit
  [two nonidentity collapsed points](../../Midfall/LoweringV3/Widening.lean#L709),
  an accepted proof, exact ABI `true`, matching intermediate values and
  rejecting calls with rollback.
  Compare the two Rust checks, both pairing inputs and the batched
  reference. Include a bad inner opening with a valid outer proof that
  reaches and fails the final pairing. Prove the actual batch rejects
  with the derived α. An earlier rejection or a failed separate Rust
  check cannot witness this test. Keep both calls on the same build.
- Mutate packed words across the limb boundary, coordinate and scalar
  bounds, flags, subgroup membership, offset, count and setup. Test
  flags outside {0, 1}, decoded infinity with flag zero and changed
  coordinates with flag one. Record the actual rejection stage or
  permitted identity behavior. Include malformed ABI and proof bytes.
- Reject wrong or absent pins, swapped addresses, missing or substituted
  evaluator files, wrong call size, failure, short or long return data,
  wrong magic and changed QVM or Direct operands at the appropriate
  checker or execution stage. Do not infer that the caller authenticates
  arbitrary well-shaped return words independently of evaluator behavior.
- Verify the full support matrix, independent file regeneration, byte
  binding and parity mutation tests. Never count a skipped export, a
  successful compile without an accepting run, or a fixture replay in
  place of the generic theorem.
