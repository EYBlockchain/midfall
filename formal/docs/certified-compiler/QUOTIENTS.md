# Two certified quotient lowerings

This is a required part of the [compiler specification](SPEC.md).
**Support both `QuotientLowering::Vm` (QVM, the default) and
`QuotientLowering::Direct` (the `quotient-hybrid` implementation).**
The mode selects how the generated Yul evaluates the quotient numerator.
Both implementations must satisfy the same source-level theorem and
[Rust and Lean source parity](SPEC.md#10-rust-and-lean-source-parity).
Use the repaired Rust renderer as the output reference for each mode.
Use `verifyNative` for both modes without an accumulator and the
[M9 batched reference](IVC.md#2-exact-equivalence-claim) for both with one.
The [support matrix](IVC.md#1-supported-builds) distinguishes the quotient
algorithm from its placement. QVM supports inline and external pinned
execution. Direct stays inline, including on the IVC decider.

## 1. Branch and integration points

`origin/quotient-hybrid` at `d5a7e306349e3f1e09688a85257f240aeeaa12d3` is
already an ancestor of `formal/baseline` through merge `1bf6daf9`.
The Direct subtree and `quotient_direct.rs` match that branch at the
reviewed baseline. Use the merged Rust code for the surrounding verifier,
templates, planner and checks. See the [merge record](../../BASELINE.md#how-the-quotient-hybrid-conflicts-were-resolved).
The hybrid Merkle tree fixture is a circuit, independent of this choice.

| Area | Reuse now | Needed for Direct |
|---|---|---|
| API | [Rust mode](../../../proofs/solidity-verifier/src/api.rs#L435), [Lean mode and manifest records](../../Midfall/Generator/Api.lean#L882), [builder option checks](../../Midfall/Generator/Builder.lean#L262) | Carry the chosen mode through the certified entry point, plans, evidence and exact source bundle. Refuse Direct with `ExternalPinned`, as the [Rust builder](../../../proofs/solidity-verifier/src/builder/render.rs#L55) does. The base modes are inline. M9 adds pinned QVM. |
| Planning | [`DirectQuotientPlanned`](../../Midfall/Generator/LoweringPlan.lean#L172), [`LoweringPlan.quotientRendering`](../../Midfall/Generator/LoweringPlan.lean#L637), [`generateVkDirect`](../../Midfall/Generator/Vk.lean#L1550), [rendering](../../Midfall/Generator/Artifacts.lean#L536) | Port [`new_direct`](../../../proofs/solidity-verifier/src/lowering/plan.rs#L165), [program construction](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/direct/mod.rs#L348), [memory binding](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/direct/layout.rs) and [orchestration](../../../proofs/solidity-verifier/src/lowering/quotient_direct.rs). Replace the placeholder program/layout parameters with real data. |
| Folding | [`FoldTypes`](../../Midfall/Generator/Quotient/FoldTypes.lean), [structured folds](../../Midfall/Generator/Quotient/FoldCompute.lean#L387), [reference VM](../../Midfall/Generator/Quotient/VmReference.lean#L984) | Port the Direct expressions, helper calls, schedules, metadata resolver and [emitter](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/direct/emit.rs). The compact builder's `directQuotientBlock` helper alone cannot build this mode. |
| Proof | [`Generator.Certified`](../../Midfall/Generator/Certified.lean#L736), [`GenOut`](../../Midfall/LoweringV2/Generated.lean#L77), [`constsCoherent`](../../Midfall/LoweringV3/Statements.lean#L3026) | The current generation calls `generateVk`, `newFromVk` and `compactBlocksOf`. `ValidV3` actually implies `model.quotientDirect = none`, proved in [`v3_excludes_direct`](../../Midfall/Compiler/CheckedGenerator.lean). A VM-only proof would make a Direct theorem vacuous. |

## 2. One mathematical contract

Use the ordered outputs of [`partiallyEvaluateIdentities`](../../Midfall/Halo2/Exec/Verifier.lean#L284)
and [`computeLinearizationCommitment`](../../Midfall/Halo2/Exec/Linearization.lean#L68).
For a successful evaluation let `E = [(t₀,e₀), …, (tₘ₋₁,eₘ₋₁)]`.
Each `tⱼ` is `none` or `some c` for a **fixed column** `c`. The dense
memory slot `s` is its position in the sorted selector-column map.
A column index and a bucket offset are different quantities. The identities
are the gate polynomials in source order followed by the permutation,
lookup and trash identities in the exact reference order.

```text
contribution(b,j) = if tⱼ = b then eⱼ else 0
B(b)              = Σ_{0 ≤ j < m} y^(m−1−j) * contribution(b,j)  in Fr
expected_eval     = −B(none)
selector[s]       = B(some sortedSimple[s])
```

Weigh each row at its **global** position. The last identity always has
power zero. No inverse of `y` is required, including at `y = 0`. Preserve
which columns have entries, the commitment labels, limb factors
`(1 − xⁿ) * splittingFactor^i` and query order used by the PCS. A zero
scalar and an absent entry may affect grouping differently. Justify
any padding or elision using the PCS semantics.

A new `QuotientContract` takes an entry with a related Lean snapshot,
the validated VK image, slot/address map, live memory ranges, scalar
bounds, challenges and evaluation table. On a clean path, show existence
and agreement of every execution on the final evaluation and selector
words, all still-live regions and continuation. On a pre-existing failed
path prove progress and no resurrection of success. On a reference
fault, including a lookup panic, prove rejection or propagate an explicit
failure condition to a proved rejecting continuation. Prove no writes
outside owned scratch and result regions, no unexpected exits or effects
and termination. Handle failure without assuming a successful
snapshot is available. The composition consumes this contract, leaving
implementation details inside the quotient proof.

[`QuotientFold.lean`](../../Midfall/Compiler/QuotientFold.lean) is a checked first step.
`Fold.reference` uses the port's actual `groupedAdd` in the reverse
linearization fold. `Fold.direct` validates a permutation of indexed,
tagged, weighted sites. `Fold.vm_main` uses `evalQuotientStreamFold`,
and `Fold.vm_selector` projects the actual selector step with arbitrary
gaps and a final tail power. `Fold.same_bucket` proves agreement on
already evaluated rows. It does not validate memory, identity expressions,
the schedule emitted by a real plan, the surrounding query construction,
or a contract. The checks for missing, reordered, retargeted and
misweighted sites are independent of the field values.

## 3. Compiler interface

Use a tagged plan so impossible combinations of the two optional fields of
the existing record cannot enter the proof. Suggested types follow.

```text
Mode          := vm | direct
QuotientPlan  := vm     (program, segments, constants, selectorGaps, vmLayout)
               | direct (identities, helpers, constantTable, sectionOps, sites, directLayout)
Result        := (sharedPlan, quotientPlan, wrapper, typedBody, vkPayload, sources)

ValidFor I mode A :=
  SharedGenerated I A ∧ SharedValidity I A ∧ A.quotientPlan.mode = mode ∧
  match mode with
  | vm     => VmGenerated I A ∧ VmChecks A
  | direct => DirectGenerated I A ∧ DirectChecks A
```

Define the input as `(I, mode)`. The logical key, SRS, verifier parameters,
protocol features and public input convention in `I` stay fixed across
modes. Require the ordinary VM default and explicit Direct selection.
Never fall back silently from a rejected requested mode to the other.
Define conversion to the old record by cases and prove consistency of
tags and option fields. Keep the old QVM path as a regression target.

- **Shared validity** covers the logical key, fingerprint, canonical
  constants and codecs, proof layout, helper resolution, binding hygiene,
  world effects, memory and entry requirements. Generate the common
  constants plus a disjoint, typed mode-specific table. Replace the
  blanket `quotientDirect.isNone` test by exhaustively validating
  the selected table, uses, declarations, declarations' values, and the
  absence of the other mode. Extend AST construction, `planView`, code
  identity and payload validation together.
- **VM validity** requires only a VM plan, the correct embedded program
  and constants, checked byte offsets, instruction and stack bounds,
  read model, gaps and tails. Recover the old `ValidV3` projection for
  byte-compatible outputs. A stack test on a nonexistent VM must never
  serve as Direct evidence.
- **Direct validity** requires only a Direct plan, a zero-length VK
  program section, exact Direct table, helper bindings, checked expression
  proofs, section operations, family loops, scratch layout and fold sites.
  Include inlined numeric literals and all Direct function declarations.
  Reject an unexpected VM dispatch loop or evaluator call.
- **Lowering** proves `ValidFor → QuotientContract` separately for each
  constructor. Parameterize the quotient block of the seven-block proof
  by this interface. Factor any common block currently taking the whole
  `ValidV3` into its actually used hypotheses. Re-prove shared memory and
  VK pins from each plan. The [transport proof](../../Midfall/Compiler/Transport.lean) now
  takes five `WireFacts` and the codec laws. Prove the facts for Direct
  and use `same_calls` after establishing `SameInterface`.

## 4. Direct proof work packages

1. **Independent manifest.** From the constraint system and protocol
   metadata, derive the labelled ordered identity list and sorted selector
   map. Reconstruct the [Rust manifest](../../../proofs/solidity-verifier/src/lowering/diagnostics.rs#L95)
   and prove agreement with Lean's gates, simple selector choice, permutation
   sets, logup chunks and trash identities. Check enumeration, arity and
   lengths so that zip truncation cannot hide a missing identity.
2. **Typed expression certificate.** Port `DirectSlot`, `DirectExpr`,
   `DirectCall` and the recognizer's data. Check each candidate against the
   source expression by structural recursion over signed rotations,
   constants, shifts, addition, negation, scaling and multiplication. A
   proof-producing normalizer can check algebraic rewrites without trusting
   the search heuristic. Prove equality for **all** legal slot assignments.
   A literal tree lowering qualifies only when the Rust generator chooses
   that same lowering. Reproduce Rust's optimizer selection and tie-breaking
   for every supported shape, including vector reuse and shifted limbs.
3. **Recognized helpers.** For `sum_exprs` establish coefficient order,
   zero restoration and the shifted limb view. For the product helper prove
   that each coefficient equals the one for degree `i+j`, including omitted
   zero terms. Prove the finite-sum identity
   `Σᵢⱼ cᵢⱼ xᵢ yⱼ = Σₜ cₜ (Σ_{i+j=t} xᵢ yⱼ)` from the checked index map.
   Verify widths, bounds, rotations, vector reuse and that each table
   still describes the intended operands when used.
4. **VK and memory.** Follow [`generate_vk_direct`](../../../proofs/solidity-verifier/src/lowering/vk.rs#L308).
   The table consists of coefficient runs with zeros retained, then pooled
   constants. Validate indices, exact word bytes and lengths, prefix,
   commitments, code hash and copy into memory. This path has no VM
   reservation convergence loop. Bind every advice, fixed, committed
   instance and challenge read to the transcript or prior stage. Bind the
   uncommitted instance to the Lagrange evaluation. Prove the resolver
   independently, since reusing it in two interpreters can mask mistakes.
5. **Emission and scheduling.** Prove the emitted identity functions and
   structured permutation, lookup and trash bodies compute the intended
   values, including zero-denominator behavior. Prove view copies, shifted
   views, product-table creation and scratch reuse in actual execution
   order. Check `Q_MAIN_ACC`, `Q_R_MPTR`, `Y_POW` and selector regions,
   bucket initialization, powers from one, family scratch and the final
   modular negation into `QUOTIENT_EVAL_MPTR`. Derive each fact for the
   emitted AST, including shared helper bodies and calls.
6. **Sites and execution.** Extract fold sites from the checked AST and
   prove the extraction accounts for every write and function invocation.
   Expand bounded loops with induction, resolving their labels and
   decreasing weight addresses. Map physical selector slots back to
   columns. Validate the exact multiset of `(j,target,m−1−j)`, then use
   `Fold.direct`. A permutation is sound only for the additive fold after
   proving the underlying identity evaluations and data dependencies.
7. **Production evidence.** Keep the [four sample points](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/direct/validate.rs#L39),
   [structural site checks](../../../proofs/solidity-verifier/src/lowering/quotient_numerator/direct/folds.rs#L337)
   and [trace/probe tests](../../../proofs/solidity-verifier/tests/common/mod.rs)
   as diagnostics. The sample evaluator covers gate IR. The structural
   checker consumes records. Neither proves the behavior of the emitted
   production Yul. Trace-enabled and production artifacts have distinct
   semantics and identities.

## 5. QVM proof work packages

Apply these steps to both verifier memory and the copied evaluator frame.
Prove [the evaluator and its caller](IVC.md#i4-execute-the-external-evaluator)
using the same instruction semantics. Preserve the accumulator slots
across all quotient work, including the external call and return copy.

1. Check a decoded instruction stream against the same manifest. Each
   stack slot carries a source expression and a bound. Prove the stack,
   temporary, constant-pool and memory invariants across compaction,
   immediates, every instruction and segment transition. For native
   callbacks or structured family loops prove the same expression contract
   as Direct. A certificate must cover mixed plans too.
2. Derive the actual dense main and sparse selector schedules from
   [`selectorFoldPlan`](../../Midfall/Generator/Quotient/FoldCompute.lean#L487).
   For a bucket at positions `j₀ < … < jₖ`, check first gap zero,
   subsequent gaps `jᵢ − jᵢ₋₁` and tail `m−1−jₖ`. Empty buckets stay
   zero. Relate each emitted power, index, guard and write to the projection
   in `Fold.vm_selector`. Prove that every selector row advances the main
   accumulator by a multiplication with `y`. Account for runs of optimized
   or fused instructions. The existing [fold tie](../../Midfall/LoweringV3/QuotientFoldTie.lean)
   describes its limited arm coverage.
3. Prove the embedded interpreter simulates the decoded program, makes
   progress, terminates and preserves the frame. Connect decoding to the
   exact program bytes copied from the VK. Include the generated control
   flow that bypasses an opcode for an optimized family. Prove absence of
   guard failure on valid paths and rejection semantics on failed paths.
   Compose with the common quotient postcondition.

## 6. Release theorem and tests

For each selected mode require [`SourceCorrect`](SPEC.md#4-source-execution-and-equivalence)
for every successful compilation. Apply the same corollary to the
[widened theorem](IVC.md#i6-compose-the-widened-theorem) using `Dacc`
when an accumulator is present. Include comparison of pinned external
QVM and inline Direct for F2. For the base modes the statement is

```text
Release.compile fuel₁ I .qvm = some A_vm →
Release.compile fuel₂ I .direct = some A_direct →
  layoutForCalls A_vm = layoutForCalls A_direct ∧
  (∀ π u, Enc(R_vm,π,u) = Enc(R_direct,π,u)) ∧
  (∀ cd, Method(cd) →
    (SourceYes(A_vm,C_vm,cd) ↔ D(R_vm,cd)) ∧
    (D(R_vm,cd) ↔ D(R_direct,cd)) ∧
    (D(R_direct,cd) ↔ SourceYes(A_direct,C_direct,cd)))
```

Here `R_vm` and `R_direct` are the renders of the two outputs.
Quantify over all properly initialized source contexts `C_vm` and
`C_direct` for the same external operation model. Each gets its own
matching key. Prove existence of those contexts. `layoutForCalls`
projects the wire slots and ABI lengths. The [paired API](../../Midfall/Compiler/Solidity.lean#L129)
checks the common layout. Prove that it agrees for both successful
builds on the advertised common profile. Neither mode can
use agreement with the other as its proof of native equivalence.
Source text, VK payloads, scratch addresses, build IDs and revert data
may differ across modes. Within each mode, the repaired Rust and Lean
outputs must agree modulo only comments and formatting. Apply the
[parity work packages](EXECUTION.md#rust-and-lean-parity-work) to both
the verifier, its separate VK and any external evaluator, including all shared repairs.

| Mode | Additional agreement required between Rust and Lean |
|---|---|
| QVM | Identical embedded instruction bytes, constant ordering, gaps, callback markers, memory addresses, VK layout and Yul interpreter. |
| Direct | Identical gate order, expression trees, helper names and calls, pooled coefficients, vector offsets, scratch addresses and VK layout. Exercise literal gates, `sum_exprs`, `pair_wise_prod` and `sum_exprs_by_degree` on inputs that select them. |

Require both the cross-mode semantic theorem above and same-mode source
parity. Substituting a mathematically equivalent emitter or disabling
Rust optimizations to obtain agreement does not meet this requirement.

Require a successful and rejecting witness per mode for the same circuit
and setup. Reject swapped VKs, missing/duplicated fold sites, wrong powers,
column/slot confusion, altered coefficients, stale views and wrong table
offsets. Include circuits exercising nonzero gaps and tails, empty buckets,
rotations, both foreign-field optimizations and the structured families.
Exercise unsupported shapes and invalid memory bounds. A mode may
refuse a circuit outside its advertised coverage. Report each mode's
coverage and require both modes on the shared release fixtures.
The [local experiments](README.md) are supporting evidence. Both modes
still require checked source executions.
