# Source compiler input domain 1

`midfall-source-domain-1` is the versioned input contract for [C0–C2](EXECUTION.md#coverage-and-closed-witnesses).
The [five frozen modules](domain-1.sha256) define the propositions and
their decision procedures. Changing any clause requires a reviewed new
version and a report of the inputs lost or gained. A failure of a later
phase on a member is a coverage defect.

Use [`Coverage.BaseAdvertised` and `Coverage.Advertised`](../../Midfall/Compiler/Coverage/Domain.lean)
for the base and widened interfaces. Both use the same native key predicate.
Changing the requested mode preserves membership when the new options and
placement are legal. No claim about the existence of a proof for a circuit
is part of membership. The recognizers never run a planner, generate text,
look at a verifier result or ask an output checker to approve a compilation.

## Clauses

| Clause | Input condition |
|---|---|
| Profile | Fixed BLS12-381 scalar field, pinned generator 7 constants, original Solidity features with truncated challenges, outer runtime fewer-point-sets disabled. One proof, separate VK, no instrumentation. These choices are made by the typed request constructors. |
| [Domain](../../Midfall/Compiler/Coverage/Key.lean) | Native well-formed key, exponent at most 32, exact root order, multiplicative inverse and barycentric weight for the specified domain. The typed G1 codec and group laws cover the key points. |
| [Native queries](../../Midfall/Compiler/Coverage/Queries.lean) | Nonempty phase-zero advice, every advice column opened, no duplicate advice sites. Exactly two instance columns, queries at row zero in order 0, 1. One zero-rotation query per fixed column. Distinct current-row permutation sites, excluding simple fixed selectors. Simple selector flags and gate targets must agree with the fixed columns. |
| [Language](../../Midfall/Compiler/Coverage/Expression.lean) | Native constant, advice, fixed, instance, negation, sum, product and scaled nodes. Every query's embedded index resolves to its own column and signed rotation. The key has already converted selectors to fixed queries. No challenge or raw selector nodes. Apply to every gate polynomial, lookup and trash expression. |
| [Dimensions](../../Midfall/Compiler/Coverage/Dimensions.lean) | Degree 3–9, at most 64 advice and 128 fixed columns, 256 advice sites, absolute advice rotation at most 32,767, 64 permutation columns. At most 128 gates with 1–128 total polynomials. At most 32,768 expression nodes of height at most 128. A scaled node counts as a product with a scalar. |
| Structured arguments | At most 16 lookups each with 1–32 input rows of the same width as its 1–32 table columns. At most 16 trash arguments each with 1–64 constraint expressions. The native blinding count and instance count must each be below 2³¹. |
| Setup | A full domain basis, sum equal to the canonical G1 generator, and the mathematical pairing equation for the commitment to the domain values and the supplied second G2 element. A public point must have an exact G2 encoding witness. The small-format widened test request constructs the full basis for τ = 1. It has no security. |
| Accumulator | Absent or exactly 12 final words from the stated offset. The widened constructor always chooses point-and-scalar encoding with seven 56-bit limbs per coordinate and no fixed-scalar suffix. |
| Placement | Inline QVM, inline literal Direct, inline optimized Direct, or pinned external QVM. An external pin consists of a positive runtime length below 2⁶⁴ and a nonzero 256-bit hash. External Direct requests fail at selection. |
| Optimizer | Independent switches for powers, linear sums, products and compact convolution. Term thresholds satisfy 1 ≤ min ≤ max ≤ 256 and maximum width lies in 1–32. Selection of a particular optimization requires separate evidence. |

## Checks and meaning

From `formal/`, run

```sh
shasum -a 256 -c docs/certified-compiler/domain-1.sha256
lake env lean --run scripts/CoverageReport.lean "$work/f1.req" "$work/f2.req"
```

The command reports the structural clauses. [`Coverage.recognize_iff`](../../Midfall/Compiler/Coverage/Domain.lean)
separates these checks from the mathematical setup conditions.
[`Coverage.Advertised.attested`](../../Midfall/Compiler/Coverage/Setup.lean)
derives the pairing proviso on the encoded input. Production evidence on an
external pairing endpoint is a separate B1 obligation.

The Poseidon test key had 25 expressions, 692 nodes, maximum height 12.
The historical decider key had 82 expressions, 8,344 nodes, maximum height
61. Both passed the executable structural checks for all target categories.
These observations are diagnostics. See the [proof register](PROGRESS.md)
for the status of kernel membership, generic compilation and closed calls.
