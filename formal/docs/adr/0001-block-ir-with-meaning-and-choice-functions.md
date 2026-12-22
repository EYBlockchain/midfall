# Block-level IR with a meaning function, and choice functions ported literally

Refined by ADR 0007 (2026-12-21): lowering is proved per construct, and a lemma per block family
is the fallback. Everything else below stands.

The certified generator must emit files byte-identical to the Rust generator's, with a theorem for
every verifying key. We structure it as a thin IR with one constructor per family of emitted block
(about 24), each with one emitter, one meaning over field and group values, and one lemma proved
once. Decisions the Rust generator makes on emitted text (native-gate knapsack, text-keyed sharing,
peepholes, rolled versus unrolled loops) are choice functions whose result is plain IR data:
correctness is proved for any well-formed choice, and the functions themselves are ported literally
because only byte identity depends on them. The headline theorem composes an exact lowering theorem
(emitted code computes the IR's meaning) with an algebra theorem (the meaning agrees with the
Reference verifier outside the named exclusions).

## Considered Options

- **One direct proof**, each emitted block against the Reference verifier. Rejected: every memory
  proof would carry the exclusions, nothing is testable before it is proved, and no surveyed project
  proves a family of generated outputs this way. The earlier attempt on `formal/baseline` had this
  shape and did not close.
- **A general low-level IR** (SSA over field operations). Rejected: the Rust output is not the image
  of a generic lowering, so byte identity could not be met.
- **A line-by-line port of the Rust generator.** Rejected as the default: it would carry over
  string-level emission and re-parsing. Kept only for the choice functions and the quotient
  pipeline, where the internal representation is visible in the output.

## Consequences

- Memory is described only through the layout, as named word-sized slots, with one shared
  definition of "unchanged outside these slots". Proof files contain no literal Yul.
- The quotient interpreter is proved once for all bytecode, because the bytecode lives in the
  verifying-key contract.
- A change to what the Rust generator emits means changing a constructor, its emitter and its lemma
  together; a change to how it chooses touches only a choice function.
- Choice results are well-formed by construction wherever possible (a shared subexpression is an
  explicit binding in the IR; a set of natively compiled gates is any set). The coverage theorem
  then says nothing about the ported heuristics. A choice function gets its own proof only where
  this is impossible.
