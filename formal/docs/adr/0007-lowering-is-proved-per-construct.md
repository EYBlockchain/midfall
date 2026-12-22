# Lowering is proved per construct, not per block family

ADR 0001 gave each block family one emitter, one meaning and one lemma. The contract has 32 block
kinds, and most are built from the same few constructs, so we prove the constructs instead: a pure
word expression, a line of assignments and stores with revert guards, a counted loop, a precompile
call site, each Yul helper function, and the quotient interpreter. These six theorems are the
**kernels**. A block family is then a value of the IR built from kernel constructs, with one
generic emitter, a computed signature and a meaning that is a fold; it has no lowering proof of
its own. A family lemma in the shape of ADR 0001 remains the fallback for a block the kernels do
not fit.

Addresses and loop bounds are known when the generator runs, and data is not. The generator
computes every address and checks that each store lands on the slot the IR names. The kernels are
proved for IR values that pass this check, and the coverage theorem proves the check passes for
every supported key.

Decided 2026-12-21. This refines ADR 0001 and replaces its "one lemma per family"; the rest of
ADR 0001 stands.

## Considered Options

- **One hand-written lemma per family** (ADR 0001 as written). Kept as the fallback. As the
  default it repeats the same loop and frame reasoning in about a dozen files, and every change
  of a template at a re-pin breaks a proof.
- **A generic abstraction of all Yul to a functional program on word-addressed memory.** Rejected:
  the lowering proof becomes one theorem, but which word holds which value then has to be
  re-established inside the algebra proofs, with address arithmetic and reused memory.

## Consequences

- The IR is close to the emitted text: a statement of the IR prints to one statement of Yul, and
  carries the slot it writes. Byte identity is met by building the right IR value, not by a
  printer per family.
- What a block reads and writes is computed from its IR value, so a write that the layout does not
  know about cannot exist. This is the class of the Lagrange table bug.
- Loop invariants about values (what a slot holds after `i` iterations) move to the algebra
  proofs, where they are statements about a fold with no memory and no Yul.
- A template that changes at a re-pin changes an IR builder. A lowering proof changes only if a
  new construct appears.
- The `Straight` and `Loop` kernels are the riskiest new proofs. The prototype has to show they
  can be proved in the general form; where one cannot, the blocks concerned fall back to a family
  lemma.

## Status of the evidence

Updated 2026-12-21 after prototype round 3. The decision is unchanged; its form is now fixed.

- The constructs are the constructors of **one annotated code type**: Yul with the slot name at
  each memory access, loops annotated per iteration and helper calls per call site. There is one
  static check, a partial evaluator that computes every address and loop condition, and one
  soundness theorem by induction over the type. The separate `Straight` and `Loop` theorems of
  round 1 are retired.
- It was run on real code: 93 lines of the deployed contract with three helpers passed the check
  on the first attempt, and soundness applied with no lemma about that code.
- Helper functions are not summarised. A helper's body is checked at each call site.
- Still to join the type: precompile calls, `keccak256` and the closing `return` (round 4).
- The quotient interpreter stays a hand-proved block, entered through a table of such blocks.
  Its control flow depends on bytecode read at run time, which the check cannot follow.
- Not yet shown: that the check accepts for every key (coverage). It was evaluated on concrete
  code only.
