# Formal verification of the Solidity verifier

The Lean 4 development that proves the on-chain halo2 verifier contract agrees with the Rust
verifier. This glossary fixes the words used in its statements, documents and reviews.

## Language

**Rust verifier**:
The halo2 proof verifier implemented in `proofs/src` (`prepare` followed by `Guard::verify`).
_Avoid_: native verifier, off-chain verifier

**Rust generator**:
The crate `proofs/solidity-verifier`, which emits the verifier contract sources for one verifying key.
_Avoid_: Solidity generator, codegen, the templates

**Reference verifier**:
The Lean 4 port of the **Rust verifier**. It is the left-hand side of every correctness statement.
_Avoid_: Lean verifier, spec, native verifier

**Certified generator**:
The Lean 4 program that emits the verifier contract sources for one verifying key, with a theorem,
proved once for every supported input, that the emitted contract agrees with the
**Reference verifier**. No check on an individual output is part of that theorem.
In Leroy's terms (CACM 2009, §2.2) it is a *verified* compiler: its theorem is "if it succeeds,
the output is correct". It may run verified validators on its own intermediate results and fail;
a failure is never a wrong output. It is not *certifying*: it emits no certificate for the user
to check.
_Avoid_: certifying compiler, validated compiler, translation validation, checked compiler

**Byte identity**:
The property that the **Certified generator** and the **Rust generator** emit the same files, byte
for byte, for the same input. It is established by comparing outputs, not by proof.
_Avoid_: golden match, textual equivalence, compat mode

**Pin**:
The single commit of the **Rust generator** against which **Byte identity** is measured. Moving it
is a deliberate step.
_Avoid_: baseline, target commit, reference revision

### Structure of the generator

**Block family**:
A set of emitted code fragments that share one shape up to parameters. It is produced by a
**Builder** from **Constructs**. It has no lowering proof; it owns an **Acceptance triple** and
a statement of what its **Meaning** computes.
_Avoid_: template, row, stage

**Annotated code**:
The generator's intermediate form of the contract: Yul statements that carry, for every memory
access, the **Slot** it touches, and for every loop its count. It erases to Yul, it has a
**Meaning**, and it is what the **Check** runs on.
_Avoid_: IR term, decorated Yul, syntax tree

**Construct**:
A constructor of **Annotated code**: a `let`, an assignment, a store, a copy, a guard, a counted
loop, a switch on a known value, a helper call, a precompile call site, the key load, a return.
The soundness of the **Check** is proved once, with one case per construct.
_Avoid_: kernel (that word is kept for Lean's proof checker), primitive, tactic

**Check**:
The Boolean procedure the generator runs on **Annotated code**: every annotation agrees with the
address the code computes, every slot read was written before, and no write lands outside the
**Layout** or on the **Read-only region**. Proved sound once: accepted code, run as Yul, ends as
its **Meaning** says.
_Avoid_: validator, type checker, lint

**Builder**:
A function from a plan record to **Annotated code** with its printing decorations. One per
statement group of the contract, for every key.
_Avoid_: template, emitter, macro

**Acceptance triple**:
The statement that the **Check** accepts a piece of code started in one static state and ends in
another. Proved per **Builder**, for every plan; together these make the **Coverage theorem**.
_Avoid_: Hoare triple, block contract

**Meaning**:
The total function on **Stores** that a block, or the whole IR, denotes. It works on raw 256-bit
words, so it also describes runs on malformed input, and it contains no Yul and no byte addresses.
_Avoid_: contract algorithm, model, spec

**Slot**:
A named place a block reads or writes: one word of a named memory region, or a Yul variable that
outlives its block.
_Avoid_: pointer, offset, mptr

**Store**:
An assignment of a 256-bit word to every **Slot**. Field and group values appear only as a view of
a store, in the **Algebra theorem**.
_Avoid_: state, memory, environment

**Layout**:
The assignment of a byte range to every memory region. Two regions may share bytes when they are
never live together.
_Avoid_: memory map, arena

**Block contract**:
The statement that the emitted code, run from a state representing a **Store**, ends as the
**Meaning** says and leaves every byte outside its footprint unchanged. It follows from the
**Check** having accepted the code; no block has a contract proof of its own.
_Avoid_: summary, Hoare triple, row lemma

**Typed program**:
The contract's algorithm, in the contract's order, written on field and group values with no words
and no memory. It sits between the **Meaning** and the **Reference verifier** in the
**Algebra theorem**.
_Avoid_: high-level spec, mid-level model, abstract contract

**Opening schedule**:
The value that fixes how the multi-open check is emitted: the rotations, the point sets with their
commitments, and the ordered terms of the final multi-scalar multiplication.
_Avoid_: PCS plan, intermediate sets

**Choice function**:
A function that decides how something is emitted without affecting its **Meaning**, such as which
gates get native code. Its result is data in the IR.
_Avoid_: heuristic, optimisation pass, planner

### Statements

**Exclusion**:
A named event, defined on the calldata's own challenges, on which the contract and the
**Reference verifier** may give different verdicts.
_Avoid_: side condition, degenerate case, negligible event

**Setting**:
The abstract mathematics a statement is about, in one record: three groups with a pairing, the formats
of their points, a verifying key and a setup. It is *faithful* to an input and a chain when the six
assumptions of `Setting.Faithful` hold.
_Avoid_: model, environment, instance

**Lowering theorem**:
The statement that the emitted code computes the **Meaning** of the IR exactly, with no
**Exclusion**.
_Avoid_: compiler correctness, simulation theorem

**Algebra theorem**:
The statement that the **Meaning** of the IR agrees with the **Reference verifier** outside the
**Exclusions**.
_Avoid_: Theorem A, equivalence theorem

**Failure monotonicity**:
The statement that if the contract returns `true` in a world where any precompile call may fail,
it returns `true` when none fails. It carries the result across running out of gas.
_Avoid_: gas safety, gas theorem, robustness

**Read-only region**:
The memory region the key load fills with the payload. Its content is known at generation, and
after the load no generated code writes it. A read of it is a constant to the check.
_Avoid_: ROM, code segment, constant pool

**Well-formed program**:
A quotient program that the Boolean check `Qvm.wf` accepts: every instruction finds the stack
depth it needs, every index and address it carries names a slot that earlier code wrote, and
the payload continues far enough after it. The check accepts the interpreter for exactly these.
_Avoid_: valid bytecode, safe program

**Linked deployment**:
A chain state in which the authorised verifying-key address holds exactly the generated payload and
the verifier runs the generated code bound to that address. Every statement about a call is made
over such states.
_Avoid_: deployment hypothesis, pinned VK, entry frame

**Supported class**:
The condition on the generator's input alone under which generation is proved to succeed. It never
refers to whether generation succeeds.
_Avoid_: valid inputs, well-formed inputs

**Coverage theorem**:
The statement that every input in the **Supported class** generates successfully.
_Avoid_: totality, completeness of the compiler

**Departure**:
A place where the **Certified generator** emits different bytes from the **Rust generator** on
purpose, because the Rust output is wrong or unsafe there. Some concern single inputs; the
`raised` **Layout mode** concerns every input. Each one is listed in the **Bug register**.
_Avoid_: deviation, patch, fix mode

**Layout mode**:
The choice of where the low memory regions start. `pin`: at `0x80`, as the **Rust generator**
at the **Pin**; this is the mode **Byte identity** is tested in. `raised`: at `0x1000`, with the
**Layout guard**; the default.
_Avoid_: safe mode, profile, variant

**Shell**:
The Solidity of the verifier contract outside its assembly blocks: the selector switch, the
value check, the ABI decoder, the read of the immutable. It is modelled in Yul and trusted, and
compared with solc's output.
_Avoid_: wrapper, prelude, boilerplate

**Spill window**:
The memory from `0x80` up to the address below which solc keeps stack variables it moved to
memory. solc chooses its size per contract.
_Avoid_: scratch space, reserved area, stack memory

**Memory-safe promise**:
What solc requires of an assembly block marked `memory-safe`: it uses only Solidity's scratch
space and memory above the free-memory pointer. solc moves variables into the **Spill window**
only when every block makes the promise.
_Avoid_: memory safety

**Layout guard**:
The first statement of the main block in the `raised` **Layout mode**: it rejects the call when
the free-memory pointer is above the start of the layout, so a larger **Spill window** than the
layout allows for cannot go unnoticed.
_Avoid_: assertion, sanity check

**Compiled free pointer**:
The value solc writes into the free-memory pointer at the start of every call: `0x80` plus the
size of the **Spill window**. The generator does not know it. It is a parameter (`fmp`) of the
shell model and of every statement about the contract's verdict.
_Avoid_: memoryguard, initial free pointer, heap start

**Spill gate**:
The test `tools/spillcheck`: for one verifier in the `pin` **Layout mode**, compiled by a given
solc, it runs accepting and failing calls and reports every read by the verifier of a byte that
solc's moved variables wrote last, and the reverse.
_Avoid_: memory audit, fuzzer

**Bug register**:
The file `docs/contract-improvements.md`: every defect or hazard the formalisation finds in the
contract or the **Rust generator**, with severity, evidence and status.
_Avoid_: notes, findings list, TODO
