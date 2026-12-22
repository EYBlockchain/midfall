# The direct quotient is an option, and it is proved like the interpreter

The verifier must evaluate every identity of the circuit at one point. It can do this in two ways.
The Rust generator at the pin writes a program for a small interpreter: the program is data in the
key contract, and the verifier has the interpreter. The Rust branch `quotient-hybrid` (commit
`d5a7e306`, not merged) has a second way, the *direct* quotient: the verifier has one Yul function
for each gate identity, written node by node from the gate's expression, and the key contract has
only a table of constants. It costs less gas and more code. For Nightfall a valid call costs
1,060,040 gas instead of 1,271,794, and the verifier has 21,816 bytes instead of 20,485.

The Lean generator has the direct quotient as the render option `quotientLowering`. The default is
the interpreter, whose output does not change. All nine theorems hold for both values of the
option; no statement got a new hypothesis for it.

Decided by the user on 2026-12-22 ("i want the direct quotient proved and included as option"). How
it is built is my decision under ADR 0008, which had already asked for "its own port and proof".

## How it is built

Small passes, one proof each, as ADR 0008 asks:

1. **Lowering** (`lowerN`): the gate's expression with every query replaced by a word of memory. The
   interpreter's compiler uses the same pass and its theorems.
2. **Recognition** (`Direct/Recognize.lean`): sums `Σ cᵢ xᵢ` over neighbouring columns and sums
   `Σ cᵢⱼ xᵢ yⱼ` whose coefficients depend on `i + j` become one node each. Preservation: the new
   expression has the same value.
3. **Placing** (`Direct/Place.lean`): each word of a vector, a table or a constant gets its address.
4. **Emission** (`Direct/{Tree,Functions,Section}.lean`): the functions, the helpers and the section
   that calls them. Preservation: each line has the value of its node.
5. **The other identities**: the permutation argument, the lookups and the trash arguments are
   printed by the emitters that the interpreter's contract uses. These have a parameter now, the way
   to add up (`Folding`): `A := A·y + v`, or `A := A + y^(m-1-j)·v`. Each has one proof, for both.

The two quotients meet in one record, `QuotientSection`: functions, a block and constants. The rest of
the generator, and the proofs about it, do not know which quotient they have.

## What had to be added

- **Two statement forms** in the annotated code: a helper call inside an expression
  (`ACode.withCall`), because Rust writes `addmod(sum_exprs(…), x, r)`; and `let x` without a value
  (`ACode.let0`). Both are trusted definitions, since the meaning of the code is part of the
  statements. Each has its lowering theorem.
- **A layout** for a loop on one line (`ForLayout.flat`); it changes no meaning.
- **Comments that cannot be code.** Rust writes the names of gates and constraints into comments. A
  name with a line break would end the comment, and the rest would be code. The Lean generator prints
  a fixed text instead of such a name (`note`).
- The key's word 11 (the hash of the interpreter's certificate) is 0: there is no certificate.

## Considered options

- **Check Rust's output for each circuit** instead of a proof. Rejected in ADR 0008.
- **A second, separate generator.** Rejected: everything except the quotient would be there twice,
  with its proofs.
- **Prove only the arithmetic and let the checker accept or refuse the code.** Then `Coverage` would
  not hold for the option. Rejected for the reason of ADR 0008: success would be observed, not
  proved.
- **Mirror Rust's emitter with its mutable state.** Rejected in ADR 0008.

## Consequences

- That the Lean text is Rust's is tested, not proved, as always (ADR 0002): both contracts are equal
  byte for byte on the 23 recorded circuits that the generator takes and on Nightfall's two
  (`midfall-direct`, `midfall-generate --direct`). The generator refuses the same two recorded keys of
  version 1 as with the interpreter.
- Rust's direct quotient is on a branch that nobody has merged. Lean certifies a deployed contract by
  comparison with Rust's text (PLAN, decision 101). So the option is of use for a deployment only when
  the Rust text comes from a commit that the user has chosen. The pin stays where it is (decision 102).
- A family emitter that changes in one mode changes in both.
