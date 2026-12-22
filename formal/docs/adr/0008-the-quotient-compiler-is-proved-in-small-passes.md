# The quotient compiler is proved, in small passes over a normal form

The per-circuit arithmetic of the verifier (the quotient program and the Yul of the native
callbacks) is produced by a compiler of about 6,900 lines of Rust with several fusions. The
Lean generator contains a port of it, and that port is **proved**: for every supported circuit
it emits a well-formed program, and running the program computes the sum the reference verifier
computes. So `Coverage` and `Algebra` are theorems in advance for this part, as for every other.

The port is **not a mirror of the Rust code**. It is a sequence of small passes over a normal
form, each with one proof, and one proof per fusion, in the manner of CompCert, CakeML and
fiat-crypto. Every definition cites the Rust lines it reproduces. That the passes together emit
the bytes the Rust compiler emits is tested against the Rust generator, like all byte identity
(ADR 0002).

Decided by the user on 2026-12-22, in two answers of the grilling after milestone M2.

## Considered Options

- **Check the compiler's output instead of proving it.** The generator would evaluate the
  generated code on symbols, obtain polynomials, and compare them with the reference's gate
  expressions; the comparison is proved once. `Lowering` and `Algebra` then hold for every
  output with no theorem about the compiler, at an estimated fifth of the work, and the direct
  quotient evaluator is covered by the same check. Rejected: for this part no theorem would say
  in advance that generation succeeds on a supported circuit; success would be observed per
  circuit by running the generator.
- **Check now, prove later.** Rejected with the previous option; it pays for both.
- **Mirror the Rust code function by function.** A reviewer could read the two side by side,
  and an upstream change would map one to one. Rejected: the proofs would have to follow Rust's
  control flow and shared mutable state, which makes them longer and less standard.

## Consequences

- The acceptance lemmas of the interpreter's arms ("every well-formed program is accepted") are
  needed; they are what `Coverage` uses.
- Each fusion costs a preservation proof. A fusion that is not yet proved makes the generator
  fail on a circuit that needs it; the deployed Nightfall set comes first.
- An upstream change to the Rust compiler has to be mapped onto the passes by hand, and byte
  identity for it is only as good as the differential tests. The Rust toolchain is installed
  for those tests.
- The direct quotient evaluator, once merged, needs its own port and proof.
