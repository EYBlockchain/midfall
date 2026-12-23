# Architecture of the certified generator

Read this first. It says what is claimed, how the proof is organised, and where the proof
stops. Every section points to the place in [SPEC.md](SPEC.md) that gives the definitions and
code. Decisions and their reasons are in [PLAN.md](PLAN.md) §3 and in [adr/](adr/); the
vocabulary is in [../GLOSSARY.md](../GLOSSARY.md); the full account, with code and with each statement
in words, is `design.tex` (`design.pdf`).

State of the text: 2026-12-22.

## 1. What is built

A Lean 4 function

```lean
gen : Hash → GenInput → Except GenError Artifacts
```

that produces the same two Solidity files as the Rust generator `proofs/solidity-verifier` at
the pinned commit: the verifier contract and the verifying-key contract. Theorems about `gen`
say that the verifier it prints accepts a call exactly when the Rust verifier in `proofs/src`
accepts the proof the call carries.

- It is a **verified** generator: the theorems are about the function, for every input. It may
  run checks on its own output and fail; it never returns an unchecked result.
- The Rust generator is not changed. Where it has a defect, the Lean generator reproduces the
  bytes in layout mode `pin` and repairs it in layout mode `raised`.

## 2. What is claimed

All statements are in `Midfall/Statements.lean`, each a `Prop` about a generator (SPEC §2). The
first two rows are the ones that security rests on: the first says what the contract accepts in terms of
the Rust verifier, the second leaves no call out where the first is silent (A1), and implies the first.

| Statement | In words | Assumes |
| --- | --- | --- |
| `SoundDespiteFailures` | Returning `true`, whatever the gas, implies that Rust accepts, unless A1 or A3 occurs (in A2 Rust accepts) | as `CertifiedGenerator`, without the bound on solc's memory |
| `SoundDespiteFailuresZeroSafe` | Returning `true`, whatever the gas, implies that the *zero-safe verifier* accepts, unless A3 occurs on its run. That is the Rust verifier with one line changed: it multiplies where Rust divides by a lookup denominator and panics on zero (PLAN §3, decision 157) | as `SoundDespiteFailures`; nothing about zero denominators |
| `CertifiedGeneratorZeroSafe` | Returns `true` iff no value and the zero-safe verifier accepts, unless A2 or A3 occurs on its run | as `CertifiedGenerator`; nothing about zero denominators |
| `Lowering` | A call returns `true` exactly when it carries no value and the meaning of the generated code accepts | `gen` succeeded; `Linked` |
| `Algebra` | The meaning accepts exactly when the Rust verifier accepts, unless the call is excluded | also: honest precompiles, the EIP-2537 model, the input encodes the key |
| `CertifiedGenerator` | The two composed: returns `true` iff no value and Rust accepts, unless excluded | both lists |
| `EveryRunAgrees` | If some run of a call returns `true`, every run of it does, whatever `gas()` reports; so "returns `true`" needs no "some" | `Linked` (PLAN §3, decision 112) |
| `Coverage` | `gen` succeeds on every supported input | the input is in the supported class |
| `FailureMonotone` | If the call returns `true` when precompile calls may fail, it returns `true` when none fails | `Linked` |
| `GuardFailsClosed` | In layout `raised`, if solc reserved memory past the layout's base, no call returns `true` | `Linked` |
| `PrintedText` | A small trusted reader finds in the two printed texts the Yul and the key bytes that the other statements speak of | `gen` succeeded |
| `CertifiedText` | `CertifiedGenerator` with the two printed strings as its subject: for the trees and the key that the trusted reader finds in them, a call returns `true` iff no value and Rust accepts, unless excluded (PLAN §3, decision 117) | as `CertifiedGenerator`; the key contract's code is `0xfe` and the bytes read from the key's text |
| `MemorySafe` | In a linked deployment, the main block neither writes nor depends on memory between `0x80` and the layout's base | `Linked` (PLAN §3, decision 56) |
| `MemorySafeDespiteFailures` | The same in runs in which any precompile call may fail; the possible ends do not depend on that memory | `Linked` (PLAN §3, decision 158) |

- **The meaning** is a total function on 256-bit words with no Yul and no addresses in it. It
  is the interface between the two halves: `Lowering` is about code and holds for every
  behaviour of the precompiles and every hash; `Algebra` is about mathematics and never
  mentions Yul.
- **The exclusions** are three named events on which contract and Rust verifier are known to
  differ (SPEC §2.5): a zero lookup denominator on which Rust panics, an evaluation challenge
  in the domain on a proof Rust accepts, and an accumulator whose two pairing equations both
  fail while their random combination holds. For a generated contract Lean proves what the first
  one is in terms of the key: some lookup input has `f(x) + β = 0` (`linearize_panics_iff_gen`).
  Against the zero-safe verifier the first is no exclusion.
  That a prover cannot use them is an argument: its counts are proved
  (`Midfall/Proofs/Rarity.lean`), the step from counts to odds is not (SPEC §2.5).

## 3. The pipeline and the layers

```
 GenInput ──Plan.build──► plan records ──builders──► annotated code ──check──► accepted
 (key, SRS points,          (counts, offsets,          (Yul + slot and           │
  options)                   layout, quotient           count annotations)       │ erase, wrap in
                             program, schedule)                                  ▼ the shell, print
                                                                            .sol text

 .sol text
    │  printed from one syntax tree; read back by a small trusted reader
 Solidity shell model around the Yul block     (vendored Yul semantics)
    │  LOWERING: the code is accepted by the check, and the check is sound
 meaning on words: Store → next Store | reject | returned word
    │  ALGEBRA 1: the words are field and group values
 typed program: the contract's algorithm on field and group values
    │  ALGEBRA 2: same verdict as the Rust verifier, outside the exclusions
 Reference verifier (audited Lean port of proofs/src)
```

SPEC §3 has the table of layers and the step-by-step assembly of the headline theorem.

## 4. The central technique: annotated code and a proved check

The generated contract writes to memory at addresses computed when the generator runs. A
direct proof would reason about those addresses in every block. Instead (SPEC §5; ADR 0007):

1. **Annotated code.** The generator's intermediate form is Yul in which every memory access
   names the slot it touches (a region and an index) and every loop carries its count.
   Erasing the annotations gives the Yul that is printed.
2. **The check.** A Boolean procedure walks the code once with a static state: the variables
   in scope, the values known at generation, and the set of slots whose memory holds a
   meaningful word. It accepts if every annotation agrees with the address the code
   computes, every slot read was written before, and no write leaves the layout or touches
   the read-only region. The layout may also name fixed tables, words the code stores itself with
   values known at generation (PLAN §3 decision 62).
3. **Soundness, proved once.** By induction on the code, one case per construct: if the check
   accepts and the invariant holds at the start, then every run of the erased Yul ends as
   the meaning says, a run exists, and memory outside the layout is unchanged
   (`sound`, `soundL`, `holds_block_any`).
4. **The generator runs the check** on its output and fails if it refuses. So `Lowering`
   needs no proof per block: `gen` succeeded, hence the check accepted, hence soundness.

The invariant (`Inv`) relates a static state, a store and an EVM state: the scope is as the
check says, known variables have their values, meaningful slots hold the store's words, the
call frame has not halted, the failure flags are consistent, and the key's variable holds an
address whose code is the generated payload.

## 5. What each block family owes

A family is a **builder**: a function from a plan record to annotated code with printing
decorations. It owes three things, each serving one statement.

| Part | Statement about the builder | Serves | Technique |
| --- | --- | --- | --- |
| Printed text | equals the Rust output | byte identity | tests against the deployed contract and the Rust generator |
| Acceptance triple | the check accepts its code for every plan | `Coverage` | the check is monotone; triples compose; loop rules with states indexed by the iteration (SPEC §5.8) |
| Meaning lemma | the meaning of its code is a named function on words | `Algebra` | rewriting with the rules for sequences and loops (SPEC §5.9) |

For one concrete contract the acceptance triple is not needed: the check is simply run
(milestone M3, for the deployed Nightfall verifier).

## 6. The quotient: an interpreter with its compiler, or one function per identity

The contract evaluates the quotient identities with a bytecode interpreter whose program is
stored in the key contract (SPEC §7).

- **The interpreter is checked code.** The generator knows the program, so the check knows
  the opcode at each iteration: a read of the read-only region carries its value, and a
  `switch` on a known value checks one arm. No proof steps through the interpreter's Yul.
  Proved: the check accepts the loop for every well-formed program, and its meaning is the
  reference interpreter `Qvm.run`.
- **The compiler** from identities to the program is ported as small passes over an affine
  normal form, each proved against the reference's evaluation of expressions (SPEC §7.4;
  ADR 0008). Its choices (which gates are compiled natively, which shapes are fused) are data
  that cannot change the meaning.
- **The chain state.** The key's address is known only at deployment. The invariant says its
  code is the payload; `Linked` provides that.

With the option `quotientLowering := .direct` there is no interpreter (ADR 0009; PLAN §3, decision
107). The verifier has one Yul function for each gate identity, printed node by node from the gate's
expression, and the key contract has only a table of constants. It starts with the pass that the
interpreter's compiler starts with. Its own passes find long sums over neighbouring columns, place
the words, and print; each has its proof. The permutation, the lookups and the trash arguments are
printed by the same emitters for both. Both quotients are one record for the rest of the generator
(`QuotientSection`: functions, a block, constants), and the fourteen statements hold for both.

## 7. The algebra theorem

Proved in two steps through one intermediate program (`STAGES.md`):

1. **Words are typed values.** Under the precompile hypotheses, the meaning on words computes what
   the typed program computes on field and group elements; on malformed input both reject. One
   theorem for each section of the code, all of one form (`Refines`).
2. **The typed program accepts when the Reference does.** Stage by stage: transcript, accumulator,
   Lagrange and public inputs, quotient and linearization, multi-open, pairing. The three
   exclusions enter in this part.

Field and group are abstract (ADR 0004): any prime-order groups with a pairing, and any hash.

## 8. What is proved, tested, assumed

| | What | How it is covered |
| --- | --- | --- |
| Proved | The statements of §2, for the Lean generator | Lean, with the axioms `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide` |
| Tested | The Lean generator's text equals the Rust generator's | CI on a corpus, per ADR 0002; never a theorem |
| Tested | The Reference is the Rust verifier | conformance replays of Rust traces, which test the transcript's values and not the order in which the port reads; the same verdict on 198 calls with an accumulator, Nightfall's four recorded proofs among them, and on 698 without one, 34 of them with untruncated challenges (`midfall-accumulator-proofs`); the "Rust" verdict on an accumulator uses a decoder of the test, since Rust has only an encoder; the same verdict on 6,095 calls of 193 generated keys, from random circuits and changed shapes (`corpus/generated`, PLAN §3 decision 127, run by hand); the same results as 19 parts of the real Rust code on random inputs, with 76 planted errors all noticed (`midfall-function-runs`); line-by-line audit (`port-audit.md`) |
| Tested | The meaning of the generated contract is what the compiled contract does | the same verdict as the contract in `revm` on 752 of these calls, for both ways to compute the quotient (the generator refuses the keys of the other 144) |
| Tested | In layout `pin`, solc's own memory use does not collide with the verifier's | per compiled contract and key (`tools/spillcheck`): tested on the executed paths; statements that were not executed either cannot touch solc's memory or cannot run with this key; the constructor is run too. Layout `raised` does not need it |
| Tested | A given pair of contracts, printed by Rust, is the text of the Lean generator | per pair, before its deployment (`tools/release.py`, PLAN §3 decision 103) |
| Assumed | Nobody knows the secret of the setup in the key contract | no theorem can notice it: the Rust verifier accepts the same forged proofs. `tools/release.py` accepts two ceremony setups and no other (register, D6) |
| Proved | Both printed texts say what the verified trees and the key's bytes say, as a small reader reads them (`gen_printedText`) | Lean, as above |
| Assumed | solc reads a text as that reader does, or refuses it | the reader is `Midfall/Spec/Text.lean`, about 240 lines of code; run on 38 recorded outputs and the deployed pair, with 69 changed texts and trees (`midfall-printed-text`); compared with solc's own syntax tree, the constructor's probe included (`tools/solctokens.py`) |
| Assumed | The Yul semantics (vendored from powdr) and the model of the Solidity shell around the assembly blocks | read and reviewed (SPEC §4, §12) |
| Assumed | solc and its optimiser compile the text as the Yul means; the EVM runs it | outside the proof (ADR 0003) |
| Assumed | The precompiles implement BLS12-381 as EIP-2537 says | the hypotheses `HonestPrecompiles`, `Eip2537.Holds`. The first is about the inputs that the contract can send, by their shape (`SentByContract`), and no others: 192 bytes with the lengths 32, 32, 32 for MODEXP, 256 for G1ADD, a positive multiple of 160 for G1MSM, 768 for the pairing (PLAN §3, decision 155) |
| Assumed | The deployment is linked: the verifier's immutable is the address of the generated key contract | the hypothesis `Linked` |
| Assumed | The input's bytes encode the intended key | the hypothesis `Decodes` |
| Assumed | For a concrete key: compiled Lean computed `gen H I = .ok A` correctly | Lean's compiler and runtime are trusted for that run; the kernel does not re-check it (SPEC §5.10) |
| Not claimed | That the proof system is sound; that the hash is Keccak-256 or a random oracle; gas; the constructors | the claim is equivalence with the Rust verifier |

## 9. Where things stand

| Part | State |
| --- | --- |
| Statements, exclusions, shell model, supported class | written; two composition theorems proved |
| Reference verifier | ported, audited, replays two Rust traces; agrees with Rust on 198 calls with an accumulator |
| Code type, check, meaning, soundness in three worlds, failure monotonicity for any accepted code, memory-safety reduction, block theorem, text link | proved, in the tree |
| Read-only region, `switch`, key load | proved, in the tree (milestone M2) |
| A vertical slice of the deployed contract, end to end | proved (milestone M1) |
| Interpreter: acceptance and meaning | proved, in the tree, for the eighteen opcodes of version 1 (the deployed contract uses eleven); the native bodies are parameters of the block theorem and are supplied by the theorems on native gates, permutation, lookups and trash; the pairwise group of `modarith7` is excluded (SPEC §18.12) |
| Builders with text tests | transcript, key section, the whole interpreter block, helpers: 60 comparisons with the deployed text |
| Whole deployed contract printed from one value, byte for byte, and its main block checked (milestone M3) | done (`test/nightfall`, `reviews.md` R1) |
| Quotient compiler | ported; correct, well formed and total, proved (PLAN §3, decision 86) |
| Direct quotient, an option | built and proved (PLAN §3, decision 107); the same bytes as the pinned Rust generator with the direct mode of an unmerged branch added by a patch, on the same 23 circuits and on Nightfall's two |
| The planner, from the key to the plans, and the generator `gen` | ported; the same bytes as Rust on 23 recorded circuits and on the 348 generated keys inside the class (decision 127) |
| The fourteen statements for `gen` | proved; the trusted files are approved (`reviews.md`, R4 to R6; PLAN §3, decisions 95, 112, 132 and 153; for a part of the last changes the approval was given in advance, `reviews.md`, R7) |
| The counts behind the rarity of the events | proved (`Midfall/Proofs/Rarity.lean`, PLAN §3, decision 113); the odds are an argument (SPEC §2.5) |
| `gen` run on Nightfall's own key | done: both deployed files, byte for byte (PLAN §3, decision 97; `corpus/nightfall-key`) |

## 10. Where to read

| Topic | Spec | Code |
| --- | --- | --- |
| Statements and assumptions | §2 | `Midfall/Statements.lean`, `Midfall/Spec/` |
| Yul semantics and worlds | §4 | `Midfall/Ir/World.lean`, `Midfall/Proofs/Yul/` |
| Code type, check, meaning | §5.1 to §5.5 | `Midfall/Ir/{Code,Expr,Check,Sem,Layout}.lean` |
| Soundness | §5.6 | `Midfall/Proofs/Lowering/` |
| Acceptance | §5.8 | `Midfall/Proofs/Coverage/` |
| Meanings | §5.9, §10 | `Midfall/Proofs/Algebra/` |
| Interpreter and compiler | §7 | `Midfall/Ir/Qvm/`, `Midfall/Ir/Blocks/Quotient/`, `Midfall/Examples/Qvm.lean`, `test/qvm/` |
| Printing | §9 | `Midfall/Gen/`, `Midfall/Proofs/Text/` |
| Shell, deployment, memory safety | §12 | `Midfall/Spec/Shell.lean`, `Midfall/Proofs/Lowering/Window.lean` |
| Proof discipline and documentation standard | §13 | |
| Other projects | §16 | `comparison-decision47.md` |
| Prototype measurements | §18 | |
| File tree and proof tree | PLAN §5 | |
| Findings in the contract and generator | | `contract-improvements.md` |
