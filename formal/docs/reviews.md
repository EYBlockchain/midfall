# Review points: the reports

The written reports of the review points of PLAN.md §7.1 (decisions 63 and 66). Work went on after
R1, R2 and R3; it stopped at R4, which the user approved on 2026-12-22 (decision 95). R4 is kept as
it was put to them, with the answers at its end.

## R1. The whole deployed contract is printed and checked (2026-12-22)

**Result.**

- One Lean value, `nightfallMain` (`test/nightfall/AssemblyPieces.lean`), gives the deployed
  verifier `Halo2VerifierFee12345B8.sol`: **all 3,495 lines are equal, byte for byte**. The key
  contract is equal too.
- The code of the whole main block, taken from the same value, **passes the check** (`checkL`) from
  the state in which the shell starts it, with its 19 precompile calls numbered in order. It takes a
  quarter of a second.
- `isBlockOf_parts` (`Midfall/Proofs/Text/Main.lean`) proves, for every plan, that the printed tree
  is the helper table and the erasure of the checked code.
- Every constant named in the assembly has the value the constants section declares (`namesAgree`).
- `tools/gates.py` with the two deployed files: all gates pass.

**What this gives for the deployed contract today**, by theorems already proved for every code the
check accepts (`holds_of_check`, `failure_monotone_of_check_any`, `memorySafe_of`): in every
execution, in a chain state where the key contract is linked, the Yul block behaves as the meaning
of its annotated code; a failing precompile never turns a rejection into an acceptance; and memory
outside the regions of the layout is not touched. The check on this contract was run by the
compiled program, not by Lean's kernel; the generator's theorem will not depend on such a run.

**What it does not give.** It says nothing on *what* the code computes: that is the algebra (phase
8). It is about one contract: "for every supported key" is coverage. The values in the plan are
still read from the contract by hand or by the tests, not computed from the key: that is the
planner, being ported. The step from the Yul block to a call of the contract is the shell theorem,
being proved.

**Read from the contract's text, not computed:** the steps of the identities computed inline, of the
four native identities and of the trash terms; the opening schedule. The tests print them again
and compare.

**Findings on the way** (all in `contract-improvements.md`): F24 to F34, and A5: the Rust *verifier*
panics on honest proofs of one recorded circuit, `ethereum-signature` (reproduced). Nightfall's
circuit is not affected. No finding makes the deployed contract accept a bad proof.

**Decisions open to veto:** PLAN §3, 69 to 74.

## R2. Trial T1: one gate through the quotient compiler (2026-12-22)

- **Statement** (`gate_correct`, `gate_run`): if the compiler accepts a gate, running the
  interpreter on the emitted instructions gives the value the Reference verifier's evaluator gives
  the gate, on a memory that holds the evaluations.
- **Cost:** 767 lines, against 890 estimated.
- **Design:** kept. The composing form is `Pushes`. Six recorded circuits need eight more
  instructions of the interpreter; they are being added.

## R3. Trial T2: the evaluation of `f` (2026-12-22)

- **Statement** (`fEval_sem`): for every list of non-empty point sets, the block's meaning stores the
  Reference's value `fEval`, and rejects exactly when the Reference fails.
- **Cost:** 1,062 lines, against 820 estimated (stop at 1,640).
- **Design:** kept, with one change: where the Reference has a function for a stage, the stage *is*
  that function, so that the comparison with the Reference needs no second proof. No fourth
  exclusion is needed for `x3`.

## R4. Statements, exclusions, assumptions (2026-12-22)

**State.** All nine statements are proved for the generator `Midfall.gen`, without `sorry`, with
Lean's three standard axioms. The proofs were finished in a review copy, and moved into the main tree
after the approval. The SHA-256 of each approved file is in `tools/statements.sha256`.

All gates passed on the review copy, with the deployed Nightfall files, except the one that waited for
your approval of the trusted files: 416 theorems reported, 36,306 declarations with only the three
standard axioms, every corpus and Nightfall test, and the test of solc's use of memory. Duplicate and unused lemmas are already removed
from it (109,207 to 105,035 lines of proof); that changed no trusted file and no main theorem.

**What was to approve:** the statements, the three exclusions, the class of supported keys, and the list
of what is trusted. Lean checks everything else.

### 1. The nine statements

`gen H I` takes a hash and an input (key, SRS points, options), and returns two Solidity texts and
the Yul of the verifier, or an error. For every hash and every input on which it succeeds:

| Statement | In plain words |
| --- | --- |
| **CertifiedGenerator** (the headline) | the deployed contract returns `true` on a call exactly when the call carries no value and the Rust verifier accepts the proof that the calldata encodes; except in the three events of §2 |
| Lowering | the Yul does what the annotated code means, for every behaviour of the precompiles |
| Algebra | the meaning of the code is the verdict of the Rust verifier |
| SoundDespiteFailures | if the contract returns `true`, the Rust verifier accepts: also when precompile calls fail, whatever the gas |
| FailureMonotone | a failed precompile call never turns a rejection into an acceptance |
| GuardFailsClosed | (layout `raised`) if solc reserved memory above the layout's base, the contract accepts nothing |
| MemorySafe | (layout `raised`) the main block does not touch the memory that solc may use for itself |
| PrintedText | the two texts say what the statements above speak of |
| Coverage | for every key of the supported class, `gen` succeeds |

The hypotheses of the headline: the contracts are linked (`Linked`); the input's bytes encode the
key and the SRS (`Decodes`); the point encodings are lossless (`G1CodecLaws`); the precompiles
compute what EIP-2537 says (`HonestPrecompiles`, `Eip2537.Holds`); the Rust verifier runs with its
own field constants and with dummy queries off; and, for the layout `raised` only, solc's free
memory starts at or below the layout.

### 2. The three exclusions

| Event | Rust | Contract | Can the contract accept a proof that Rust rejects? |
| --- | --- | --- | --- |
| A1: the product of the denominators of a lookup is zero at the challenge | panics | goes on, returns a verdict | yes, in this event |
| A2: the challenge `x` is in the domain (`x^n = 1`) | goes on, may accept | rejects | no |
| A3: two pairing checks fail and cancel in the one batched check | rejects | accepts | yes, in this event |

Each needs a hash output in a set that is tiny against the size of the field, or a relation between
hash outputs. That they are rare is an argument in prose (SPEC §2.5), not a theorem. Suggested changes
that would remove them: `contract-improvements.md`, A1 to A3.

Lean proves that these are the right events, in the direction that matters: Rust rejects every call in
A1 and A3 (`not_accepts_of_A1`, `not_accepts_of_A3`), so leaving them out hides no proof that Rust
accepts; and in A2 Rust does accept (`accepts_of_evalChallengeInDomain`).

### 3. The supported class

23 conditions on the input (`Supported.lean`; `COVERAGE.md` §6 has a table with recorded values).
23 of the 25 recorded circuits are inside. Most conditions are refusals of the Rust generator, or are
true of every key that Rust makes. **These refuse keys for which Rust prints a contract:**

| Condition | What is refused | Why |
| --- | --- | --- |
| `accNoTail` | an accumulator with scalars for fixed bases (decision 81, approved) | the place of a word in memory depends on the proof; the annotations cannot say that yet |
| `inV1` | embedded key, external quotient, traces, gas checkpoints, one `h`, fewer point sets | your choice of version 1 |
| `counts` | a fixed column opened at two rotations (`ethereum-signature`) | the Rust verifier panics on every honest proof (A5) |
| `lagrange` | public inputs and blinding rows above 173 together | Rust's contract would overwrite other data (F1) |
| `firstRun` | more than 67 public inputs, with two or more advice phases and no challenge after the first | Rust's transcript buffer is too small (F38) |
| `opening` | more than 8 point sets | length of a table |
| `quotient` | gates that need one of the instructions that are not proved; more than 256 constants | the instructions are not used by the recorded circuits |
| `quotient` | gates that read memory at or above address 65,536 (highest recorded: 35,680; Nightfall's own key passes) | Rust then writes addresses of four bytes; that form is not proved |
| `rotations`, `pointSetsFixed`, `gateReads`, `size`, `keyShape` | rotations as long as the table; no permutation and no lookup; gates that read no advice cell; counts above `2^15`; no fixed and no permutation column | needed by the proofs; no real circuit is near |

A condition too many makes `gen` refuse more keys. It never makes a wrong contract.

### 4. What is trusted

1. **The statement files:** `Statements.lean` (576 lines, most of them explanation) and `Spec/` (7,600
   lines, of which the class, the shell, the reader and the exclusions are what to read first). Also
   the five files of `Ir/` that define what code, layout and a precompile's answer are (`Sem`,
   `World`, `Layout`, `Expr`, `Code`). A gate now computes this list from the statements
   (`tools/TrustedClosure.lean`). `Coverage` also asks the planner in `Gen/` some questions; an error
   there could misstate the class, but not make a wrong contract.
2. **The port of the Rust verifier** (`Reference/`): that it is Rust's `proofs/src`. Audited line by
   line (`port-audit.md`), and replays two recorded Rust runs. It gives Rust's verdict on 198 calls with an
   accumulator, Nightfall's four recorded proofs among them (2026-12-22, `test/accumulator/`). Not a theorem.
3. **The semantics of Yul** (vendored) and the model of the Solidity around the two assembly blocks.
4. **The reader of the texts** (`Spec/Text.lean`, about 240 lines of code): that solc understands a text as
   this reader does, or refuses it. Compared with solc's own syntax tree on 81 texts.
5. **solc**, its optimiser, and the EVM. For the layout `pin`, which is the deployed one, also that
   solc's variables and the verifier's data, which share a part of the memory, never overwrite each
   other while they are needed: tested by `tools/spillcheck`, for each compiled contract, on the runs
   it makes. It finds no such case for Nightfall's (F14).
6. **Lean's kernel**; and, for one concrete key, that compiled Lean computed `gen` correctly.
7. **The precompiles**, as in §1, and that the chain has the Osaka rules.

**Not claimed:** that the proof system is sound; that the hash is Keccak-256; how much gas a call
needs; the size of the deployed code; anything about the constructors. **That the text is byte for
byte Rust's is a test**, not a theorem: equal on all 23 recorded circuits of the class.

### 5. Nightfall

- `gen` was run on Nightfall's own key (after your approval; PLAN §3, decision 97). It prints the
  deployed verifier (3,495 lines) and key contract, byte for byte, after Nightfall's renaming of the
  two contracts. So the nine theorems apply to the deployed pair, with the same assumptions and
  exclusions.
- The key is in neither repository. It was put together again from the deployed key contract and
  Moonlight's circuit; its digest is the deployed one (`corpus/nightfall-key/README.md`).
- When you approved, this was open: the pair was printed from records written by hand.

### 6. What changed in the trusted files since the last commit

- **Approved by you already:** one more law for the point codec; Rust's field constants
  (`RustConstants`); the reader of the texts; the statement `PrintedText`.
- **New:** `Supported` in its final form, with the vocabulary it needs; `PrintedText` moved into
  `Statements.lean`; the labels "proposed" removed from two statements. The formula of no other
  statement changed.
- **Small:** the meaning of the statement `pop` in `Ir/Sem.lean` (one line); three comments in the
  port that gave a wrong count.
- **In the files of `Ir/` that are newly on the list:** the layout may name tables whose words are
  fixed at generation (`Layout.tabs`), used for the opening (PLAN §3, decision 62); the code type has
  the statement `pop`, and a precompile call may print its input length as an expression. Both were
  needed to print the whole contract. `World` and `Expr` are unchanged.
- **After the audits:** the reader refuses a constant named like a word of Yul's (H6); corrected
  explanations, also in three files of the port. No definition of the port changed.

### 7. The audits

**First** (Fable 5.2): the final statements. It looked for hypotheses that contradict each other,
outputs that no statement ties down, texts that solc reads differently. It found one hole in the
reader, now closed (H6); prose that promised too much, now corrected; and that the claim on A1 in §2
rested on a fact that was not proved, now proved.

**Second** (two readers, Opus 5.6): what the first had not read. One compared the port with the Rust
verifier, function by function: no input on which they differ, in the build that is ported. The other
read the meaning of the intermediate language, the limits of the class against Rust's memory plan, the
assumptions on the curve and the encoding, and `spillcheck`: no error in a definition. They found:

- `spillcheck` said "no interference" for a contract whose runs had all stopped at the first test. It
  now says "not checked" unless a run ends in `return true`. Nightfall's result was and is a real one.
  The tool also makes each precompile call fail, and is now a gate with two planted errors as control.
- Four files that give the statements their meaning had no fingerprint. They have one now, and the
  list is computed.
- Wrong or missing explanations, among them the reason for `Linked` in `Algebra` and two rows of the
  table in §3. Corrected.

**Not read by any audit:** how a verifying key is exported from Rust and imported; the EVM's bytecode
(PLAN §3, decisions 93 and 94). That all assumptions together have one model in Lean, the third
item of this list at first, is now proved (decision 105).

### Your three answers

1. Are the statements, the exclusions and the trusted list what you want? **Yes** (2026-12-22). The
   proofs are in the main tree, and the trusted files have their new fingerprint.
2. May version 1 refuse accumulators with scalars for fixed bases (`accNoTail`)? **Yes: "refuse"**
   (2026-12-22; decision 96 has the history). Nightfall's accumulator has no such scalars.
3. Shall the Nightfall key be exported, so that `gen` is run on it? **Yes: "Rebuild and run"**
   (2026-12-22). Done: both texts are the deployed ones.

## R5. The fixes of the critical review (2026-12-22)

**State.** You asked for a critical review of the design ("roast"), then "apply the fixes from the
roast". The fixes are PLAN §3, decisions 112 to 116. Everything is proved with Lean's three standard
axioms, and every test passes. The four trusted files below are approved, and have their new
fingerprints.

**What changed in the trusted files** (`git diff` shows each line):

1. `Midfall/Statements.lean`
   - **New statement `EveryRunAgrees`** (decision 112): for the generator's contracts, if one run of a
     call returns `true`, every run of it that ends returns `true`, whatever `gas()` reports. Proved:
     `gen_everyRunAgrees`.
   - `SoundDespiteFailures` moved to the top, with a docstring that reads alone. Its text is the same.
   - The module docstring lists the ten statements in the new order, says that a faithful setting
     exists (`Midfall.Witness.exists_faithful`), and says that the counts of the rarity argument are
     proved and the odds are not.
2. `Midfall/Spec/Exclusions.lean` (decision 114)
   - **A1 says "the linearization panics"**, not "panics at `proofs/src/plonk/logup.rs:460`". The
     definition `lookupInvertSite` is removed. What the panic is, for a generated contract, is the
     theorem `linearize_panics_iff_gen`: some lookup input has `f(x) + β = 0`.
   - `verify_of_lookupPanic` takes the panic's name as an argument. The proof of
     `not_accepts_of_lookupZeroDenominator` changes by one pattern.
3. `Midfall/Spec/Setting.lean`: a stale sentence ("nobody has proved that a faithful setting exists")
   replaced by the theorem that proves it, and what stays trusted: that the real pairing satisfies the
   assumptions.
4. `Midfall/Reference/Accepts.lean`: the "Used by" note of `accepts_iff` corrected. No definition
   changes.

**Is the new A1 wider?** Every call of the old event is in the new one. A call of the new one that is
not in the old one needs a panic at another place of the linearization. For a generated contract and
`x` outside the domain there is none (`linearize_err`). For `x` in the domain there may be one, but
there the contract rejects in its Lagrange block (`contractLagrangeRevert_iff`). So the change excludes
no further call on which the contract can return `true`; it may exclude calls that both sides reject.

**Your answer:** do you approve the four files, so that their new fingerprints are written? **Yes**
("Approve them", 2026-12-22).

## R6. The open points of the assessment (2026-12-23)

**State.** You asked us to fix the open points of the critical assessment
(`docs/design/22-assessment.tex`) that can be fixed here ("Fix them here"). The fixes are PLAN §3,
decisions 117 to 131. Everything is proved with Lean's three standard axioms, and every test passes;
the full check failed only on the fingerprints of the trusted files below. They are approved, and
have their new fingerprints and their new entries in the list of trusted definitions.

**What changed in the trusted files** (`git diff` shows each line):

1. `Midfall/Statements.lean`
   - **New statement `CertifiedText`** (decision 117): `CertifiedGenerator` for the contract made of
     what the trusted reader finds in the two printed texts, so that its subject is the strings
     that are compiled and deployed. Proved: `gen_certifiedText`
     (`Midfall/Proofs/TextHeadline.lean`), from `CertifiedGenerator`, `PrintedText` and the theorem
     that no other tree has the same tokens.
   - The module docstring lists it.
2. `Midfall/Spec/Supported.lean`, with two new files `Midfall/Spec/Quotient.lean` and
   `Midfall/Spec/Schedule.lean` (decisions 123 and 130): the supported class is stated on the key,
   without the generator's planner. 24 conditions, each with its reason. One field,
   `CompilerOk`, still runs the quotient compiler, and its docstring says so. On the 25 recorded keys
   and the 53 generated ones the class is exactly the generator's acceptance (`--supported`, 0
   disagreements).
   - `Schedule.lean`: the opening queries of a key, its number of point sets, and the conditions
     `PointSetsFixed` and `CountsAgree`. The docstring of `CountsAgree` names its three cases,
     among them the key whose degree key generation lowered below its domain's (register A6).
   - `Quotient.lean`: `QuotientReadable`, the conditions on the polynomials of the quotient,
     readable on the expressions.
   - `Midfall/Spec/README.md`: the two new files, and the count of conditions.
3. `Midfall/Spec/Shell.lean`: one docstring writes the region of the free pointer `.fmp`, not
   `"fmp"`.
4. `Midfall/Ir/Layout.lean` (decision 131): `RegionName` is an inductive type, not `String`. One
   constructor for each region of the generator's memory table, `ptr s` for the tables of point
   sets, four defaults of the builders, and `ex s` for examples and tests, which a text check keeps
   out of the generator and the proofs. `toString` prints the old strings. `Layout.plainNames` is
   the same list, written with constructors.

**Trusted definitions.** 5 changed and 60 added. Changed: `RegionName` itself, the derived
equality of `Slot`, and `Store.setCd`, `Store.setM` and `Store.setOut` (`Ir/Sem.lean`), whose text is
the same and whose region argument has the new type. Added: `CertifiedText`, and the constructors
of `RegionName` with what Lean derives for them.

**Not in this approval:** removing the 234 declarations of the trusted files that nothing uses
(`tools/unused.txt`). That is a separate question.

**Your answer:** do you approve the trusted changes, so that their fingerprints are accepted? **Yes**
("Approve them", 2026-12-23).

## R7. The changes after the fourth review (2026-12-23)

**State.** You asked for every point of the fourth review to be addressed, and during the work you wrote
"approved, re-accept the fingerprints once everything is in".

**What you had seen when you wrote it.**

- The exact text of the changed MODEXP definitions, of `SentByContract` and of the new `HonestPrecompiles`.
- A description in words of `MemorySafeDespiteFailures`, with its weaker second half.
- Not the zero-safe definitions and the two zero-safe statements: they did not exist yet.

**What was shown afterwards.**

- Before the acceptance, with the invitation to object: the exact text of `SoundDespiteFailuresZeroSafe`,
  `CertifiedGeneratorZeroSafe`, `rustPartials` and `zeroSafePartials`. No objection came.
- Only in the final report, after the acceptance: the exact text of `WindowUntouchedDespiteFailures` and of the
  rest of the zero-safe chain.

**What was accepted** (2026-12-23, `tools/gates.py --accept-statements --write-definitions`).

- **Definitions:** 3 changed (`modexpSizes`, `modexpExpHigh`, `HonestPrecompiles`), 489 added, 0 removed. Of the
  489, 451 are constants of other packages, hashed for the first time.
- **Files changed:** `Midfall/Statements.lean`, `Midfall/Spec`, `Midfall/Reference`.
- **Files fingerprinted for the first time:** `Midfall/Proofs/Headline.lean`, `lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`, `vendor/yul-semantics/lakefile.toml`.
- **Unchanged:** `Midfall/Ir/*` and `vendor/yul-semantics`.

**A second acceptance** (2026-12-24, the same command), after comments were corrected in trusted files (PLAN §3,
decision 164).

- **Files changed:** `Midfall/Spec` (the docstring of the reader, `Midfall/Spec/Text.lean`),
  `vendor/yul-semantics` (two comments of `YulSemantics/Dialect/EVMOp.lean`) and
  `vendor/yul-semantics/lakefile.toml` (its comments).
- **Definitions:** 0 changed, 0 added, 0 removed. The gate answered "the trusted files changed, no definition
  did", and the hash of every definition is the same as after the first acceptance.
- **Not shown to you before it was done.** It rests on the approval above.

**So the approval was given in advance for a part of the text.** You can still veto; nothing is committed.
