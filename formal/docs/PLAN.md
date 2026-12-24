# Plan: certified generator for the Solidity verifier

Status: draft for review, 2026-12-21. The design it implements is in [SPEC.md](SPEC.md); the
decisions it rests on are in [adr/](adr/); vocabulary is in [../GLOSSARY.md](../GLOSSARY.md).

## 1. What is delivered

A Lean 4 generator `gen` and five results about it.

| Result | Kind | Says |
| --- | --- | --- |
| Lowering theorem | proved, exact | For every input on which `gen` succeeds, a call to the emitted contract ends exactly as the program's meaning says: return `true` or revert. |
| Algebra theorem | proved, with exclusions | Outside the three named exclusions, the meaning accepts exactly when the Reference verifier accepts. |
| Coverage theorem | proved | On every input in the supported class, `gen` succeeds. |
| Failure monotonicity | proved | If the contract returns `true` in a world where any precompile call may fail, it returns `true` when none fails. So "returns `true` implies the Rust verifier accepts" survives running out of gas. |
| Byte identity | tested in CI | On the corpus, `gen` prints the same bytes as the Rust generator at the pin. |

| Bug register | maintained throughout | Every defect or hazard found in the contract or the Rust generator, with severity, evidence and status ([contract-improvements.md](contract-improvements.md)). |

The headline theorem is the first two composed. `Statements.lean` states the four proved rows,
that composition, the corollary "returning `true` despite failures implies that Rust accepts",
and the proposed `memory_safe` (decision 34). Nothing below the emitted `.sol` text is proved.

Finding bugs is a goal. A phase is not finished until what it found is in the register, and a
proof that does not close is first treated as a possible bug (SPEC.md §13.3).

## 2. Fixed points

- **Pin:** Rust generator at `33281c58`. The Rust generator is not changed by this work.
- **Supported profile (v1):** separate verifying-key contract; quotient inside the verifier; accumulator
  absent, point pair, or point and scalar; truncated challenges on; single-H off; fewer point sets
  off; no trace or gas-checkpoint output.
- **No departure from the Rust output.** Where the Rust generator would emit a broken contract, the
  Lean generator refuses the key: a Lagrange table that does not fit (`contract-improvements.md`, F1;
  decision 90), a first transcript run that does not fit (F38).
- **Toolchain:** Lean 4.36.0, mathlib `fc4f59e5` (tag v4.36.0), ArkLib `608f550b` (tag v4.36.0) (decision 135; before: Lean 4.35.0, mathlib `56a00585`, ArkLib `d023c5d3`), vendored powdr `yul-semantics`
  at `c9914c1`, the set `formal/baseline` already resolves. Lean itself is unpacked in the
  git-ignored `formal/.toolchain`; no toolchain manager is installed on this machine.
- **Own design.** `formal/baseline` is not continued. A short list of its audited pieces is reused
  (SPEC.md §15).
- **Branch:** one long-lived branch. Every CI rule below applies on it from the first commit.
- **Answered in the grilling after M2, round 1 (2026-12-21):**
  - **Interpreter arms in version 1:** the arms the deployed Nightfall contract has, first.
    They are eleven; the question said ten and left out `fold_selector` (SPEC.md §18.10).
    The other 20 are added when a supported circuit needs them; until then the Lean generator
    fails on a program that uses one.
  - **No run-time guards in the interpreter, in either layout mode.** The proof shows that a
    program the generator builds never needs them. The guards of the unmerged Rust branches
    are recorded in the register (C6) and not printed.
  - **The `raised` layout prints the free-pointer guard**, as the unmerged Rust fix does
    (confirms decision 33).
  - **The size targets are guides.** Every block reports its figures; going over one needs a
    reason written here, and work continues.
- **Answered in the grilling after M2, round 2 (2026-12-22):**
  - **The compiler of the per-circuit arithmetic is proved, not checked after the fact.**
    The Lean port of the Rust quotient compiler (about 6,900 lines of Rust) is proved to
    emit, for every supported circuit, a well-formed program and native code that compute
    the reference's sum. `Coverage` and `Algebra` are theorems in advance for this part.
    The user chose this over a proved check of the compiler's output and over doing the
    check first and the proof later.
- **Answered in the grilling on the contrast with other projects (2026-12-22; SPEC.md
  §16.10):**
  - **Order: the whole deployed contract is printed and checked first.** The builders print
    the entire Nightfall verifier byte for byte and the checker accepts all of it, before the
    per-block theorems. Milestone M3 (§3, decision 53).
  - **The compiler port is small passes over a normal form, each citing the Rust lines it
    reproduces**, not a mirror of the Rust code (ADR 0008).
  - **The Rust toolchain the repository pins (1.90.0) is installed** in the user's
    `~/.rustup` and `~/.cargo`, for differential tests against the generator at the pin.
    The workspace's three git dependencies (`blake2b_halo2`, `sha3-circuit`, `midnight-zk`)
    are allowed as well (2026-12-22, after an agent had fetched them without that
    permission). No other source beyond crates.io. The pin has no committed `Cargo.lock`:
    the lock file of each build is kept with the corpus.
  - **`formal/` is committed locally on this branch**, once the agent writing in the tree
    has finished and its work is checked. No push.

## 3. Decisions taken without asking

On 2026-12-21 you asked me to proceed on my own judgement, following what the design sessions
settled. Each decision I take that you did not is listed here, so you can overturn it. The
phases below depend on them.

1. **Gas.** The Yul semantics has no gas. "Returns `true` implies the Rust verifier accepts" is
   made independent of gas by the failure-monotonicity theorem; the converse holds for a call
   given enough gas, and no bound on "enough" is proved.
2. **Internal checks.** `gen` may run a decidable check on its own intermediate data (for example
   "no block overwrites a slot a later block reads") and fail if it does not hold. This is allowed
   only because the coverage theorem proves the check passes on the whole supported class.
3. **Lagrange departure.** "Fix in Lean only" is read as: same bytes as Rust while the table fits,
   later slots moved up otherwise. The alternative, always moving them, would break byte identity
   for every existing contract.
4. **Exporter.** A small Rust program outside `proofs/solidity-verifier` may be added to export
   test inputs. It changes nothing in the generator.
5. **Order of work** as in section 6.
6. **Printer.** The round trip between the printed text and the syntax tree stays a theorem, as
   ADR 0003 says, because you asked for a certified generator and this is the link between the
   proofs and the bytes. It is built last (Phase 7), since nothing else depends on it. The test
   against solc's own parser is added as well, as a cheap cross-check.
7. **Identity points in the point-pair accumulator** (register A4). The Reference decoder for
   that layout rejects a point with both coordinates zero, as the contract does. Reason: the
   generator's own documentation says the layout has no encoding for the identity, and the Rust
   test states that rejecting it is intended. The alternative was a fourth exclusion. This
   choice is written into the docstring of the accumulator statement.
8. **Scaffold before the prototype is fully reviewed.** Copying the Reference port into the new
   tree and getting it to build does not depend on the prototype, so it runs in parallel.
9. **Documentation standard, adjusted.** Every declaration keeps a docstring. The four-part
   docstring (plain words, hypotheses, what it does not say, where used) is required for the
   theorems a reviewer audits: headline, kernel, block contract, exported, assumption. An
   auxiliary lemma gets one or two lines. Reason: the prototype measured the standard at a
   quarter to a third more text, and the four parts on small lemmas were boilerplate.
10. **A third prototype round** (SPEC.md §18.3). Round 1 proved the `Straight` and `Loop` kernels,
   but a count of the deployed Nightfall contract shows they cover too little: 49 of 52 loops have
   an `init` or `post`, and blocks, multi-line `if`, `mcopy`, `calldatacopy` and helper calls are
   not covered. Round 3 tests one annotated code type with one check and one theorem, on a real
   excerpt of the deployed contract. If it holds, the kernels of ADR 0007 become the constructors
   of that type; ADR 0007 is then updated, and this entry says so.
11. **`Reference.Accepts` restated** (SPEC.md §2.3). The right-hand side of the headline theorem
   now reads: the calldata is the conversion of a native proof and public inputs that the Rust
   verifier accepts. The first version decoded the calldata with a layout computed from the key,
   which put that layout computation inside the specification. The two agree once the layout is
   proved to match what the verifier reads, and that proof moves into the algebra theorem. This
   changes a definition inside a statement you approved, so it is the entry to check first.
12. **Challenge truncation is an input.** It is a compile-time switch of the Rust generator, on in
   the deployed Nightfall contract. The certified generator takes it as a field of the render
   options and supports both settings; byte identity is tested for both.
13. **Two files of the port removed**: the placeholder definition that held the port's only
   `sorry`, and an unused helper file. Nothing depended on either.
14. **The accumulator part of the verdict** (SPEC.md §2.3, from `accumulator-study.md`). Three
   choices. (a) In the point-and-scalar layout, flag 1 means the identity whatever the coordinate
   words: the circuit defines it so and the contract agrees, so this is not an exclusion.
   (b) The point-pair layout has no identity: confirmed by Moonlight's native verifier, which
   rejects it too; this is decision 7 with evidence. (c) The reference is two separate pairing
   checks, as the tests and Moonlight do, not the Poseidon-batched check of `verify_final`.
15. **One annotated code type** replaces the separate kernels (SPEC.md §18.3, ADR 0007 updated).
   Prototype round 3 proved it and ran it on real contract code. ADR 0007's decision, lowering
   per construct, is unchanged; the constructs are now constructors of one type with one check
   and one theorem.
16. **Precompile calls are two constructs of two statements each** (revert at once; set a flag),
   so `gas()` and `returndatasize()` are never expressions. A template that used either
   differently could not be expressed, and the generator would fail on it. Under test in
   round 4 (SPEC.md §18.4).
17. **Reads of memory never written are reported by a lint**, a tool with no proof, since the
   check no longer notices them (SPEC.md §18.3).
18. **`Supported` requires accumulator limbs of 7 by 56 bits**, the only shape the reading is
   defined for and the only one the Rust API constructs.
19. **The port's fixed-base table is not used** by the verdict: it is wrong at `-G` (SPEC.md
   §2.3). `AccumulatorVerdict.lean` defines its own; the port's is corrected in Phase 2.
20. **The exclusions are stated on native proofs that the Rust verifier reads**, as
   `Reference.Accepts` is, and **A2 is narrowed** to "Rust accepts a proof whose challenge lies
   in the domain" (SPEC.md §2.5). The first form could exclude a call that both sides accept.
   This makes an approved statement stronger, not weaker: fewer calls are excluded.
21. **The algebra theorem is proved as two implications**, each with only the exclusions of its
   direction (SPEC.md §2.5). The approved `certified_generator` follows from them unchanged.
22. **Dummy queries are one Boolean of the reference, required off in v1**, and it means what
   Rust's `prepare` does: the proof system's `fewer-point-sets` compiled in and its run-time
   switch on. The port's flag is named after another crate's feature and its comment is wrong
   for builds with `in-circuit-fewer-point-sets` (SPEC.md §2.3). So the theorems are about the
   Rust verifier run with dummy queries off.
23. **The key's derived fields, `delta`, the SRS points and the codecs stay parameters** of the
   reference (ADR 0004). SPEC.md §2.3 lists Rust's value for each. Relations between them
   become named hypotheses only where a proof needs one.
24. **The check's set of meaningful slots is a map from address intervals to the owning
   region**, sorted and merged. The two lists of slots used so far could double at a join.
25. **Coverage is proved with acceptance triples**: the check is monotone, each family builder
   gets one triple, loops use one rule. The kernel never evaluates the check on a whole
   contract; the compiled check on the deployed contract's code is a test in CI.
26. **Facts about the meaning use two loop rules and one lemma per helper**, not unrolling.
27. **A helper call keeps the caller's failure flags when the helper's instance makes no flag
   call.** Round 4a dropped them always, which refuses some correct code.
28. **The prototypes are frozen and Phase 3 starts**: the lowering core is written in
   `formal/Midfall` from rounds 4a and 4b, to the documentation standard.
29. **The reference verdict fixes the number of public inputs** (SPEC.md §2.3). This changes an
   approved statement: `Reference.Accepts` takes the count the contract is generated for and
   requires the proof's public inputs to have that count. Without it the equivalence is false.
   The exclusions take the same count, which only narrows them.
30. **A call carries its value, and the headline says a call with value is rejected**: the
   contract accepts exactly when the value is 0 and the Reference accepts (SPEC.md §12). The
   approved statement covered calls without value only; this one covers every call.
31. **`Linked` loses the code-hash clause and gains "the key contract's address is not 1"**
   (SPEC.md §12). The hash is computed by the semantics with the same `H`; the address clause
   is needed because the getter returns the address as one word.
32. **The shell assumption is stated with its condition**: solc compiles the assembly as its
   Yul only if the assembly keeps the memory-safe promise (SPEC.md §12.1, register F14). With
   the pinned layout it does not: solc reserved `[0x80, 0x8e0)` for the Nightfall verifier.
   Measured 2026-12-21 with solc 0.8.35 and 0.8.30: no collision in that build. The test,
   `formal/tools/spillcheck`, becomes a deployment gate for the pinned layout.
33. **The Lean generator fixes F14** (your instruction, 2026-12-21). The Rust generator is not
   touched. The layout becomes a render option with two values:
   - `pin`: the low regions start at `0x80`. Output byte-identical with Rust at the pin. Kept to
     reproduce and prove the text of existing deployments.
   - `raised`, the default: they start at `0x1000`: transcript buffer and return word,
     accumulator batch frame, final pairing frame, the constructor's self-test scratch. The
     main block and the self-test begin with a guard that reverts when the free memory pointer
     is above the base. Where each frame sits is decision 39, which corrects what this
     decision first said (the layout of `origin/misc-fixes`).

   Three choices inside this that I made and you may reverse:
   - **The guard is included.** Moving the base alone leaves the fix dependent on what a later
     compiler or circuit reserves. The guard makes the annotation true in every build.
   - **The guard reverts with no data**, like every other failure of the pinned contract. The
     Rust fix on `origin/misc-fixes` uses a typed error that the pin does not have.
   - **`raised` is tested against `pin`, not against Rust**: the two outputs differ in
     addresses, in what the generator derives from addresses (decision 39), and in the guards.
34. **A sixth statement, `memory_safe`** (SPEC.md §12.1): the generated assembly neither reads nor
   writes `[0x80, base)`. With the guard this is what solc's promise asks for, so for `raised`
   the bytecode is covered by the assumption about solc and no per-artifact test. It adds one
   clause to the invariant of the lowering proof. It adds a statement to the approved list.
35. **The meaning-level verdict includes the selector and the first assembly block** (SPEC.md
   §2.4). `Artifacts` gains the first block's code. This corrects the two intermediate
   statements, `lowering` and `algebra`, which were each false as written; the headline was not
   affected. Found by writing the statements in Lean and proving that they compose.
36. **`algebra`, `certified_generator` and `sound_despite_failures` state four more hypotheses**:
   `Linked` (in `algebra` too), the codec laws, "the precompile function is the byte-level
   model", and dummy queries off. A call carries "its input is shorter than 2^256 bytes". None
   is a new assumption about the world: each was implicit in the earlier text.
37. **The domain condition is checked by `gen`, not assumed.** "The key's `omega` has order
   `2^k`" is decidable from the input (`k` squarings). A key that fails it is refused. The Rust
   generator does not check it; no real key fails it. This removes one named assumption. It is
   a field of `Supported`.
38. **The check of the main block starts from "every slot meaningful except those that touch
   `[0x80, base)`"**, not from "every slot". `memory_safe` needs it, and code that never reads
   the window is accepted either way. For `pin` the window is empty and nothing changes.
39. **`raised` is the pinned layout moved up uniformly, not the layout of `origin/misc-fixes`**
   (corrects decision 33; SPEC.md §9.1). The batch frame is at base + `0x80` and the final
   pairing frame at base + `0x280`, as at the pin relative to `0x80`. Reasons:
   - the branch is not a pure move: it also changes what the batch hash covers, removes a
     header word, sets exact call gas and adds typed errors. Following its layout without
     those would match neither commit;
   - "the pin, moved" is the smallest change that removes F14, and one sentence states it.

   Two corrections to what decision 33 said: the key contract differs between the modes, since
   the quotient bytecode holds memory addresses; and so do its code hash and the certificate.
   When the Rust fix is merged and the pin moves, `pin` follows it and `raised` can go.
40. **The layout guard is checked code, and the main block is "definitions and code"**
   (2026-12-21). The statement file describes the main block as the guard, then the erasure
   of the code, with the guard outside what is checked. Instead the layout gets a one-word
   region for the free-memory pointer at `0x40`, the guard is the first statement of
   `Artifacts.code`, and `Artifacts.main` is a block whose definitions are the helper table's
   and whose other statements are the erasure of the code (`IsBlockOf`), in both layout
   modes. The quotient helpers are defined in the middle of the block, so the place of the
   definitions is left free. Why: no theorem then treats the guard specially, the meaning of the
   generated code covers it, and `memory_safe` and `lowering` share one lemma about the
   block (SPEC.md §12.1). Typechecked outside the tree: the check accepts the guard from the
   entry state of decision 38, and its erasure is `Shell.guard .raised`. Nothing changes for
   `pin`, which has no guard. No region of the pinned layout covers `0x40`: in the Nightfall
   verifier the lowest named address is `0x80` and no statement reads or writes a literal
   address below it (searched, not proved; the layout port will show it).
41. **The Reference follows Rust on three kinds of input it used to treat differently**
   (2026-12-21; audit F7 and F11, listed as owed in Phase 2). These change what
   `Reference.Accepts` says only on inputs outside what Rust's own key generation and
   accumulator reader produce:
   - a key whose advice or challenge phases leave a slot unfilled: the port faulted, Rust
     carries on with the identity point or zero (`proofs/src/plonk/verifier.rs:108-128`). The
     port now does the same;
   - an accumulator sum that names a fixed base the key does not provide, or has more bases
     than scalars: the port computed with a fallback value, Rust panics
     (`circuits/src/verifier/msm.rs:153`, `curves/src/msm.rs:461`). The port now faults, so
     `accumulatorOk` asks for `KzgAcc.check … = .ok true`. On an accumulator read from the
     public inputs neither happens, and the two readable forms of the accumulator verdict
     (`accumulatorOk_pointAndScalar_iff`, `accumulatorOk_pointPair_iff`) are unchanged;
   - an opening whose point-set index is out of range, and an empty left sum in the guard:
     panics as in Rust (`proofs/src/poly/kzg/mod.rs:386`, `msm.rs:142`, `:288`).

   Not changed: `DualMSM.check` inside `verify` still returns a Boolean without the `msm.rs`
   panics, which cannot occur on what the multi-open builds (the agent's argument; not proved).
42. **Text is printed from one decorated tree, and builders write one decorated value**
   (2026-12-21; SPEC.md §9, "Text"). Each block is written once, as a value of a decorated
   mirror of the code type (`PCode`). Dropping the decorations gives the code the proofs are
   about; dropping the annotations gives the syntax tree that the one printer prints. The
   alternatives, both tried or costed by the experiment:
   - decorations inside the code type itself: about 20 more cases in proved code, and comment
     strings inside every term the kernel evaluates;
   - a second builder per block with an equation linking the two: 53 lines against 17 on the
     block tried, with an induction per parametric block.

   The proved core is untouched. Hand-proved blocks and helper bodies the code type cannot
   express are written as the syntax tree directly, with one equation each. The round trip
   "the printed text parses to the tree" stays a test, not a theorem.
43. **The free-memory pointer is a parameter of the shell model, and the statements say what
   they need of it** (2026-12-21; SPEC.md §2.2, §2.4, §12.1). **This changes approved headline
   statements; it is open to veto like the others.**
   - **Before.** The model's first instruction set the free-memory pointer to `0x80`. solc
     writes `0x80` plus whatever it reserves for variables it moves off the stack. So the model
     assumed that solc reserves nothing, which is exactly the compiler hazard F14, and no
     statement showed it. The guard of the `raised` layout never fired in the model, and no
     theorem tied it to anything.
   - **Now.** `Contract.Accepts` and `Meaning.Accepts` take the pointer `fmp`, any word.
     - `lowering` and `failure_monotone` hold for every `fmp`.
     - `algebra` and `certified_generator` assume, for `raised` only,
       `fmp.toNat ≤ I.layoutBase`.
     - New, proposed: `guard_fails_closed`. For `raised` and `fmp` above the base, no call
       returns `true`.
     - `sound_despite_failures` assumes nothing about `fmp`, and is now composed from three
       statements.
   - **Why `raised` only.** For `raised` the bound reads "solc reserved at most `0xf80`
     bytes", and when it fails the contract rejects everything instead of misbehaving. For
     `pin` a bound would read "solc moved no variable to memory", which is false of the
     deployed Nightfall verifier (`fmp = 0x8e0`), and the pinned code does not read the
     pointer, so the statements are true of its Yul without it. Asking it would have made the
     headline say nothing about the deployment the project exists to cover.
   - **What stays trusted.** That solc compiles a `memory-safe` block as its Yul. solc promises
     that only when the block leaves `[0x80, fmp)` alone. For `raised`, `memory_safe` with the
     bound gives the condition. For `pin` with reserved memory the condition fails, and the
     step from the Yul to the bytecode rests on `tools/spillcheck`, per compiled contract, as
     before this decision.
   - **One more fact owed by the generator, for `pin`:** no slot of the pinned layout overlaps
     the pointer's word at `0x40`, so that the meaning does not depend on `fmp`.
   - **Cost.** Three statement files; the two compositions re-proved; nothing else in the tree
     used the changed definitions.
44. **The acceptance-triple pattern is adjusted after the first slice measurement**
   (2026-12-21; SPEC.md §18.7). Milestone M1 is not passed yet: two criteria fail narrowly and
   one for a design reason. Decided:
   - **Posts are functions of the pre-state**, built from the state operations. Composition
     is then function composition, and the only obligations are "the next block's
     precondition holds of the previous post".
   - **A block's triple is proved in the smallest helper table that has its helpers**, and
     carried to any larger table by one lemma. Meanings take lookup hypotheses.
   - **Flags.** Flag-free code keeps the flag state (one frame lemma), and the cursor rule
     gets a flag state, so that a block can end in `return` and a loop can keep a failure
     flag as its invariant.
   - **The proved code is the printed code.** Every block's triple and meaning are about the
     erasure of the builder whose text is tested against the Rust output, in the deployed
     variant.
   - **Per block, only the word-level closed form of the meaning.** Readings as numbers
     modulo `r` go to a shared section.
   - **Layout facts stay a structure of hypotheses per family**, discharged once from the
     plan. No global ordering of regions: the real layout reuses memory across phases.
   - **Size.** The linear extrapolation from the slice (about 16 proof lines per Yul line,
     so 55,000 lines) is not the estimate: cost follows block shapes, and the deployed
     verifier has 52 loops and 16 functions. The budget of §5.9 is revised after the second
     measurement.
45. **Three reused files leave the tree: the soundness skeleton and the prover-side stub**
   (2026-12-21). `Reference/Theory/Relation.lean` (the circuit relation),
   `Reference/Theory/Degrees.lean` (error-budget degrees) and `Reference/Exec/Poly.lean`
   (455 lines saying that `poly/mod.rs` is prover-side, plus an unused error type): 1,918
   lines.
   - **Why.** No statement depends on them (checked: none is among the 54 modules under
     `Statements`). The first two belong to a soundness proof of the proof system, which the
     grilling put out of scope (equivalence only). They were never audited, and one
     hypothesis of the relation was defined as `True` under a docstring that claims a fact.
     The rule is that only audited pieces are reused.
   - **Kept.** `Reference/Theory/Lemmas.lean` (153 lines of plain algebra, among them the
     reordering of the pairing check that the contract uses) until the algebra stage takes
     what it needs. What the stub recorded about `poly/mod.rs` is one entry in
     `port-audit.md`.
   - **Recoverable.** All three are committed on `formal/baseline`
     (`formal/Midfall/Halo2/Spec/{Relation,Degrees}.lean`, `Halo2/Exec/Poly.lean`).
46. **Milestone M1 is passed: the acceptance-triple pattern is the one that is scaled**
   (2026-12-21; SPEC.md §18.8). Two numeric targets were missed and I judge them not to
   block: the slice as a whole costs 16.2 proof lines per Yul line against a target of 15
   (each block is at or under 15), and the `x4` block's meaning is 116 lines with both
   variants in one proof against a target of 80. The targets were mine; say if you read them
   as hard limits. What changes:
   - **The line target is per block.** Composition is budgeted per segment (measured: about
     50 lines per segment for acceptance, site numbering, meaning and lowering together).
   - **A variant of a block is counted as a block.**
   - **The cursor rule gets a flag state in place** (one proof, the flag-free case an
     instance), so that a loop can keep a failure flag; `Acc.clean` covers code with no flag
     call.
   - **Each builder comes with its `noFlag` fact and its erasure lemma**, so a composition
     does not redo them.
   - **Erasure facts of helper instances live with the helper table**, not in block proofs.
   - **The word-to-field bridge is written in files that import Mathlib**, under
     `Proofs/Algebra/Word`; bounds there are closed by `exact` or `simp only`, never by
     plain `simp`.
47. **The quotient interpreter is checked code, not a hand-proved block** (2026-12-21;
   SPEC.md §7.1; to be measured by milestone M2). This replaces the plan of Phase 5, which
   was a proof of the interpreter's loop against the Yul semantics.
   - **What makes it possible.** The check already evaluates a loop's condition and an
     `if`'s condition from the values it knows (`Ir/Check.lean`, `loopChk` and the `ifNZ`
     case). The program is known when the contract is generated. So the interpreter's loop
     is a loop of `prog.length` iterations whose every test and dispatch is static:
     iteration `k`'s body is built from instruction `k`, with its decoded operands as
     annotations, and the check verifies them against the program's bytes.
   - **Why not a hand proof.**
     - The arms contain code generated per circuit (the native permutation, lookup and gate
       arms). A fixed hand-proved block cannot hold it; the generic check can.
     - A hand proof needs a precondition on memory content ("the program region holds the
       encoded program"). The static state cannot say it, so the soundness theorem would
       need either a new "stuck" result in the meaning or the knowledge below anyway.
     - An arm proved against the Yul semantics costs several times an acceptance triple.
   - **What the core gains, once.**
     - A read-only region whose words are known at generation: the layout names it and
       gives its content; the invariant says that each of its words the static state calls
       defined holds that content; the check rejects every write annotated with it except
       the load.
     - The expression `rom a w`: an `mload(a)` whose result is statically the word `w`. Its
       value is `w`. The check verifies that the address is known and that the 32 bytes
       there are intact bytes of the region equal to `w`. The address need not be aligned.
     - `switch` on a statically known value: the check follows the selected arm only.
     - The key load: `extcodecopy`, and `extcodesize` and `extcodehash` as expressions.
       Soundness of the load uses a hypothesis on the chain state, which `Linked` gives.
   - **What is not written.** No decoder and no round-trip theorem; no stepping engine for
     hand-proved blocks. If nothing else needs it, `opaque` and its three obligations
     leave the core (69 mentions in 17 files); decided after M2.
   - **Well-formedness** is a Boolean that `gen` computes and fails on: the stack
     discipline of Rust's own offline check, plus "every address the program reads is a
     slot that is defined at that point". The second part is not in Rust; `gen` can fail
     on it only if the bytecode compiler emits an address nothing wrote, which would be a
     finding.
   - **Not changed.** The statements. The meaning of the generated code is still a total
     function; `Lowering` and `Algebra` already assume `Linked`.
   - **Compared with published work the same day** (SPEC.md §16.9; full report
     `comparison-decision47.md`). Nothing found contradicts it. Following an interpreter
     over a known program is what Serval does with a solver; the proof for every program has
     the shape of Jitterbug's; the read-only region is CompCert's read-only globals without
     memory permissions behind it. No verified generator of verifiers was found, and no
     verified verifier with an embedded interpreter.
   - **What the comparison adds to M2:** the acceptance theorem stated over an abstract
     machine state, with one obligation per arm; one preservation lemma per memory-writing
     construct for the read-only clause; a test of reads near the end of the payload; a
     test that flips one program byte and expects rejection.

48. **M2 is not judged on round 1; a second round runs first** (2026-12-21; SPEC.md §18.9).
   - Round 1 meets the four numeric criteria on six arms, and the coordinator's rebuild
     confirms its claims. Three gaps keep it from being the verdict: it followed the
     interpreter of the `formal/baseline` checkout, which has run-time guards the pin does
     not have; it treats the key's address as a number known at generation; and its stress
     case was neither done nor the right one.
   - Round 2, same isolated project: the pin's text; the key's address as a variable the
     block never assigns; the six small arms of the deployed contract and `modarith7` in
     full; one native arm as a frame around a checked body; the check timed on a program
     of the deployed size.
   - **The stress case changes from `affine_sum` to `modarith7`**, because the deployed
     contract has `modarith7` and not `affine_sum`.

49. **The interpreter is proved for the arms the deployed contract has, first**
   (2026-12-21; confirmed by the user the same day, see §2).
   - The deployed Nightfall interpreter has eleven of the template's 31 arms (corrected
     2026-12-22 from ten: `fold_selector` was missed). Those eleven are the first milestone
     of Phase 5. Of the five loop groups of `modarith7`, the deployed program uses four;
     the pairwise group waits like an unused arm. The others follow when a circuit of the supported
     class needs them; until then the generator fails on a program that uses one.
   - The supported class (the condition of `Coverage`) names the arms that are proved.

50. **`Coverage` for the interpreter is proved through the bytecode compiler, not assumed**
   (2026-12-21).
   - The check runs at generation, so `Lowering` needs no theorem about programs. What
     `Coverage` needs is that the generator's own compiler only emits programs `Qvm.wf`
     accepts. That is proved about the Lean port of the compiler; `Qvm.wf` does not become
     a clause of the supported class.
   - Why: a supported class that contains "the generator's own check passes" would make
     `Coverage` say nothing. Consistent with the earlier answer "Keep stronger".

51. **Milestone M2 is passed; the core of decision 47 moves into the tree** (2026-12-22;
   SPEC.md §18.10).
   - Verified by the coordinator on a rebuild: the pin's text, the key's address as a
     variable, six small arms, a native frame, `modarith7` in part, for every well-formed
     program; standard axioms only.
   - **Into the tree now** (one writer agent): the read-only region, `rom`, `ext`, `switch`,
     the key load, the two invariant clauses; their text layer, tested against the deployed
     key load and the interpreter's dispatch; the payload stored so that a read is constant
     time.
   - **`opaque` leaves the core** with that move: nothing uses a hand-proved block.
   - **The interpreter's own files stay in the prototype** until decision 52 is settled,
     because it decides which of them are needed.

52. **How `Coverage` and `Algebra` are established for per-circuit arithmetic: answered,
   option A** (2026-12-22; see §2). Decision 50 stands. The options as they were put:
   - Per-circuit arithmetic is the quotient program and the generated code of the native
     arms. The Rust code that produces it is about 6,900 lines (`quotient.rs`,
     `quotient_numerator/vm/mod.rs`, `quotient_numerator/yul_emit.rs`) and contains the
     fusions (`modarith7` and others) and the selector buckets.
   - **Option A, prove the compiler.** Port it and prove that it emits well-formed programs
     whose run is the reference's sum. `Coverage` and `Algebra` are theorems for every
     supported circuit. Each fusion needs its own preservation proof.
   - **Option B, check its output.** Port it without a semantic proof. The generator runs
     the interpreter's meaning and the native bodies' meaning on symbolic values, obtains
     polynomials, and compares them with the reference's gate expressions evaluated on the
     same symbols. The comparison is a verified check: when it passes, the values are equal
     for every assignment. `Algebra` and `Lowering` then hold for every output, with no
     theorem about the compiler. `Coverage` for this part says: the generator succeeds when
     that check passes; for a given circuit this is observed by running it.
   - What B removes: the compiler proof, the acceptance lemmas of the interpreter's arms,
     and the same work again for the direct quotient evaluator.
   - What B costs: for the arithmetic part, no theorem says in advance that the generator
     succeeds on every supported circuit.
   - **Consequences of A.**
     - The acceptance lemmas of the interpreter's arms are needed: the three loop groups of
       `modarith7` the deployed program uses, `fold_selector` on the pin's text, then the
       native arms' bodies through their builders.
     - The compiler is ported with its proof, pass by pass, in the shape of the textbook
       proof of a compiler to a stack machine: one lemma per emission pattern, one
       preservation proof per fusion. An inventory of the Rust compiler comes first.
     - The direct quotient evaluator, when it is merged, needs the same work (done: decision 107).

53. **Milestone M3: the checker accepts the whole deployed contract** (2026-12-22; order
   chosen by the user, see §2).
   - **What it is.** Builders for every block of the Nightfall verifier, with their
     annotations, such that the print is the deployed file byte for byte and `checkL` accepts
     the main block and every helper body.
   - **What it gives without any per-block proof.** The checker's soundness is proved once
     (`holds_block_any`, `memorySafe_of`). So for the deployed instance: the printed Yul does
     what the meaning says, and it writes only the layout's regions. This is the
     verified-validator reading of a verified compiler (SPEC.md §16.9, Leroy).
   - **What it does not give.** The match of the meaning with the reference verifier
     (`Algebra`), and acceptance for every supported key (`Coverage`). Those follow block by
     block, in the order the packages of Phase 6 list.
   - **Why first.** It reaches the whole contract soonest, so every irregularity of the text
     and every annotation the code cannot justify lands in the register early; and it fixes
     the plan records and the layout for all blocks before proofs depend on them.
   - **Order inside M3.** Text first for each segment (compared with the deployed lines),
     then annotations until the checker accepts the segment, then the next segment. The
     transcript segment has its text; the key load and the interpreter's dispatch are next
     (in progress).
   - **Parallel work** starts after the first commit: one worktree per package, each with
     its own build directory, merged back in turn.

54. **The byte-identity gate gets its oracle** (2026-12-22).
   - With the Rust toolchain installed, the generator at the pin is built outside the
     source tree (its build directory under the git-ignored `formal/.toolchain`), and its
     outputs for the example circuits are kept as a corpus with the command that produced
     each.
   - Tests it enables: the Lean generator's text against Rust's on circuits other than
     Nightfall; Rust's `validate_quotient_program` against `Qvm.wf` on real and mutated
     programs (idea 18); reference traces for more circuits.

55. **The compiler's port and proof follow the inventory's decomposition** (2026-12-22;
   `quotient-compiler-inventory.md` §10, read by the coordinator; ADR 0008).
   - **What reaches the bytecode compiler:** gate identities only. Permutation and lookup are
     native markers; trash is Yul after the loop.
   - **The normal form** is a flattened affine list: a constant and ordered (coefficient,
     term) pairs. Every limb recogniser and `modarith7` works on it, under one invariant:
     blocks found plus terms left equal the total. It is a device of the proof; the order of
     emission stays Rust's.
   - **Compile to a list of instructions in `Except`, then encode.** Each Rust `expect`
     becomes a named error, so operand bounds follow from success.
   - **`modarith7` is proved against its closed form**, not by expansion into basic
     instructions as SPEC.md §7.1 first proposed.
   - **The native choice is a parameter of the correctness proof** and is ported separately:
     any choice is correct, only "indices valid, order kept" is proved about it.
   - **Fifteen files, deployed set first**, in the inventory's order. Its estimate for the
     deployed set: about 3,400 lines of definitions and 5,700 of proof before documentation,
     without the acceptance lemmas of the arms and native bodies. Recognisers the deployed
     program does not use are ported, because they run first and decide the output, and
     return an error where their fused form is not yet proved.
   - **Hard parts named by the inventory:** the lookup block, the permutation block, the
     name-reuse cache with the 7-limb fusion, and proving both separately built forms of a
     gate against the reference's evaluation.
   - **Findings:** register C9, F19, F20, F21.

56. **`MemorySafe` takes `Linked`** (2026-12-22; a change to a proposed headline statement,
   decision 34; **you approved it: "Add it"**).
   - **What was found** when the read-only region entered the tree: `WindowUntouched`
     quantifies over every chain state. The main block copies the code at the key's
     address and runs it as the quotient program after comparing its size and hash with
     constants. The hash is a parameter of every statement, so the comparison does not fix
     the code, and another program may read addresses in the window.
   - **So** `MemorySafe` as stated is not provable for a contract with the interpreter, and
     is false for an adversarial hash. Every supported configuration has a key contract.
     The first form of the theorem (`memorySafe_of`) therefore assumed "no read-only region"
     and did not reach the supported class.
   - **Decision:** the statement becomes "for every chain state `W` with `Linked A W`, the
     main block run in `W` neither writes the window nor depends on it". That is the
     hypothesis of every other statement, and the use of memory safety (solc's promise)
     only concerns linked deployments.
   - **Rejected:** assuming the hash collision-free (it would be the project's first
     cryptographic assumption in a lowering statement); a run-time comparison of the whole
     code (changes the deployed bytes).
   - **Done, in the tree:** `WindowUntouched` takes a predicate on the start state's chain
     state, and `MemorySafe` uses `Linked A`. `inv_entry` proves the invariant at the hand-over from the
     shell. `MainChecked` loses `noRom`; its new fact `rom` says that the read-only region is
     the key (variable `vk`, the printed payload). The check starts from `Layout.entryD`, in
     which neither the window nor the key's region counts as meaningful.
   - **Also proved:** `linked_callState`, a call to a linked verifier starts in a chain state
     the statement covers; `footprint_ofRegions`, the footprint fact by a test on the table of
     regions; `romCode_window`, the property for a block that loads a key and switches on it.

57. **The documentation follows the structure as built** (2026-12-22; you asked whether the
   proof architecture is documented).
   - `ARCHITECTURE.md`: a short overview, read first, that points into SPEC.md.
   - The glossary term **Kernel** is replaced by **Construct**, with new entries
     **Annotated code**, **Check**, **Builder** and **Acceptance triple**. "Kernel" stays
     in ADR 0007 and in the prototype logs, which are history.
   - PLAN.md §5.1 and §5.4 to §5.9 and SPEC.md §3, §5.3, §5.6, §5.7, §7.1, §9, §12.1 are
     brought to the code as built; SPEC.md gains §7.4 on the compiler.
   - `docs/design.tex`: a paper-style account of the design and proofs, at most ten pages.

58. **`calldatasize()` becomes an expression of the code type** (2026-12-22). The key
   section's check of the calldata length (deployed lines 872 to 878) is the one statement
   of the key block that the builders cannot yet express; the text test gives it as a
   syntax tree. It reads the call, like `calldataload`, so its soundness case is one line.
   Needed for milestone M3. **Done** (`AExpr.cdsize`); the hand-written tree is gone.

59. **The printed text gets its own statement** (2026-12-22; found while writing
   `design.tex`; approved by the user the same day: "yes, add the printed text theorem"; not
   yet in `Statements.lean`, because the parser it mentions does not exist).
   - **Gap:** every statement is about the trees `A.main` and `A.headGuard`. None mentions
     the string `A.verifierSol`. ADR 0003 says a round-trip theorem ties text to tree, but no
     statement asks for it, so a generator that prints something else would satisfy all of
     them.
   - **Proposal:** a statement `PrintedText`: parsing `A.verifierSol` gives the shell around
     `A.headGuard` and `A.main`. It needs the parser of phase 3, budgeted in §5.9.
   - **In v1.** This replaces SPEC.md §9, "Text to tree", which had the round trip as a test, with
     a proof possible later. The comparison with solc's parser stays as a test.
   - **What it moves:** the parser's definition is then read and trusted in place of the
     printer. It should be small, and it refuses whatever it does not know.
   - **To settle in the exact statement,** which is shown to the user before it is added:
     Solidity constants are replaced by their values; the Solidity text around the two assembly
     blocks; and whether `A.vkSol` is tied to `A.payload` in the same way (recommended, since the
     key contract is deployed too).
   - Until it is proved the printer (`Gen/Print`, `Ir/Cst`: about 320 lines) is on the trusted list.

60. **The interpreter moves into the tree now** (2026-12-22; SPEC.md §18.11). All eleven
   deployed opcodes are proved in the prototype. The move brings its builder, acceptance and
   meaning, completes the text comparison for the remaining arms, and tests the native
   bodies' hypotheses first, because the deployed bodies use the stack's memory.
   - **Done; checked by the coordinator** (SPEC.md §18.12): one builder for the printed text
     and the proved code, all eleven arms compared with the deployed text, and the check
     accepts the deployed program with the deployed native bodies.
   - **The hypothesis on the native bodies held as stated,** so the bound did not change. It is
     now asked only at the program's native instructions (`NatAcc`), which makes the theorems
     stronger.
   - `formal/prototype-qvm` is kept as a record and is no longer built upon.

61. **The Rust oracle exists: decision 54 is done** (2026-12-22; `corpus/pin-outputs/`).
   - **Contents:** 34 outputs of the generator at the pin, each with its command, features and
     hashes in `MANIFEST.md`: 18 circuits in the supported profile, and 16 outputs that vary a
     switch (trace, gas checkpoints, embedded key, external quotient, challenges, accumulator).
     The coordinator checked all 362 file hashes; that two runs give the same bytes, and that
     the crate's own tests write the same files, is the agent's report.
   - **Rust's tests at the pin:** 193 passed, none failed, 2 ignored; the end-to-end IVC test
     passes in revm (agent's report).
   - **Test setup only:** the outputs use a public, deterministic setup. They serve text
     comparisons and give no security.
   - **No lock file at the pin,** so the crate versions are those of 2026-12-22, kept as
     `Cargo.lock.pin-workspace`.
   - **The deployed contract against the pin.** `ivc-decider--acc-point-pair` has the deployed
     file's 3,494 lines. 291 lines differ: 269 inside the native identities, and 22 others,
     which are the contract's name, two hashes, the domain size and addresses that depend on
     the circuit (compared by the coordinator). So the deployed text agrees with the pinned
     generator everywhere the circuit does not decide.
   - **Consequence for the tests:** the Lean text can be compared with other circuits from now
     on, starting with `poseidon` and the seven `shape-*` circuits. `poseidon` also has a
     conformance trace, so text and verdict can be tested on one key.
   - **Not reachable from outside:** Rust's `validate_quotient_program`. It accepted every
     corpus program, since generation would have panicked otherwise. Comparing it with
     `Qvm.wf` on mutated programs needs a scratch crate that includes the sources unmodified.

62. **One memory naming for the whole main block, and five additions to the core for the rest of
   the deployed text** (2026-12-22).
   - **Region names** (`Ir/Blocks/Regions.lean`): every word that outlives the block that writes
     it is in one region, `data`, from the end of the key's payload to the selector buckets; the
     payload is `vk`; each user of scratch memory has a name of its own. A word that one block
     writes and another reads must have one name in both, because the check treats a word written
     under one name as lost under every other. The transcript's builders were moved to it.
   - **Additions to the code type and the check:** `pop(e)`; a precompile call's input length may
     be an expression the check knows (`CallIO.inL`); **fixed tables** in the layout
     (`Layout.tabs`), needed because the deployed opening stores evaluation addresses in memory
     and then reads `mload(mload(p))`. A table's word may only be stored with the value the
     layout gives it, so reading it back gives a known address. No word of a table is meaningful
     at entry (`Layout.entryD`).
   - **Additions to the printer only:** a call with one argument per line on the right of a `let`
     or an assignment (`brkRhs`), and extra spaces before an argument (`pad`).
   - **The headline statements are unchanged.** `RomEntry`, the condition on the slots at entry,
     now also covers the tables; `MainChecked` is unchanged because `entryD` meets it.
   - **Test harness:** `midfall-nightfall` prints, compares and checks the deployed contract part
     by part (`test/nightfall/README.md`).
   - **Alternative rejected:** recording the known value of every stored word in the static
     state. It changes the state, its order and its joins, and slows the check on every store;
     the tables cost nothing where there is none.

63. **Four review points and two early trials** (2026-12-22; asked for by the user). Between
   the review points the work is autonomous. The points, their conditions and the trials are in
   §7.1. The whole contract still comes first (decision 53): the trials run beside it. The
   choice of what each trial proves is the coordinator's, open to veto.

64. **A skeleton pass before review point R1** (2026-12-22; approved by the user, design written
   by Fable 5.2). The later phases are a direction, not a list of tasks. The pass writes the
   missing definitions and every intermediate theorem in Lean, with the proofs left as `sorry`,
   and derives the headline theorems from them. It lives outside the main library, which stays
   free of `sorry`. Its design is `docs/SKELETON.md`; its place in the order is §7.2.

65. **The least the supported class may contain in v1** (2026-12-22; decided by the user: "take
   the minimum for v1, widen it later").
   - `Supported` must contain Nightfall and every corpus circuit that fits the v1 profile.
   - A form that one of these circuits uses must be proved. A form that none of them uses may be
     refused with a named error; each refusal is listed as a known limit.
   - Going below this minimum needs the user's yes. Widening the class comes after v1.
   - No circuit is added to the corpus: the only planned deployment is Nightfall with block size 8
     (the user, 2026-12-22: "no other circuits for now, just nightfall (block size 8)").
   - **Exception: `ethereum-signature`** (the user, 2026-12-22: "Yes, leave it out"). The Rust
     verifier panics on its honest proofs (`contract-improvements.md`, A5), so no contract can
     agree with it. The generator refuses keys whose evaluation counts differ between the Rust
     prover and verifier (`CountsAgree`), with a named error; it is listed as a known limit. The
     circuit can return after a re-pin to a Rust version with the fix.
   - **Exception: a scalar tail** (`public-words--acc-point-and-scalar-fixed-tail`; the user, "refuse";
     decisions 81 and 96).

66. **Work stops only at R4** (2026-12-22; decided by the user: "yes, continue past R1 to R3,
   stop only at R4"). It changes decision 63.
   - At R1, R2 and R3 a written report is given to the user, and work goes on without waiting.
     The user can veto later.
   - At R4 the work that depends on it waits for the user's yes.
   - A failed trial still stops what depends on it until the design is revised. A changed
     headline statement or a new assumption still needs the user's yes, at any time.

67. **After v1, the port is proved equal to an Aeneas extraction** (2026-12-22; decided by the
   user: "yes, prove the two versions agree, after v1"). It changes ADR 0006, which had the
   extraction as a cross-check only. **Withdrawn by decision 109.**
   - To prove: the extracted Rust verifier and the Reference verifier give the same verdict. The
     Reference verifier stays, so no proof of v1 changes.
   - Trust then moves from the port to Aeneas's translation and to the models of library code
     written by hand, such as the curve operations.
   - Not tested: whether Aeneas can translate this Rust code. That is the first thing to try.
   - The algebra theorem is needed either way and stays in v1.

68. **The Reference runs with Rust's field constants** (2026-12-22; approved by the user: "yes,
   add the RustConstants condition to those three theorems"; found by reading the recorded
   circuits into `GenInput`).
   - **The problem.** `Algebra`, `CertifiedGenerator` and `SoundDespiteFailures` spoke of "every
     `E`", and `E` contains `F::DELTA` and the field's constants as free values. The contract
     contains one `DELTA`. So `Algebra` and `CertifiedGenerator` were false as written for any
     generator that succeeds on a key with a permutation argument: take another `DELTA`.
   - **The change.** One more hypothesis in the three statements, `RustConstants E`
     (`Spec/Input.lean`): `E.field = frFc` and `E.delta = frDelta`. It stands beside
     `E.dummyQueries = false`, which is the same kind of condition. It is not a cryptographic
     assumption: it says that the Rust verifier is the Rust verifier.
   - **Also corrected:** `frRootOfUnity` was a valid root of unity, but not Rust's (`5^t`, Rust
     has `7^t`). No theorem depended on the value. `midfall-corpus` now compares the domains of
     23 recorded keys with it.

69. **Technical choices from the review of the skeleton design** (2026-12-22; open to the user's
   veto). All of them only refuse keys, which decision 65 allows; no headline statement changes.
   - **Keys whose opening points can merge are refused.** Rust groups opening points by value. At
     `x = 0` all points coincide; if a key has two or more rotations and no commitment opened at
     two of them, the number of messages read changes and the verdicts differ. No recorded
     circuit seems to be such a key; `midfall-corpus` is to confirm it.
   - **No layout fixpoint in Lean:** the generator refuses addresses that do not print with four
     hex digits or do not fit a `u16` operand, and key contracts over 24,576 bytes (EIP-170).
     Rust accepts some of these keys.
   - **`x3` equal to an opening point needs no exclusion:** Rust panics and the contract reverts.

70. **Results of the trials T1 and T2, and what they fix for the rest** (2026-12-22; technical, open
   to veto; measurements in `docs/trials.md`).
   - T1 (one gate through the quotient compiler) took 767 lines against 890 estimated, T2 (the
     evaluation of `f`) 1,062 against 820 (stop at 1,640). Both passed, so R2 and R3 are passed and
     the design is kept.
   - Compiler proofs state what a piece of code does to the machine's stack and top register
     (`Pushes`), which composes; the emitter's forms get one lemma each.
   - Algebra proofs state a block's meaning as an equation on `ZMod r` with the values the memory
     holds (`SetWords`, `fEval_sem`), and name the Reference's own function when it has one.
71. **The main block is one value** (2026-12-22; technical). `Midfall.Gen.Main` lists the block's
   parts once. The printed text, the code the check runs on, and the helper table are three
   functions of that list, and `isBlockOf_parts` proves for every list that they belong together.
   So the field `block` of `MainChecked` is no longer a condition to establish per contract.
72. **Every named constant is tested by the generator itself** (2026-12-22; technical). The assembly
   prints numbers as names of Solidity constants. `namesAgree` (`Midfall.Gen.Names`) tests that each
   name is declared once and with the value the code has. Before, this was a test on some sections
   only (`NumFmt.name`). `assemble` will refuse a contract that fails it.
73. **The frame of `scalar_inv` is a parameter** (2026-12-22; technical). Its address depends on the
   circuit (256 bytes below `VK_MPTR`); the definitions had the deployed value. The theorems now
   hold for every address, with 0x2600 as the default of the definitions.
74. **The guard before the main block has a fixed shape** (2026-12-22; technical, internal). The
   record `HeadChecked` gets the field `shape`: the block is one `if … { revert(0, 0) }`. Without
   it the theorems on the whole contract are false: a guard that writes memory or calls a helper can
   pass the check. No headline statement changes.

75. **Two approvals by the user** (2026-12-22; "yes to" both, as put to them).
   - **One more law in `G1CodecLaws`:** encoding a point in the 48-byte form and decoding it gives
     the point back (`∀ Q, c.ofCompressed? (c.toCompressed Q) = some Q`). Without it
     `Statements.Algebra` is false for a codec that loses a point (`not_algebra_of_accepted_call`).
   - **`PrintedText` compares token streams, with no parser** (candidate B of `SKELETON.md` §10):
     the tokens of the two assembly blocks are those of the verified trees, the Solidity text
     around them is the expected one, and the key contract carries the verified payload. This
     settles the form left open in decision 59. The reader's final definition is reviewed at R4.

76. **The read schedule is a planner's definition, with one condition on the key** (2026-12-22;
   technical, from tasks S1 to S3).
   - `schedule vk F` (`Gen/Plan/Schedule.lean`) lists what the Rust verifier reads from a proof. It
     is not in `Reference/`, because it is ours and not a port; three theorems tie it to the port
     (`Proofs/Algebra/Schedule/Facts.lean`).
   - `PointSetsFixed vk F` replaces conditions 2 to 5 of `SKELETON.md` §3.1: the number of point sets
     at `x = 0` is the usual one, or the grouping fails there. The planner tests it and refuses the
     key otherwise. It holds for all 23 recorded circuits.
   - `CountsAgree vk F` is the condition under which the generator's counts and the verifier's agree;
     the planner tests it (decision 65).
   - Three docstrings in `Reference/Exec/Permutation.lean` said `3k - 2` scalars for `k` sets; the
     code reads `3k - 1`. Corrected; comments only.

77. **Every declaration's axioms are checked, not a list** (2026-12-22; technical).
   `tools/AxiomWalk.lean` walks all declarations of the library with everything they use; the gate
   fails on any axiom but Lean's three, and on a module that `Midfall.lean` does not import. The list
   in `Proofs/Checks.lean` stays as a table of contents of the main theorems.

78. **The planner refuses nine kinds of key that Rust does not refuse** (2026-12-22; technical, from
   tasks P1 to P3; `Gen/Plan/Protocol.lean`, `PlanError`).
   - They are: options outside version 1, parts of the key that do not fit
     together (`keyShape`), a wrong degree or domain in the key, a challenge after the last advice
     phase (F36), `CountsAgree` (decision 65), two rotations equal modulo the number of rows, a
     polynomial opened twice at one rotation, and `PointSetsFixed` (decision 76).
   - None of the 22 circuits of version 1 is refused; each refusal is tested on a key made wrong on
     purpose. Coverage needs each condition in `Supported`, or a proof that `Supported` implies it;
     the new conjuncts are part of R4.
   - All records of the blocks are functions of one `Plan`. An address is written once.
   - The planner has no test for overlapping memory regions, which Rust has. The check of the
     assembled code catches a clash that matters.

79. **The planner supports the raised layout** (2026-12-22; technical, carries out decisions 33, 39
    and 40).
   - `LayoutPlan.mode` says which layout; every address that is not calldata is computed from
     `LayoutPlan.low = lowBase mode`. The guard is the first part of the main block and the first
     statement of the constructor's probe (`guardPC`, `layoutGuardPC`).
   - Tested on the recorded circuits (`raisedDiff`, `test/corpus/PlanCheck.lean`): outside the
     quotient block and without the two guards, the raised text has the lines of the `pin` text, and
     each numeral that differs is higher by `0xf80`. The numbers in two comments follow the layout.
   - The key contract's construction buffer stays at `0x80` (SPEC §9.1).

80. **The quotient's compiler depends on the addresses' order and distances** (2026-12-22; from
    task P0; corrects `SKELETON.md` §7.2).
   - Two conditions make the program independent of where the evaluations are: every address in
     `[0x100, 0x10000)`, and one common distance for all evaluations and challenges. Both layouts
     satisfy the second.
   - Correctness does not rest on this. The generator checks the range, compiles with the final
     addresses, and compares the regions with those the program needs; a difference is an error, not
     a wrong contract. Coverage needs the two conditions proved.
   - The choice of the native gates is Rust's (equal on 23 circuits) and no theorem depends on it.
   - Proved: the printed block of any native gate computes the Reference's value of the gate, the
     seven-limb fusion included (`gateIdent_sem`). So the refusal of F20 (`CError.unbound`) is
     enough.

81. **Accumulators with a fixed-base scalar tail are refused in version 1** (2026-12-22; approved by
    the user, decisions 95 and 96).
   - *What it is.* In the point-and-scalar encoding the public inputs may end with one scalar for
     each fixed base. The contract leaves out the pairs whose scalar is 0, so the address of the next
     pair and the length of the multiplication depend on the calldata.
   - *Why it does not fit.* The annotated code gives every memory access one slot fixed at
     generation. Here the slot depends on how many earlier scalars were 0.
   - *Who needs it.* One recorded test circuit, `public-words--acc-point-and-scalar-fixed-tail`.
     Nightfall has the point-pair encoding, which has no tail.
   - *What is done now.* `Plan.build` refuses such an input with a named error. The text is still
     printed and compared with Rust's (equal), because the refusal is made after the plan.
   - *To support it later:* a new construct in the annotated language, a chain of conditionals, whose
     annotations depend on the step and on the number of nonzero scalars so far, and which prints as
     the same Yul. The check keeps one state for each count, so its work is quadratic in the number
     of bases. It changes `Ir/Sem.lean` and `Ir/Code.lean`, trusted files, and adds a case to every
     proof by induction on code; 600 to 900 lines. Only a draft of the definitions exists; nothing is
     proved about it.

82. **The quotient compiler's proof uses a machine on field elements** (2026-12-22; technical;
    replaces the form of trial T1).
   - `compile_correct`: if the compiler succeeds, running its program leaves the folded values of the
     Reference's identities in the main accumulator and the buckets. `compile_wf`: such a program is
     well-formed. The lemmas of T1 on pieces of a program are superseded and go.
   - `compilable` is a decidable condition on the key under which the compiler succeeds; it is a
     candidate for `Supported`, reviewed at R4.
   - `Qvm.wf` no longer asks for a table of powers when a gap is 0: the contract does not read the
     table then.

83. **The generator computes the hash of the quotient's certificate itself** (2026-12-22; closes a gap
    in "byte for byte").
   - *The gap.* Both contracts print this hash: it is word 11 of the key's header and a constant of
     the verifier. Until now it was an argument, and the tests passed the value that Rust recorded.
     A generator with such an argument needs Rust's output to print the same text.
   - *Found by* reading the planner's last function while checking that `gen : Hash → GenInput → …`
     has everything it prints: `Plan.build` had one argument more than the statement allows.
   - *Now.* `Midfall/Gen/Plan/Quotient/Certificate.lean` ports the certificate's bytes, with the
     expressions of the permutation, lookup and trash identities. The hash of every identity's
     expression and of the whole certificate is equal to Rust's on the 25 recorded circuits
     (`midfall-corpus --certificate`), and a changed gap is noticed.
   - No theorem speaks of the value: the contract compares the word with a constant, and the two are
     equal because both are printed from one record.

84. **The last stage of the generator knows nothing of the planner** (2026-12-22; technical).
   - `assemble I M S K` takes the planner's three records (main block, shell, key contract), makes
     the code, the memory map and the two texts, runs every check the theorems use, and returns the
     contract or an error (`Midfall/Gen/Assemble.lean`).
   - `genFacts_of_assemble`: a contract that comes out has every fact of `GenFacts`, whatever the
     records were. So `Lowering`, `FailureMonotone`, `GuardFailsClosed` and `MemorySafe` are proved
     for every generator that ends with this stage (`Midfall/Proofs/Lowering/Main.lean`). A mistake
     in the planner can make the generator refuse a key; it cannot make these four false.
   - The first assembly block must be one guard (`HeadChecked.shape`): without this condition the
     theorems on the shell are false, with three proved counterexamples
     (`Midfall/Examples/HeadShape.lean`).
   - The lint of written slots is a tool, not a condition of the stage: no theorem uses it, it has a
     false alarm on the deployed contract (`y^0`, read only under a condition), and every condition
     of the stage costs a proof in `Coverage`.

85. **The certified generator is one function, `Midfall.gen`** (2026-12-22; task G1).
   - `gen H I` runs the planner, `Plan.build`, and then the last stage, `assemble`
     (`Midfall/Gen/Generator.lean`). It reads nothing of Rust's output.
   - Proved for it without hypotheses (`Midfall/Proofs/Main.lean`): `Lowering`, `FailureMonotone`,
     `GuardFailsClosed`, `MemorySafe`. `CertifiedGenerator` and `SoundDespiteFailures` are proved
     from `Algebra`. `Algebra`, `Coverage` and `PrintedText` were open then; all three are proved
     since (`docs/STAGES.md`, decisions 91 and 88).
   - Tested: on 23 recorded circuits both texts are byte for byte Rust's; the generator succeeds on
     the same 23 in the raised layout; it refuses the two that version 1 excludes (decisions 65 and
     81). `midfall-corpus --stage`.
   - The deployed Nightfall pair is still printed from records written by hand: its key and options
     are not recorded anywhere the tests may read. A run of `gen` on it needs the fixture export
     (phase 10), which waits for the user. (Done later the same day: decision 97.)

86. **The quotient compiler is proved: correct, well formed, total** (2026-12-22; task Q4 done).
   - *Correct* (`compile_correct`, `compile_groups`): the interpreter's run of the compiled program,
     with what is folded before and after it, gives the groups of the Reference's linearization.
   - *Well formed* (`compile_wf`): the program passes the interpreter's test, on which the coverage
     proof of the interpreter's block rests.
   - *Total* (`compile_total`, `compilable_wf`): both hold whenever `compilable` is true. That is a
     test on one gate at a time and on four numbers, with eight numbered conditions in its docstring.
     It is true on 22 recorded circuits and false on `ethereum-signature`. It is proposed as a
     conjunct of `Supported`, so it goes to the user at R4.
   - *Cost:* 5,433 lines with their documentation, twice the estimate of 2,700. Two parts were not in
     the estimate: totality (`Takes`, `Grow`, `Total`, 1,240 lines) and the fusion passes, which are
     proved one by one (`Fuse`, `Compact`, `Modarith`).
   - *Open for the quotient block:* the meaning of the generated native code (permutation, lookups,
     trash, the native gates' folds) and of the code around the interpreter's loop.

87. **Coverage is cut into sections with one bound at every cut** (2026-12-22; `docs/COVERAGE.md`).
   - The check's state between two sections is bounded from below by one shape, `cutS`: the names in
     scope, `r`, the key and `data` written. Tested on every recorded circuit in both layouts before
     proving anything (`midfall-corpus --bounds`).
   - Proved: the sections' triples give the check of the whole block (`main_accepted`), and with the
     tests of the records the last stage returns a contract (`assemble_ok`). Four of eleven sections
     are proved. The rest is a table of tasks.
   - `Supported` needs more conjuncts than it has. The proposal has a Boolean mirror that agrees with
     the generator on the 25 recorded circuits (`--supported`). Two bounds are new to this work: at
     most eight point sets (recorded: 5), and at most 173 public inputs and blinding rows together
     (recorded: 45), because the Lagrange table must end before the next window (F1). All new conjuncts
     go to the user at R4.

88. **The printed-text theorem is proved for `gen`, and `gen` tests what it needs** (2026-12-22).
   - `gen_printedText : PrintedText gen`, without hypothesis: a small trusted reader
     (`Midfall/Spec/Text.lean`, about 240 lines of code) reads both texts back and finds the tokens of the
     two proved trees and the bytes of the key. The user approved the statement (comparison symbol by
     symbol); the reader's file is new in the trusted base and is shown at R4.
   - It needs one more reason to refuse, `textOk`: names, number formats and comments that can be read
     back. It replaces the test `namesAgree` of decision 72, which is weaker. Coverage has to show that
     it never fails (task R6).
   - The claim about solc that the reader makes trusted is tested with solc's own syntax tree
     (`tools/solctokens.py`): on 81 texts, 682,093 tokens (665,921 before the constructor's probe was
     compared too, 2026-12-23), the two readings are equal; solc refuses 5 more; none differs (solc 0.8.35 and 0.8.30).

89. **One more condition on supported keys, `firstRun`** (2026-12-22; proposed for `Supported`, R4).
   - What the transcript absorbs before its first challenge must fit its buffer. The Rust generator
     sizes the buffer without the second phase's commitments (finding F38), and the byte-identical
     layout copies the size. So keys with more than 67 public inputs, two or more advice phases and no
     challenge after the first phase are outside version 1. The generator refuses them already.
   - The alternative, a larger buffer for these keys, gives another text than Rust's. Left for later.

90. **The generator refuses four more kinds of keys** (2026-12-22; technical, for veto).
   - Found while the algebra's stages were stated: for each kind, `gen` returned a contract and
     `Statements.Algebra` would have been false for it. The statements stay as they are; the checks
     are in the planner (`checkInput`), each with a control in `midfall-corpus --plan`.
     1. The key's barycentric weight is not `1 / 2^k`. The Rust verifier takes it from the key; the
        contract computes `1 / 2^k` itself.
     2. A column of the permutation argument is not queried in the current row. The Rust verifier
        panics on every proof; the contract would read another word.
     3. The table of the Lagrange block does not fit (F1): more than 173 public inputs and blinding
        rows together.
     4. The key has no commitment at all: no fixed column and no permutation. The interpreter reads
        its program in whole words, so at the last bytes it would read past the key's data.
   - A key made by Rust's `keygen` never has the first two; the fourth has nothing to prove. No recorded circuit is refused.
   - This replaces the plan of 2026-12-21 for F1, "the Lean layout moves the later slots up". It was
     never built, and a second memory layout for such keys is more to prove than it is worth in
     version 1.

91. **The class of supported keys is final, and `Coverage` is proved for it** (2026-12-22; for R4).
   - `Supported` has 23 conditions, all on the input alone (`Midfall/Spec/Supported.lean`). Each says
     of what kind it is: a refusal of the Rust generator, true of every key that Rust makes, the length
     of a table of the contract, or a limit of version 1. `docs/COVERAGE.md` §6 lists them.
   - The condition on the quotient is `QuotientOk`, six tests on one gate at a time. The compiler's own
     condition, `compilable`, is not enough: `compilable_not_enough` has a key for which the second
     compilation, with the real addresses, fails. Found while proving that the second compilation
     succeeds whenever the first does.
   - `Supported` names definitions of the generator (`Compilable`, `keyChecks`), whose files are not
     among the trusted ones. A change there can make the class smaller or larger, never a contract wrong.

92. **The reader refuses a constant with the name of a word of Yul's** (2026-12-22; for R4).
   - Before, the reader could be led to read a statement `leave` as a number (finding H6). One more
     test in `readVerifier`; the proof that printed contracts are read back needed ten lines more.

93. **An independent audit of the final statements before R4** (2026-12-22; Fable 5.2, reading only).
   - It found one hole (H6, fixed) and sentences that promised too much: they now say that A3 is
     excluded for Nightfall too, and that `gen` has not been run on Nightfall's key.
   - It pointed out that one fact behind "Rust rejects every call in A1" was assumed
     (`PrefixRunDetermined`). It is proved now, by a stronger form of the logic for reads: a run gives
     the same result over any proof with the same slices (`Schedule/Replay.lean`, 194 lines).
   - It did not look at: the Rust port below `Accepts`, `Ir/Sem.lean` in detail, the numbers in
     `Supported` against Rust's `memory.rs`, solc without `--via-ir`, `spillcheck`.
   - It noted that `HonestPrecompiles` speaks of every input, also of those the contract never sends.
     On a chain whose MODEXP has no length limit (EIP-7823) the hypothesis is false as it is written,
     for inputs longer than the contract's. Kept: the target is a chain with the Osaka rules.
     (Changed by decision 155.)

94. **A second audit, of what the first did not read** (2026-12-22; two readers, Opus 5.6).
   - The port against Rust: no difference in the ported build. Four wrong explanations corrected; one
     names a build that behaves differently (the trace feature, SPEC §2.3).
   - `Ir/Sem.lean`, `Supported`, `TwoAdicity`, `Codec`: no error in a definition. The reason given for
     `Linked` in `Algebra` was wrong; corrected.
   - `tools/spillcheck` gave a verdict on runs that had checked nothing (register F14, point 6). Fixed;
     it now has controls (`selftest.py`) and is one of the gates.
   - The list of trusted files was incomplete by four files of `Ir/`. The list is now computed from
     the statements (`tools/TrustedClosure.lean`) and compared by the gates.

95. **R4 is approved by the user** (2026-12-22: "Yes, approve").
   - The question named: the nine statements, the three exclusions, the supported keys (with the
     refusal of decision 81), the list of trusted files, the move of the proofs into the main tree,
     and the record of the new fingerprints.
   - The approved versions are those whose SHA-256 is in `tools/statements.sha256`. They are the ones
     that were shown: compared before and after the move.
   - Not part of it: a commit, a push, and the export of Nightfall's key (Phase 10).

96. **The refusal of decision 81 is final for version 1** (2026-12-22; decided by the user: "refuse").
   - *What happened.* Less than a minute after the approval of decision 95, the user answered the
     question on decision 81, still open in a side chat, with "Keep it in v1". Work on the support
     began. They then said that they had taken the format for Nightfall's compact encoding. That
     one is the point pair, which version 1 supports. Asked again with the formats explained, they
     answered "refuse". Each answer was checked in the transcript of the session where it was typed.
   - *What follows.* Decision 95 stands as approved: `accNoTail` stays, and no trusted file changes.
     It is an exception to decision 65 that the user agreed to, beside `ethereum-signature`.
   - The work begun was in a copy, and was stopped; nothing of it is in the tree.

97. **`gen` was run on Nightfall's own key, and prints the two deployed files** (2026-12-22; the user:
    "Rebuild and run").
   - The key was put together again from the deployed key contract and from Moonlight's circuit
     (`corpus/nightfall-key`; Phase 10 says why this works). Its digest is the deployed one.
   - On it the pinned Rust generator and `Midfall.gen` both give the deployed files byte for byte:
     202,201 and 78,585 bytes, after Nightfall's renaming of the two contracts. The trusted reader
     (`Text.Printed`) finds in the deployed texts the blocks and the payload that the theorems speak
     of. So the nine theorems apply to the deployed pair. Their hypotheses stay: the exclusions A1 to
     A3, and the assumptions in `ARCHITECTURE.md` §8.
   - What is not a proof here: that this compiled run of `gen` returned these texts, that the two
     files are what is on a chain, and that solc compiles them right (register F14, `spillcheck`).
   - The key is inside `Supported`, by computing every condition (`midfall-corpus --supported`), and
     `gen` accepts it in the `raised` layout too.
   - The key is not stored in the repository. `tools/gates.py` runs the comparison where it exists.
   - Later the same day, `block_size_64` too: the same program rebuilt its key, with the deployed digest,
     and `Midfall.gen` prints its two files byte for byte. `docs/NIGHTFALL.md` says how to repeat both
     (the user: "document it and explain how to reproduce"); `midfall-generate` writes the contracts.
   - A comment in `Midfall/Statements.lean` said that `gen` was not run on this key. Corrected with
     decision 99.

98. **Equality with the Rust generator's output is checked by comparing the files, and is not proved**
    (2026-12-22; the user: "I thought it just suffices to compare line by line"). ADR 0002 stands.
   - For a while that day a proof for all keys was wanted ("yes, prove it, ignoring whitespace and
     comments"). It was stopped when it was clear what it adds: for a key at hand, comparing the two
     outputs is stronger, because it uses the real Rust output. A proof would only spare that
     comparison for future keys, and it would make a Lean copy of the Rust generator trusted.
   - What was done before the stop: a design (`docs/RUST-TEXT.md`), and a proof that the key contract
     is what Rust's own template prints, byte for byte, for every plan. The proof is not in the tree;
     a copy is in `.toolchain/rust-equality`, which git ignores.
   - **The method for a new circuit** is in `README.md`, "A new circuit": run both generators on its key
     and compare. When the texts are equal, the nine theorems speak of the Rust contract.

99. **The three statements about the mathematics are shorter, and the security statement is stronger**
    (2026-12-22; the user, on a review of the finished development: "Apply the fixes"). Decision 98
    was made the same day on another branch, now merged.
   - `Algebra`, `CertifiedGenerator` and `SoundDespiteFailures` each repeated ten instance arguments,
     five objects and six assumptions. They are now one `S : Setting` and one `S.Faithful I P`
     (`Midfall/Spec/Setting.lean`). For the first two nothing else changed: each is equivalent to its
     old text, which was checked by a proof outside the tree.
   - `SoundDespiteFailures` no longer excludes A2, in which the Rust verifier accepts. It implies the
     old statement, by the same kind of check. For a circuit without an accumulator one exclusion is
     left, A1.
   - The proofs inside `Proofs/Algebra` keep their form: only `algebra_of_parts` takes a setting apart.
   - Comments in the trusted files that were wrong or out of date are corrected (`Statements.lean`,
     `Supported.lean`), and so are headers that named lemmas which do not exist.
   - The trusted files changed, so `tools/statements.sha256` has new values.

100. **The reader asks where the constructor's probe writes** (2026-12-22; the same answer of the user).
   - Finding H7. One more test in `isProbe`; `probe_above` proves it of every memory map.

101. **The text that goes on chain is the Rust generator's** (2026-12-22; the user, asked which of the
    two texts will be deployed: "Rust's output"). This confirms ADR 0002, against the reviewer's
    advice to deploy the Lean generator's text. What it means for the claims:
   - The theorems are about the text of `Midfall.gen`. They reach a deployed contract only if `gen`,
     run on the same key and options, prints the same bytes. This is known for the recorded outputs
     and for the Nightfall pair (decision 97), and for no other contract until it is compared.
   - The Rust generator does not print the layout `raised` at the pin, so a deployed contract has the
     layout `pin`. Its step from the Yul to the bytecode rests on `tools/spillcheck`, run on that
     contract (F14) and its key: another key needs its own run (decision 162).
   - **A gap.** `midfall-deployed-key` compares one contract with `gen`, but with Nightfall's
     contract names written into it. On `poseidon`, `ivc-decider` and `shape-7` the trusted reader
     finds the theorems' blocks and payload, and the program still fails, on the names alone. (Closed
     by decision 103.)

102. **The pin stays at `33281c58`** (2026-12-22; the user, asked which Rust commit the next deployment
    uses: "Stay on the pin"). The ten generator fixes on `origin/v2/bundle` are not followed. They were
    read one by one, for what they change in a contract whose text equals that of `gen`:
   - The overlap of the Lagrange table (F1): `gen` refuses the keys that have it. Scalars out of range
     and wrong quotient bytecode: excluded by the theorems.
   - The higher memory base (F14): `tools/spillcheck` stands in for it, for each contract.
   - Typed errors, exact call gas, probes at deployment, the build number: they do not change which
     proofs are accepted. The key's digest in the batching hash: hardening, and A3 stays.
   - The check of the setup's G2 point: nothing here does this, and no theorem can notice a setup whose
     secret is known, because the Rust verifier accepts the same forged proofs. The fix changes no
     template, so the check can be made outside the generator.

   What would reopen this: a change of the Rust verifier (`proofs/src`), or a wish for typed errors or
   bounded gas for their own sake. The typed errors touch 13 of the 18 templates.

103. **One command says whether a pair of contracts may be deployed** (2026-12-22; the user, asked whether
    to build a release check for each new contract: "Build it"). `tools/release.py` asks whether the
    proofs build, whether `gen` prints the same two files, whether the setup is approved, and whether
    solc's memory is apart from the verifier's. README, "Before a deployment".
   - The comparison is `midfall-deployed-key`, made general: the names of the contracts are taken from the
     files. It keeps its name because `Statements.lean` names it, and that file is trusted and stays as it is.
   - The files must be equal, comments included, although the trusted reader ignores comments. A
     difference that the reader accepts is still a sign that something else was generated.
   - The approved setups are the Filecoin ceremony's and Midnight's production setup. The list is in
     `test/corpus/DeployedKey.lean`. **Open to veto:** which setups are on it.
   - `tools/release_selftest.py` runs it on twelve cases with a known answer; nine must be refused. It is
     one of the gates.

104. **The port and the contract are run on proofs with an accumulator** (2026-12-22; the user, asked whether
     to test the port on such proofs: "Yes, do it", and that Nightfall has an accumulator). Until then the
     port had been compared with Rust on proofs without one only, and Nightfall's contract by its text only.
    - `test/accumulator/` computes the pairing (the ate pairing, about 200 lines, with known answers) and
      makes from it the `Setting` of the theorems. The missing proofs, that the points are a group and the
      pairing is bilinear, are left out in `unsafe` code. Lean's logic sees an unknown setting, so no
      axiom is added.
    - A yes of the program for the port is proved to be `Setting.RustAccepts` (`port_sound`). A no is not.
    - Calls: 120 of our own with the pinned prover (`corpus/accumulator-proofs`), and 78 from the four proofs in
      Nightfall's tests, for the block sizes 8 and 64. Nightfall's are not stored in the repository.
    - Result: no difference between the port, the meaning of our contract, the pinned Rust verifier and
      the compiled contract. Nothing new for the register of bugs.
    - `fastSmul` replaces the byte model's multiplication in the test, for speed. It is compared with the
      model on known answers, not proved equal.

105. **The hypotheses of the main theorem can hold together: proved** (2026-12-22, my decision under the
    goal; a review in the parallel session had named it as the largest gap).
   - Why: if two assumptions contradicted each other, the theorem would be true and say nothing. It has
     happened with an earlier text of one clause (`holdsOld_unsatisfiable`).
   - `hypotheses_hold` (`Midfall/Proofs/Witness/`): for every hash and every supported input whose
     points are points, there are contracts, a chain, the mathematics and a call for which every
     hypothesis of `CertifiedGenerator` is true. The three standard axioms.
   - The first group is every point that the precompiles accept. It has exactly `r` elements, because
     the curve has at most `2p + 1 < r²` points. That the byte model computes mathlib's group law is
     proved for both curves.
   - **Not shown:** a call that is accepted (it needs a valid proof); that BLS12-381 with the ate pairing
     is such an example. The pairing of the example comes from discrete logarithms.
   - `midfall-points` computes the condition on the points for each recorded key and Nightfall's. That
     `sG2` is a multiple of `g2` cannot be computed; it is what a setup is.
   - Two comments in trusted files were wrong and are corrected, with the user's yes ("fix both comments
     and commit locally"): "No object in this library satisfies `Holds`" (`Eip2537.lean`), and
     "prime-order curves" in `affineDouble` (`Externals.lean`), where only the subgroups have prime
     order. No definition changed. The fingerprint of `Midfall/Spec` has a new value.
106. **A text is the text of one tree only: proved** (2026-12-22, my decision under the goal). It was the
    risk that `docs/SKELETON.md` §10 left open when `PrintedText` was designed.
   - Why: the theorems speak of trees, and a text is deployed. `PrintedText` says that the text has the
     tokens of the verified trees. If another tree had the same tokens, solc could read that one.
   - `tokensOf_inj`: two trees with the same tokens are equal. `gen_onlyTrees`: the text of a generated
     verifier has the tokens of `A.headGuard` and `A.main` and of no other tree. Proved with a parser
     that the statements do not mention. The three standard axioms.
   - It holds of every text that the reader accepts, so also of the Rust generator's file when its
     tokens are the same. The comparison of the files (decision 98) then gives equal trees.
   - **Still trusted:** that solc splits a text into the tokens the reader finds, and follows Yul's
     grammar as `tokensOf` writes it (`Midfall/Spec/Text.lean`); tested against solc's own syntax tree.
   - Two comments in trusted files were out of date and are corrected, with the user's yes: "it is not
     proved" at the end of the module text of `Midfall/Spec/Text.lean`, and "no instance proves it,
     because the library has no concrete BLS12-381 codec" in `Midfall/Spec/Assumptions/Codec.lean`. No
     definition changed. The fingerprint of `Midfall/Spec` has a new value.

107. **The direct quotient is an option of the generator, and it is proved** (2026-12-22; the user: "i want
    the direct quotient proved and included as option, before tackling the aeneas track"; how it is
    built is my decision under ADR 0008, and is ADR 0009).
   - The option is `RenderOptions.quotientLowering`. The default is the interpreter, and its output is
     what it was. All nine theorems hold for both values, with no new hypothesis.
   - It is a port in small passes, each with its proof, as ADR 0008 asks. A check of the output for
     each circuit was considered again and rejected again: `Coverage` would then be observed.
   - The permutation argument, the lookups and the trash arguments are printed by one set of
     emitters for both quotients. They have a parameter, the way to add up the identities.
   - **Trusted files changed, approved by the user on 2026-12-22:** two forms of annotated code, `let x` and an
     expression with one helper call in it (`Midfall/Ir/{Expr,Code,Sem}.lean`), the option
     (`Midfall/Spec/Input.lean`), and the condition on the quotient, which has a second case
     (`Midfall/Spec/Supported.lean`).
   - Tested on 752 recorded calls (718 until 2026-12-23): the port, both contracts and the Rust verifier agree on each.
   - The Rust text of this option exists on the branch `quotient-hybrid` only (`d5a7e306`). By decisions
     101 and 102 a contract with it can go on chain when the user moves the pin to a commit that has
     it. Until then it is an option of the Lean generator, tested against that branch.

108. **The Aeneas track: a prototype was run, and the plan recommends less than decision 67 asks for**
    (2026-12-22; the user asked for the plan, the prototype and the revision, and allowed the two
    downloads; the recommendation is mine and **waits for the user**).
   - The plan is `docs/AENEAS-PLAN.md`, the prototype is `prototype-extraction/`.
   - **Found:** Aeneas refuses `prepare`, and so the Rust verifier as a whole. About 235 of its 2,503 lines
     translate without a change. For `compute_inner_product` and `rotate_omega` the translated Rust is
     proved equal to the port, with the three usual axioms; for `read_n` the same after its closure was
     rewritten as a loop. For the others a rewritten copy would be needed, and for
     `construct_intermediate_sets` that copy keeps 10 of 62 lines.
   - **Recommended:** comparison tests of the real Rust functions against the port first; proofs for the
     functions that translate unchanged or nearly so; the rest when the tools accept it.
   - **Unchanged (ADR 0006, decision 67):** the port stays the Reference verifier, and the generator and its
     proofs stay based on it. The plan gives the reasons in §4.4.

109. **No Aeneas track; the functions of the port are run against Rust's own** (2026-12-22; the user:
    "Start the tests", "ok then don't bother with aeneas"). It withdraws decision 67.
   - **Dropped:** a proof that the port equals a translation of the Rust verifier. Nothing in the
     project depended on it. `docs/AENEAS-PLAN.md` and `prototype-extraction/` stay as a record.
   - **Instead:** `midfall-function-runs` (`test/functions/`, `corpus/function-runs/`). A test-only copy of
     the pinned workspace draws random inputs, broken ones too, and runs 19 parts of the real verifier
     on them; the port must give the same value, error or panic. The parts are those where an error in
     the port is hard to see, such as the grouping of the openings, the three arguments, the
     degrees and the interpolation. The Rust crates themselves are not changed.
   - **Result:** 190,000 runs, no difference in a value, and none in whether Rust returns, fails or
     panics. In a few runs both panicked and the port named another line (`port-audit.md`, H1); no verdict
     depends on it. It is corrected (decision 110).
   - **Do the tests notice errors?** 76 errors were planted in copies of the Rust code, one at a time. The
     200 stored runs of each part notice all of them. The full check runs these runs, and one wrong result
     for each planted error.
   - **What stays open:** that the port is the Rust verifier remains tested and audited, not proved. The
     transcript, the decoding, the final pairing and `prepare` as a whole are tested on recorded
     proofs only.

110. **The port names the right line of a panic in the permutation identity** (2026-12-22; the user, told
    that the label is wrong and that the file is trusted: "please fix the label").
   - `Permutation.columnEval` takes a flag, `right`, that says which of the two products reads the column.
     The flag chooses the line number in the panic's name and nothing else. No value and no verdict changes.
   - One proof needed a lemma of a few lines, `columnEval_right`: both products read the same value.
   - The fingerprint of `Midfall/Reference` changes with this decision, and no other.

111. **The design document becomes the full specification of the generator** (2026-12-22; the user asked
    for "a comprehensive specification [...] with complete spec/design/proof architecture and techniques").
    It replaces the limit of ten pages in decision 57.
   - Four parts: specification (every one of the nine statements, clause by clause, in Lean and in words),
     design, proofs with a catalogue of techniques, boundaries and assessment. `docs/design.tex` holds the
     preamble, `docs/design/` one file per chapter.
   - `tools/listings.py` compares every quoted piece of Lean, and the Lean side of every reading table, with
     the library. It is not a part of `tools/gates.py`: a changed proof need not wait for the document.
     (Reversed by decision 160.)
   - The document is not trusted. If it and `Midfall/Statements.lean` differ, the Lean file counts.

Decisions 112 to 116 answer a critical review of the design that the user asked for ("roast"), and
then "apply the fixes from the roast" (2026-12-22). What they cannot fix is listed at the end of 116.

112. **Every run agrees: a tenth statement** (my decision under the goal; the trusted file changes,
    approved by the user on 2026-12-22, "Approve them", `reviews.md` R5).
   - **Why:** `Contract.Accepts` says that *some* run returns `true`, because the model lets `gas()`
     report any word. Nothing said that the other runs agree, so the headline could be read as weaker
     than it is meant.
   - **What:** `Statements.EveryRunAgrees`: for the generator's contracts, if one run returns `true`,
     every run of that call that ends returns `true`. Proved by a second walk of the shell with "every"
     for "some" (`Midfall/Proofs/Lowering/Shell/AllRuns.lean`); `gen_everyRunAgrees`.
   - **Not claimed:** the same in the world where precompile calls may fail; there it is false.
   - `SoundDespiteFailures` now comes first in `Midfall/Statements.lean`, with a docstring that reads
     alone: it is the statement that security rests on.

113. **The counts behind "the events are rare" are proved; the odds are not** (my decision).
   - `Midfall/Proofs/Rarity.lean`: at most `n` values of `x` give A2; at most one `α` gives A3 when
     Rust's two equations do not both hold; for A1, at most one `β` for each input makes `f + β` zero,
     and then at most the sum of the degrees for `x`. No statement uses the file.
   - **Not proved:** the step from counts to odds, which needs Keccak as a random function.
   - **Found while writing it:** "no prover can steer a proof into A1" was wrong. The prover sends the
     evaluations after `x`, so a wrong evaluation reaches A1 at will. What is rare is A1 with the
     contract accepting, which needs the multi-open to pass on a wrong evaluation: excluded by the
     binding of KZG, an assumption that is not proved. SPEC §2.5, the design document and
     `contract-improvements.md` A1 are corrected.

114. **A1 names no line of Rust's source** (my decision; trusted files change, approved by the user on
    2026-12-22, `reviews.md` R5).
   - **Was:** "the linearization panics at `proofs/src/plonk/logup.rs:460`", a string from the port.
     A theorem's meaning hung on a line number.
   - **Now:** "the linearization panics". For a generated contract, a proof with all the messages of
     its key and `x` outside the domain, `linearize_panics_iff_gen` (`Midfall/Proofs/Algebra/Main.lean`)
     proves that it panics exactly when some input `f` of some lookup has `f(x) + β = 0`. The proof
     carries "a denominator is 0" through the walk of the lookups (`QuotientV/Lookup.lean`,
     `Identities.lean`, `Linearize.lean`) and shows that the walk leaves no input out.
   - The name of the panic is now in the proofs (`QuotientV/Lookup.lean`), not in a trusted file.

115. **The hand-run tests of the algebra's groups run in the full check** (my decision).
   - The seven programs of `docs/STAGES.md` §6 are one executable, `midfall-stages`, and
     `tools/gates.py` runs them (about 90 seconds, four at a time).
   - One of them, `QuotientStage`, no longer compiled: decision 107 had changed two names that it uses.
     That is the reason for this decision.
   - New checks in it: the linearization block's code against `linStage` (W5, which had no test), for
     the plan's `k` and for `k = 0`; and `linearize_panics_iff` on every case, including the one that
     forces a denominator to 0.
   - `StageOpening` returned 0 even when a comparison was false; it now fails then.

116. **The states of the algebra's chain have names** (my decision). `a.reads`, `a.quot`, `a.lin`,
    `a.accPts`, `a.entry` instead of `a.1.1.1.2` and the like (`Stages/Chain.lean`). They are
    abbreviations, so no proof changed its argument. The proofs about the relations at the cuts still
    take conjunctions apart by position; a comment in `Glue/ChainFrames.lean` says which is which.
    (Superseded by decision 119: the states and the relations are structures.)
   - **What the review asked for and this work does not do:** an audit by a person outside the project
     (every audit so far was by a model); a proof that the port is the Rust program (tests only,
     decision 109); a merge of the direct mode into Rust (the Rust crates stay unchanged); one tree of
     code instead of four (the Rust text, the annotated code, the meaning, the typed stages); a smaller
     `Coverage`. The quirks of Rust's text that the Lean generator copies stay copied: the deployed text
     is Rust's.
117. **A headline about the two printed texts** (my decision; a trusted file changes, for the user's
    approval). `CertifiedGenerator` speaks of `Shell.code A fmp`, the trees that the generator built. A
    reader of the deployed contract has only its two texts. `CertifiedText` states the same equivalence
    for every pair of trees and every payload that the trusted reader (`Spec/Text.lean`) finds in the
    two printed strings, so the trees of the generator no longer appear in the statement. Proved in
    `Proofs/TextHeadline.lean` from `gen_onlyTrees` (the reader finds one tree for each text) and
    `gen_certified`.
118. **The prototypes leave the tree** (my decision). The seven folders `prototype*` (486 files, with
    their own copies of the Yul semantics) explained how the design was found and were built by
    nothing. They are removed after commit a268dc8e, which is on the remote; `git show
    a268dc8e:formal/<path>` reads a file, `tools/prototype-files.txt` lists them, and the names check
    accepts a docstring path that ends one of them (the docstrings that say "transcribed from prototype
    round 4a, `Proto/Code/Code.lean`" keep saying it).
119. **The states of the algebra's chain and the relations at its cuts are structures** (my decision).
    `St1` to `St7` extend one another by one field each, and `R1` to `R7`, `RepLin` have a named field
    for each fact, with a docstring. `Refines.step` takes the constructor of the next state. Positional
    projections in the chain's files went from 146 to 50, chains of two or more from 58 to 3; the
    rest are the stages' own pairs. No stage theorem changed.
120. **Two checks against drift** (my decision). `tools/names.py`, in the text checks, finds every
    name of the lists of main definitions and statements in its own file, and every backticked path and
    module name of a docstring in the tree. It found 20 wrong names, which are corrected. The trusted
    closure (`tools/TrustedClosure.lean`) now lists the definitions that the statements reach, with a
    structural hash of each (`tools/trusted-definitions.txt`, `docs/TRUSTED-DEFINITIONS.md`): 1,838
    constants in 53 modules. The full check reports which definition changed, not only which file.
121. **What nothing uses is listed, and the list may only shrink** (Its counts are superseded by decision 129.) (my decision). `tools/Reach.lean`
    sorts the 10,131 declarations written in the library's files (instances and what Lean makes for
    a type left out): 8,556 are used by the proof of a statement (from the theorems `gen_*` of the
    eleven statements, the counts of `Rarity.lean` and the witness), 378 only by an example, 194 only
    by a test program, 97 only by a theorem that `Proofs/Checks.lean` reports on its own (such as
    `AExpr.chk_eq`, decision 122), and 906 by nothing (10,721 lines). The review's count, 2,036 of
    11,975, also counted what Lean makes for a type and what the tests use. Of the 906, 717 are in
    trusted files: 135 known-answer tests of trusted definitions, which stay, 237 definitions (most in
    the port of Rust's verifier: functions that the verifier does not call) and 322 theorems.
    Removing them is a change of trusted files, for the user. 189 are in the other files (1,966
    lines, 125 of them theorems). `tools/unused.txt` lists all 906; the full check fails when a
    declaration joins them, and when an entry is used again or removed, so the list only shrinks.
122. **The check gives its own reason, and the proofs use the tools** (my decision). The check of the
    annotated code is written once: `AExpr.chk`, `ioChk` and `aroundChk` return the reason of a
    refusal, `chk_eq`, `ioChk_eq`, `aroundChk_eq` prove that they accept what `AExpr.ok`, `ioOk` and
    the case of `ACode.check` accept, and `why`, `ioWhy` are their reasons. Writing them found three
    wrong reasons (register H8). The states of the check are written with field names at 327 places.
    `Lin.lean`, the worked example, goes through the block with one tactic of `Steps.lean` for each
    statement. Ten of the 17 places that wrote a builder's code out again in a proof
    (`have hcode : … = …`) use a lemma proved by `rfl` next to the builder (`linearizationPC_toACode`,
    `openingPC_toACode`, `denominatorsPC_toACode`, …); the seven others are not copies of a builder
    (an application of `codeLines_solText`, a reindexing, a semantic equation).
123. **The supported class says what it asks, except for one field** (my decision; trusted files change,
    for the user's approval). `Supported` asked `QuotientSupported I`, which runs the planner and the
    quotient compiler. Now 23 of its 24 fields are conditions on the key alone: `KeyFits` restates the
    planner's tests of the key's shape, `QuotientReadable` (`Spec/Quotient.lean`) asks that every
    polynomial of the quotient can be lowered (no virtual selector, every query and challenge the
    key's own) and that every gate after the first four has a simple selector, the bounds are named
    constants with the Rust table or buffer they come from (`rotationRoom` = 28, `setPolysRoom` = 65,
    `setEvalsRoom` = 56, `lagrangeTableRoom` = 175, `firstRunInputs` = 67, `maxKeySize` = 2^15;
    `pointSetRegions` = 8 is only the number of region names that `MainMap.table` writes down), and
    the definitions of the counts the fields use moved from `Gen/Plan/Schedule.lean` to
    `Spec/Schedule.lean`. `Proofs/Coverage/Sections/QuotientInput.lean` proves that these fields give
    the old condition's parts. **One field, `compiler`, still runs the generator**, and its docstring
    and the module's say so: which instructions the compiler picks depends on the addresses the
    planner chooses (`proved`), sharing of subexpressions can drop a line that a later one reads
    (`names`, finding F20), the size test depends on the gas heuristic (`range`), and the direct
    mode's room depends on the lengths of the merged spans. No condition on the expressions alone that
    implies these was found. So `Spec/Supported.lean` imports one generator module,
    `Gen/Plan/Compiler.lean`. The corpus gives the same answer as before (23 of 25 keys inside, both
    Nightfall keys inside); `ethereum-signature`, outside before, is now outside for one more reason
    (two gate polynomials without a simple selector).
124. **The printed comments are data** (my decision). The comments that the contract prints were
    written inside the builders: 912 of the 3,826 code lines of `Ir/Blocks`. They are now named
    definitions in twelve modules `Ir/Blocks/Comments/<Section>.lean` (and, for the direct quotient,
    in `Gen/Plan/Direct/Comment.lean`), each with its deployed line numbers; a comment that depends on
    a number is a function of it, and where the generator chooses between two comments the choice
    stays in the builder. The builders are 3,069 lines of code with no printed comment in them. The
    printed texts are byte for byte the same (the corpus, the direct quotient, and the deployed
    verifier and key contract on Nightfall's key). Left: the NatSpec of `Gen/Shell.lean`, which is a
    template of text lines, and three short notes in `Ir/Helpers.lean` that a simproc reads at their
    site.
125. **One notion of a normal run, one induction over the code, general rules** (my decision). In the
    algebra, `RunsTo m W Q V σ` (`Stages/Runs.lean`: the code ends normally, in a state with `Q`, and
    changes only `W`) is the one definition that `Refines`, `RefinesIn`, `Adds`, `AddsPiece`,
    `AddsTerms`, `AddsBetween`, `WalkStep` and `Makes` are stated through, with one composition rule
    and one frame rule; five more frames use its `SameOut`. Four frames written as chains of
    exclusions stay (`SideDone`, `SameData`, `PowInv`, `Copied`). The four inductions over the code
    that differed only in their predicate (`keepsL`, `retFreeL_sem`, `sameLookL`, `calmL_sem`) are
    instances of `CodeInv.holds` (`Stages/CodeInduct.lean`), whose cases are written once;
    `next_names` stays its own induction, because what it tracks grows with the code. In Coverage,
    one general rule for each one-line form (`Acc1.letE_le`, `assign_le`, `store_le`,
    `callFlag_le`) gives 15 of the old rules in one line each: the rules with their own evaluation
    of the check went from 26 to 20, and the direct uses of `Acc1.of_check` from 52 to 40. The
    transcript's call rules still evaluate the check themselves.
126. **One lowering of the gates** (my decision). The interpreter's `lower` (to `QExpr`) and the
    direct path's `lowerN` (to `NExpr`) had the same tests, errors and recursion. Now `lower` is
    `(lowerN cs L e).map (NExpr.toQ p)` (`Gen/Plan/Quotient/Gate.lean`), and `lower_eqns` proves
    that it has, case by case, the equations of the old recursive function, which were Rust's
    `quotient_expr_from_expression`. `lowerN_correct` is the one induction, and `lower_correct`,
    `lower_mem`, `lower_up`, `lower_ok` are corollaries. The inductions over a gate along a lowering
    went from 12 to 8, and the proofs about the two lowerings from 685 to 601 lines. The generator's
    output is the same (corpus, quotient programs, the direct quotient, the stage tests).
127. **Rust against the port on generated keys** (my decision; the second review's item 2). A
    program (`corpus/pin-outputs/helper/src/circuits/generated.rs`, `shape_variants.rs`) makes
    random circuits from seeds and the seven recorded shapes with one switch turned, runs Rust's
    pipeline on each (keys, both quotient modes, a valid proof, its changed copies, the verdicts of
    the pinned verifier and of the Rust contract), and `corpus/generated/run-lean.py` runs the Lean
    side. 370 generated keys and 6 made by hand: 12,372 Rust calls; on the 6,095 calls of 193 keys
    that ran in Lean, the port and both Lean contracts gave Rust's verdict every time, and the text
    of every key inside the class is Rust's. It found A6 and F40, a second case of A5, and two gaps of
    the test reader (H9, H10). The folder keeps 53 keys (15 MB): those of the findings, a cover of
    the designs' features, every fourth seed, two copies of each shape; `make.sh` makes the rest. The
    call checks take hours and are not part of the full check.
128. **Loops keep one annotated copy per pass** (my decision, against the second review's
    proposal). The review proposed loop bodies whose annotations are expressions in the loop index,
    so that the passes erase to the same Yul by construction and the check no longer compares them
    (`stmtsBeq`). The passes differ by more than an index that grows with the pass: the permutation's
    loop gives each pass a fold whose check state names the pass (`permContPC`, `foldPC P ⟨_, some
    ("q_perm_i", t + 1)⟩`), and the transcript's reads give each pass its own slots and kinds. Such
    annotations would need their own language of expressions in the trusted code type, and every
    proof about a loop (111 places in 57 files) would change. That is a rewrite, as the merge of the
    four code trees is. The comparison is a test of 15 lines in the check and costs nothing at run
    time; it stays.
129. **Dead code: what the walk could not see, and what was removed** (my decision; the numbers of
    decision 121 are superseded). Of 165 declarations outside the trusted files that the walk of
    decision 121 called unused, 33 were deleted, with the lemmas that only they used. Most of the
    others were used where a proof term keeps no name: tactics and notations, simp sets and
    simprocs, members of a mutual block, lemmas proved by `rfl` that a `simp` list names, names
    that a test reaches by dot notation, a `#guard`. `tools/Reach.lean` now follows mutual blocks
    and has a part `syntax` (parsers, simp sets and their members, simprocs, declarations whose
    type is a class); `tools/gates.py` adds every end of a dotted word of the tests, and a part
    `named`: a declaration that some code of `Midfall/` names outside its own text. Now 8,886
    declarations serve a proof, 379 an example, 205 a test, 100 a checked theorem, 99 syntax, 484
    are named in a proof's text, and 244 nothing (`tools/unused.txt`). Of these 244, 234 are in
    trusted files (116 in `Reference/Exec`, 52 in `Spec/Assumptions`, 30 in `Reference/Calldata`);
    they wait for the owner's approval to be removed. The other 10 are lemmas that docstrings cite
    as results (the codec law's independence, why `CountsAgree` is needed, the sharp bound of the
    planner, why call number 0, a rule that `STAGES.md` names) and two expressions of a worked
    example.
130. **The supported class tests the gates that the program holds** (my decision; register H11).
    `QuotientReadable` loses `inProgram`, which asked a simple selector of every gate polynomial
    after the first four; `CompilerOk` (`Gen/Plan/Compiler.lean`) tests, of the gates that the
    program holds as the generator picks them at the first plan, that each has a simple selector,
    uses proved instructions only, and that they have at most 256 constants; that every polynomial
    after the first four compiles alone (the planner estimates its gas); and the names only of
    the polynomials printed as Yul. These are the generator's own tests, so the class is now its
    acceptance on the 25 recorded circuits and the 53 generated keys (it left out three generated
    keys before). `gen_coverage` is still proved: the second plan picks the same native gates
    (`quotientProgram_up`).
131. **Region names are a type** (my decision; the second review's "strings where names are
    meant"). `RegionName` (trusted `Ir/Layout.lean`) is an inductive type: one constructor for
    each region of `MainMap.table`, in its order, with the Solidity constant or buffer where it
    starts; `ptr s` for the tables of point sets (`evalTab s`); the four regions that builders take
    by default when a block is checked alone (`adv`, `evals`, `ch`, `fEval`); and `ex s` for the
    names that examples and tests make up, which a text check keeps out of `Midfall/` but for
    `Examples/`. `toString` prints the old strings, so the check's messages and the hashes of the
    tests are unchanged. 245 files changed, most by a script that took from Lean's own
    elaboration every string literal whose expected type is `RegionName`; 40 by hand, where proofs
    took names apart as characters (`evalTab_ne`, `openingW_other`). Variables stay strings: they
    are Yul identifiers, printed into the contract.
132. **R6 is approved by the user** (2026-12-23: "Approve them").
   - The question named: `CertifiedText`, the supported class without the planner (with
     `Spec/Quotient.lean` and `Spec/Schedule.lean`), the docstring of `Spec/Shell.lean`, and
     `RegionName` as a type; 5 changed and 60 added trusted definitions (`reviews.md`, R6).
   - `tools/gates.py --accept-statements` wrote the fingerprints and the two files of the trusted
     definitions.
   - Not in it: removing the 234 unused declarations of the trusted files.

133. **The extraction track is reopened** (2026-12-23; the user: "work on aeneas, patching the rust verifier
    … so that we remove the generics/unsupported rust constructs, and use latest unreleased aeneas for
    extraction. The goal is to extract and then prove equivalence of extracted code with Reference lean4
    verifier"). It reverses the first part of decision 109; the function runs of 109 stay. The plan is
    `docs/EXTRACTION-PLAN.md`; `docs/AENEAS-PLAN.md` stays the record of the first attempt.
134. **The Rust is changed by patch files only, and the traits are flattened, not removed** (the user's
    answers, 2026-12-23). The patch files are applied to a copy at the pin; each is of a named kind
    (`EXTRACTION-PLAN.md` §4). Type parameters stay, so that the Lean dictionaries can be built from the
    Reference's mathematics and the equality holds for every group. Aeneas still refuses Charon's
    `--monomorphize` (its issue 1240, closed as not planned).
135. **The project moves to Lean 4.36.0** (the user's answer, 2026-12-23): Mathlib `v4.36.0` (`fc4f59e`), the
    commit that Aeneas pins, ArkLib and VCVio at their `v4.36.0` tags, the vendored Yul semantics bumped. A
    trusted file that must change for it is shown to the user before its fingerprint is written.
136. **The prototype: the whole verifier extracted, the permutation argument proved** (the user's answers,
    2026-12-23). Then the user decides whether to go on to `verify_same`. When the work is done it is merged
    into the parent branch, and pushed only after the user's yes.
137. **Tools and bugs** (my decision, for veto). Aeneas `nightly-2026.12.23-6aaefc2`, the head of `main` on
    that day, with Charon's pinned Rust `nightly-2026-11-25`; all under `formal/.toolchain/`. A tool bug on
    our path is avoided in the patch (kind K8) or in our own model, never by editing generated files. No report
    on Aeneas's public pages without the user's yes.
138. **The scripts take the Lean of `lean-toolchain`** (my decision, for veto). `tools/gates.py` and
    `tools/release.py` took the first `.toolchain/lean-*` they found; with 4.35.0 and 4.36.0 both there, that
    could be the old one. They now take the version that `lean-toolchain` names. On 4.36.0 the library builds
    with no error (86 warnings, all deprecations or unused names; those in trusted files are left as they
    are, so no trusted file changed). The full check: 64 pass, none fail, and the three on Nightfall's
    proofs are skipped in this worktree, which has no copy of that data; they run at the merge.
    On the rebase onto the review's 2a12e7b6, two of its new picks did the same and now take
    `lean-toolchain`'s version too: `lean_env` in `tools/gates.py` (which builds and runs everything) and
    the lookup of Lean's sources in `tools/names.py`.
139. **Charon's monomorphisation is tried and dropped** (my decision, for veto; confirms decision 134).
    `--monomorphize` cannot be combined with `--preset=aeneas` (Charon refuses the pair), Aeneas refuses a
    file made without the preset, and with the preset's tag forced onto a probe it makes slices and vectors
    axioms and stops on an internal error. The traits stay.
140. **The field's bound is named before the scheme's** (my decision, for veto; patch 03). Charon makes each
    associated type a type parameter, one per path, so `<F as PrimeField>::Repr` has two in a function with
    `F: WithSmallOrderMulGroup<3>` and `CS: PolynomialCommitmentScheme<F>`. A type is built with the first
    path in scope, and a call maps the callee's parameters through the callee's own bounds; Aeneas refused
    five calls ("the input arguments don't have the proper type"). With `F`'s bound first in the
    verifier's functions, and no bound in the declarations of `VerifierQuery` and `CommitmentReference`,
    both sides take the same path. Only the order and those two declarations change, not the bounds.
141. **The extracted entry takes owned columns** (my decision, for veto; patch 03). Aeneas takes no borrow
    inside a borrow, so `&[&[&[F]]]` and `&[&[C]]` become `&[Vec<Vec<F>>]` and `&[Vec<C>]` in the verifier's
    functions. `prepare` keeps the pinned signature for the other crates: it copies the columns and calls
    `prepare_owned`, which is the pinned body and where Charon starts. `parse_trace` and
    `verify_algebraic_constraints` always take the committed instances; the build without
    `committed-instances` passes none, as the pin does.
142. **What the translation leaves out** (my decision, for veto). Charon makes `crate::circuit`, `crate::dev`
    and every `Debug` impl opaque: the verifier reaches them only through trait bounds, and Aeneas refuses
    `Layouter::get_root` and the formatter's borrows. `Params::downsize_from_circuit`, the one provided method
    that drew the prover's `Circuit` trait in, moves to a trait of its own, `ParamsFromCircuit`, with an impl
    for every `Params` (patch 03); the one caller, in `aggregation`, imports it.
143. **The pairing traits are flattened into one trait of ours** (my decision, for veto; patch 05, kind K1). Aeneas
    `6aaefc2` stops on a fatal internal error at any trait whose associated type is bounded by the same trait with
    an equality, when the trait also has a method (`pairing::Engine` through `PairingCurveAffine`, and
    `group::prime::PrimeCurveAffine` and `PrimeCurve`); no Charon option avoids it. The KZG code is bounded instead
    by `KzgEngine` (the scalar field, G₁ as a `Group`, the prepared G₂ point and one pairing check), with an impl for
    every `MultiMillerLoop` that runs the real Miller loop, so callers and proofs are unchanged.
144. **Patch 04 and what it gives up** (my decision, for veto). The bound `H: TranscriptHash` moves from the traits
    `Hashable<H>` and `Sampleable<H>` to their methods: at the level of the trait, Aeneas made its own copy of `H`'s
    associated types and could not match them. Two error messages are dropped, their kinds kept (`assert_empty`;
    the Keccak reads of BLS12-381 points and scalars): kind K7 covers error texts as it covers panic texts.
145. **Three naming faults of the generated Lean, avoided in patch 03** (my decision, for veto; kind K8). Found
    by compiling the generated code against Aeneas's library: Aeneas reported no error, Lean did.
    - Aeneas names the field of each bound in a trait's structure after the bound's trait, so
      `PolynomialCommitmentScheme`'s own `Clone` and its `Commitment`'s `Clone` gave two fields `corecloneCloneInst`.
      The pinned bounds of `Commitment` are now the supertraits of one trait, `CommitmentBounds<F>`.
    - Aeneas writes a call to a free function as its module path (`transcript.read_n`); inside a function whose
      parameter is called `transcript`, Lean reads that as a field of the parameter. The plonk code calls it
      through `plonk::read_values`.
    - A provided method is translated with its trait even when unused: `Guard::batch_verify` needs
      `ExactSizeIterator::len` and `Iterator::zip` on generic iterators, which the library does not model. It moves,
      with its pinned body, to `GuardBatch`, as `downsize_from_circuit` moved to `ParamsFromCircuit` (decision 142).
146. **The permutation slice's statements** (my decision, for veto). Each theorem says that an extracted function
    is the Reference's under the relation `SameM` (`extraction/lean/Equivalence/Same.lean`): from related
    transcripts, both return related values, or Rust returns an `Err` where the Reference has `Fault.error`,
    or Rust panics where the Reference has `Fault.panic`, and Rust never diverges. This is
    `docs/AENEAS-PLAN.md` §4.1 made stronger: there, an error of the Reference was related to either kind of
    Rust failure. Two choices:
    - **A transcript read is a hypothesis.** Each theorem assumes that one read through the transcript and
      `Hashable` dictionaries it is given is the Reference's `tmRead`, for each type read, and proves the rest:
      how many reads, in what order, what is kept, and where it panics. The reason: Aeneas makes Rust's
      `io::Read` an empty structure when nothing translated calls its methods, so no dictionary written by hand
      can read bytes generically. The hypothesis is the interface to the transcript slice, which extracts
      `CircuitTranscript::read` and the `Hashable` impls (then `Read` gets its `read_exact`) and proves the
      hypothesis for them. Until then, the slice's theorems are conditional on it, and say so.
    - **The other dictionaries are universally quantified.** The field and commitment-scheme dictionaries are
      arguments the reading functions never use, so the theorems hold for every one of them.
147. **The hypotheses of `expressions`** (my decision, for veto). `permutation::expressions` computes field
    elements and reads no transcript, so its theorem (`extraction/lean/Equivalence/Expressions.lean`) relates a
    plain result: `SameV`, the same list or a panic in both. Three hypotheses, each stated in that file:
    - **`FieldAs`: the field dictionary computes `Fr p`.** The field is a parameter of the extracted code, a
      dictionary of methods (`ONE`, `DELTA`, `+`, `-`, `*` by value, by reference and in place, `square`,
      `pow_vartime`). The theorem assumes each method succeeds and gives, up to a relation `RF`, the element
      `Fr p` gives. This is what the dictionary of the real field must satisfy; proving it for `midnight-curves`'
      `Fq` is the field slice, out of this one's scope.
    - **`QueryIndexAs`: the query lookup is the Reference's.** `ConstraintSystem::get_any_query_index` is code of
      `plonk/circuit.rs`. It compares queries with the tuple `PartialEq`, which Aeneas leaves as an axiom
      (a declaration with no body). So the lookup is not proved here: the theorem assumes it finds the
      Reference's index, or fails where the Reference panics. Proving it needs a model of the tuple's `eq` (the
      `&&` of the two components); decision 149 does it. The lookup also names five `Debug::fmt`, which
      Aeneas leaves as axioms too, in the dictionaries it carries; it never calls them. They appear in
      `#print axioms expressions_same`; they declare functions, not facts, and the theorem holds whatever they
      compute. (This entry said at first that the panic message formats columns with them: it does not.)
    - **A size bound.** Rust's `Vec::push` fails when the vector is full and its `+` is checked; the Reference's
      `Array` and `Nat` do not overflow. The theorem assumes `2·#sets + 1 ≤ usize::MAX` (the output's length) and
      `#columns + cs_degree ≤ usize::MAX` (a chunk's end). No input that fits in memory comes near either.
148. **The extraction's gate** (my decision, for veto). `tools/gates.py` checks the extraction when the Aeneas
    library that `extraction/lean` requires is in `.toolchain`, and prints "extraction: SKIPPED" without it, so
    a checkout without the download still passes. The check builds the package and reads the axioms of the
    theorems listed in `extraction/lean/Checks.lean`: Lean's three, and for the theorems that reach the query
    lookup the five untranslated `Debug::fmt` of decisions 147 and 149, by name; any other name fails. Regenerating the Lean (the patches
    on a copy of the pin, then Charon and Aeneas, and a byte comparison with the files in `extraction/lean`)
    takes about four minutes (3 min 29 s on 2026-12-23) and needs the Rust nightly, so it runs only with `--regenerate`, not on every check.
149. **The query lookup, proved, with a model of the tuple's `==`** (my decision, for veto). The second slice
    is `ConstraintSystem::get_any_query_index` and the three lookups it dispatches to
    (`extraction/lean/Equivalence/Queries.lean`): it discharges the hypothesis `QueryIndexAs` of decision 147,
    and every later slice that finds a query (the lookup argument, the gates) calls it. Three choices:
    - **The tuple's `PartialEq::eq` and `ne` are models, not axioms.** `core`'s `tuple.rs` defines them as
      `self.0 == other.0 && self.1 == other.1` and `self.0 != other.0 || self.1 != other.1`; the models are
      that, with Rust's lazy `&&` and `||`. So `Extracted/FunsExternal.lean` is no longer the template as Aeneas
      wrote it but the template with two models, written by hand as `TypesExternal.lean` is, and
      `install.sh` no longer overwrites it. A model is trusted; these are one line each.
    - **The hypothesis is data.** The theorems assume that the query lists of Rust's constraint system are
      the Reference's, item by item (`RelQueries`), and nothing about behaviour. `queryIndexAs` turns that into
      `QueryIndexAs`; `expressions_same_of_queries` is `expressions_same` with `RelQueries` in its place.
    - **One loop lemma for the three lookups.** The generated loop bodies differ only in their types, but
      Lean will not identify them with one generic body (each has its own `match` helper), so the loop lemma
      takes the body through two of its behaviours (`LookupBody`), which each body has by `simp`.
    The five `Debug::fmt` stay axioms: they are named, never called, and a model of formatting would be
    trusted text with nothing to check it against.

150. **The expression evaluator and the trash argument, proved** (my decision, for veto). The third slice
    is `Expression::evaluate_field` (`plonk/circuit.rs` 914-947, patch 03's closure-free instance of
    `evaluate`) and the trash argument on top of it: its two reads and its identity
    (`extraction/lean/Equivalence/Evaluate.lean`, `Equivalence/Trash.lean`). The evaluator comes first
    because the gates, the trash argument and the lookup argument all call it. Four choices:
    - **One evaluator theorem for the three copies of the closures.** The Reference writes the verifier's
      closures three times (the gates' `verifierCallbacks`, `Trash.evalCallbacks`, the lookup argument's),
      identical but for their panic sites, which rule R4 of the port keeps per file. The theorem takes any
      record of that shape (`EvalShape`: errors left free), and each copy is shown to have it; the gates'
      and the trash argument's are, the lookup argument's will be with its slice.
    - **The expressions' relation reads only what the evaluation reads** (`RelExpr`): the tree, the
      constants, the query and challenge indices. A query's column, rotation and phase are left free, so
      the theorem holds for any of them; a slice that needs them tied (the gates' degrees, the verifying
      key) can define a stronger relation, which implies this one.
    - **`FieldAs` gains `zero`, `neg` and the by-value `sub`**, which the evaluator and the trash identity
      call. The hypothesis of `expressions_same` grows by three operations it does not use; `FieldAs` is
      what the real field's dictionary must satisfy, and the field slice will prove all of it.
    - **`Evaluated::queries` is left out**: it builds the opening of the trash commitment, a
      `VerifierQuery`, which belongs with the other openings to the multi-open slice.

151. **The gates, proved, against the Reference's gate step named by `rfl`** (my decision, for veto). The
    fourth slice is the first part of each proof's terms in `partially_evaluate_identities_verifier`: the
    loop over the gates and their polynomials (`plonk/mod.rs` 662-668 of the patched crate) and
    `first_simple_selector` (726-733), both from patch 03
    (`extraction/lean/Equivalence/Gates.lean`). It reuses the evaluator of decision 150. Three choices:
    - **The Reference's closure gets a name, checked by `rfl`.** The Reference's gate step is a closure
      inside `partiallyEvaluateIdentities`, which a theorem cannot name, and the trusted file is not to
      change. `Gates.lean` writes the function again with its closures as definitions (`refGateStep`,
      `refOneProof`, `refPartiallyEvaluateIdentities`) and proves the result equal to the Reference's by
      `rfl` (`partiallyEvaluateIdentities_eq`). Lean checks the copy, so it adds nothing to what is trusted.
      The later slices of the per-proof body (and the composition of all of them) state against
      `refOneProof`.
    - **The statement is the one the composition needs.** Rust pushes the gate terms onto the terms of the
      proofs before; the Reference folds them from nothing and appends. `gates_same` starts Rust's loop from
      any `out` related to `acc`, and gives `acc` followed by the Reference's `gateTerms`
      (`foldlM_refGateStep_append` turns one into the other).
    - **A bound on the number of terms**, as decision 147's: `out`'s length plus the number of polynomials
      is at most `usize::MAX`, for `Vec::push`.
    The relation on gates (`RelGate`) ties the polynomials (`RelExpr`) and the queried selectors, and leaves
    the name, the constraint names and the queried cells free: the verifier does not read them.
152. **The trusted definitions' fingerprints on Lean 4.36.0 are approved by the user** (2026-12-23:
    "Approve them").
    - **What changed.** After the rebase onto 2a12e7b6, 11 of the 1898 trusted constants have another
      fingerprint, though no trusted file changed: `Ir.ACode.sem`, `AccMsm.evalChecked`,
      `AccMsm.lookupFixedBase`, `accMapInsert.go`, `ConstraintSystem.hasSimpleSelectorCol`,
      `groupedAdd.go`, `parseTrace`, `ExternalCallRelation.respond`, `Spec.Text.isReserved`,
      `Spec.Text.lex` and `Spec.Text.wordTok`.
    - **Why.** Lean 4.36.0 elaborates the same source to other instances of `==`. On `String` and on
      `Word256` it comes from the linear order package (`Std.PreorderPackage.toBEq`), where 4.35.0 took
      the one of decidable equality; on `Option` the instance is renamed (`Option.instBEq` became
      `instBEqOption`) with the same body; in one membership test of a `Char` the proof of
      `LawfulBEq` is another term. Printed under both versions, with those instances written back to
      the old ones, the eleven definitions are the same text, and `a == b` with the new instance is
      proved equal to `a == b` with the old one on `String` and on `Word256` (by `beq_iff_eq`).
    - `tools/gates.py --write-definitions` wrote the fingerprints and `docs/TRUSTED-DEFINITIONS.md`
      (which also counts two more constants of Init, 336, behind the statements).
    - The question named the eleven definitions and the reason; the user approved them.

Decisions 153 to 161 answer the fourth critical review (2026-12-23; register H12 to H16, I1 to I10, A1, F14,
F39), and so do 162 to 165. The register says for each entry what is fixed and what is left.

153. **All points of the fourth review are to be addressed, and the changed trusted definitions are approved**
    (2026-12-23; decided by the user).
    - The user asked: "basically address all points of the review".
    - The user approved the changed trusted definitions and the new fingerprints, to be written when
      everything is in: "approved, re-accept the fingerprints once everything is in". They were written on
      2026-12-23. **For a part of the text this approval was given in advance:** `docs/reviews.md`, R7, says
      what the user had seen by then. The user can still veto.
    - Three definitions changed (`modexpSizes`, `modexpExpHigh`, `HonestPrecompiles`). New ones are
      `SentByContract`, the zero-safe verifier with its events (33 for the statements of decision 157) and
      the window for calls that may fail (decision 158). The eleven earlier statements read as before.

154. **The MODEXP model pads every read** (2026-12-23, my decision, for veto).
    - **What:** `modexpSizes` and `modexpExpHigh` complete a header or an exponent that the input cuts short
      with zero bytes, as EIP-198 says (register, H12).
    - **Why:** the alternative, to leave the model and only narrow the assumption (decision 155), would
      keep a false model of the EIP in a trusted file.
    - No generated text and no statement depends on the change, because the contract's frame is always
      192 bytes long.

155. **Honesty of the precompiles is asked only on inputs that the contract can send** (2026-12-23, my
    decision, for veto).
    - **What:** `HonestPrecompiles` has the condition `SentByContract`: MODEXP frames of 192 bytes with the
      lengths 32, 32, 32; 256 bytes for G1ADD; a positive multiple of 160 bytes for G1MSM; 768 bytes for the
      pairing.
    - **Why:** the hypothesis is weaker, so the theorems are stronger. It no longer depends on the fork: the
      length limit of EIP-7823 made it false of a chain without the Osaka rules (decision 93).
    - Only the shapes are fixed. The contents stay free, because soundness needs the precompiles to
      refuse bad points.

156. **`note` refuses every directional character** (2026-12-23, my decision, for veto).
    - **What:** a comment with one of U+202A to U+202E or U+2066 to U+2069 is replaced by the fixed text, as
      one with a line break is (register, F39).
    - **Why:** solc accepts these characters in matching pairs. A test for balance would add code for
      names that nobody needs.
    - The trusted reader is unchanged: it says what a text means if solc compiles it, not that solc does.

157. **Soundness without A1, against a verifier that does not divide** (2026-12-23, my decision, for veto; two
    new statements and two new trusted files).
    - **Why:** `SoundDespiteFailures` excludes A1, which any prover can reach (register, A1).
    - **What:** `SoundDespiteFailuresZeroSafe` compares the contract with a verifier that does not panic there:
      it multiplies the other factors where Rust divides. `CertifiedGeneratorZeroSafe` is the two-sided form.
      It came at almost no cost and says exactly what the contract does on a call in A1.
    - **It is not a second port.** The functions from the verdict down to the line are written once, with
      the line as a parameter (`chunkPartials`). At Rust's line every one is proved equal to the port
      (`Midfall/Proofs/ZeroSafe/Ties.lean`), so a reviewer compares two short definitions, `rustPartials` and
      `zeroSafePartials`.
    - **Rejected:** to give the port itself the parameter. The approved definitions of the Reference would
      have changed; now none did.
    - A2 and A3 are stated again on the zero-safe run: where Rust panics it has no pairing input, and its A3
      would exclude nothing.
    - The new statements imply the old ones for every generator, and the old ones stay.
    - **Not claimed:** that the zero-safe verifier is sound as a proof system.

158. **Memory safety where calls may fail is a statement of its own** (2026-12-23, my decision, for veto).
    - **What:** `MemorySafeDespiteFailures`, over `WindowUntouchedDespiteFailures` (register, H14).
    - **Why a twin** of `WindowUntouched` and not a parameter in it: the approved definition keeps its fingerprint.
    - **Its second half is weaker than one might ask.** It compares the possible ends of runs from two
      states that differ only in the window. It does not ask that the same calls fail in both. The stronger
      form would need a new existence theorem over the whole code type.

159. **The condition on loop heads is a part of `cstOk`** (2026-12-23, my decision, for veto).
    - **What:** the test of the printed trees also refuses a `leave`, `break` or `continue` in the `init` or
      `post` block of a `for`, for which the vendored semantics has no rule (register, H13).
    - **Why there,** although it is not about the text: that test already visits every loop of every assembly
      block, and coverage already goes through every builder with it. The alternative was a second test
      with its own coverage proof for each builder.

160. **`tools/gates.py` runs `tools/listings.py`** (2026-12-23, my decision, for veto). This reverses one point of
    decision 111, which kept it out so that a changed proof need not wait for the document.
    - **Why:** a listing that is no longer the code was noticed only by someone who thought of running the
      tool. The price is what decision 111 wanted to avoid: a change of quoted code has to correct the
      document in the same change.
    - The same change makes the gate list at its end what did not run, and `--strict` makes that a failure
      (register, I10).

161. **The types of the headline theorems are pinned in a trusted file, and the gates cover what they left
    out** (2026-12-23, my decision, for veto).
    - **`Midfall/Proofs/Headline.lean` is trusted and fingerprinted.** It has one line for each statement that
      says which theorem proves it, and the full types of `hypotheses_hold` and `gen_onlyTrees`. A gate
      fails if a statement has no line (register, I1).
    - **A second run of the kernel**, `tools/gates.py --recheck` with `tools/Recheck.lean`, for a declaration added with
      the kernel's check off (register, I3). It takes about 4.7 minutes and 3.6 GB, so it is off by default.
      It is a tool of our own because the toolchain's `leanchecker` ends in a segmentation fault on more
      than one module. It uses Lean's own kernel, so it is no independent checker.
    - **The constants of other packages are hashed**: those that the statements mention (451), one step deep. The
      manifest, the lakefiles and the toolchain file are fingerprinted, and fix the rest (register, I9).
    - Not decided here: who may run `--accept-statements`.

162. **`spillcheck` counts a statement that no run executed, unless it cannot matter** (2026-12-23, my decision,
    for veto; register, F14).
    - **What:** such a statement gives NOT CHECKED, unless its addresses are outside solc's part of memory for all
      values, or no call with the key examined can reach it. The second is decided by a run with the call
      unknown (`tools/spillcheck/reach.py`).
    - **Why:** the alternative, NOT CHECKED for every verifier with an unused arm, would have made the release
      tool refuse the pair that is deployed for Nightfall on the strength of code that its key cannot run.
    - **Consequence:** the answer is for one key. In the `ivc-decider` family, Nightfall's block size 8
      included, 7 statements of one arm are set aside, and the verdict says so.

163. **An unreadable, empty or missing recorded input is a failure of the corpus tests** (2026-12-23, my
    decision, for veto; register, I4 and I5).
    - The circuits and the files of calls that are expected are listed in `circuits.txt` and `calls.txt`. The
      recorded outputs are checked against `MANIFEST.md` by `tools/manifest.py`.
    - **Consequence:** a new circuit in a recorded folder has to be entered in the lists.

164. **Wrong comments in trusted files are corrected, and the fingerprints accepted a second time**
    (2026-12-24, my decision, for veto; register, H15 and H16).
    - The docstring of the reader (`Midfall/Spec/Text.lean`) named two kinds of text that solc refuses; it
      names the five known. Three comments of the vendored Yul model named files that do not exist, and one
      said "left-padded" of a value that is padded on the right.
    - **Why it was done although the files are trusted:** a reviewer reads these files, and a comment that is
      wrong there misleads the one reader the file is for. The cost is a fingerprint that changes with no
      change of meaning.
    - **How it is known that only comments changed:** the gate on trusted definitions hashes the type and the
      value of every definition behind the statements. It answered "the trusted files changed, no definition
      did", and the list of hashes is the same before and after.
    - **Under which approval:** the user's of 2026-12-23, "re-accept the fingerprints once everything is in"
      (`docs/reviews.md`, R7). The second acceptance was not shown first.
    - **The alternative,** leaving the vendored copy as it came, was rejected for these lines because they are
      Midfall's own notes on its fork (the "fork delta"), not upstream text; `litValue`'s docstring is
      upstream's and is corrected all the same.

165. **`release.py` records the compiler and refuses none** (2026-12-24, my decision, for veto; register, F14).
    - The record of a release has the SHA-256 of the solc binary, and says whether solc's own list of builds,
      if it lies beside the binary, has that hash.
    - **It is not a verdict.** Which versions of solc are acceptable depends on the chain and on the other
      contracts of a deployment, and the tool has no list of them. A binary that is not in the list is said in
      capitals in the record and does not change the answer.
    - **The alternative,** refusing every binary that is not an official build, would refuse a solc built from
      source or installed without the list, and would need the list to be trusted in turn.

166. **The security of the Reference verifier is a separate track with its own documents and
    decision list** (2026-12-24, my decision, for veto; new files only:
    [SECURITY-SPEC.md](SECURITY-SPEC.md), [SECURITY-PLAN.md](SECURITY-PLAN.md),
    `formal/security/`).
    - **Why:** you asked for a specification and plan to verify the Reference verifier as a proof
      system (refinement, verifier-side completeness, knowledge soundness, accumulator). Nothing
      in this plan covers that: every theorem here relates the contract to the Reference verifier.
    - **What:** the track's own decisions are numbered `S1` onward in SECURITY-PLAN.md §3, so that
      this list keeps its numbering. Your answers of 2026-12-24 are in SECURITY-SPEC.md §2.1.
    - **Consequence:** nothing under `Midfall/`, `test/`, `tools/` or `proofs/` changes. The
      register entry A1's "Not proved" line and the exclusions A1 to A3 are addressed by that
      track (its T3, T5, T7).

## 4. Who does what

| Work | Model |
| --- | --- |
| Statement file, engine design, the first lemma of each kind, loop and interpreter invariants, the layout argument in coverage, review of every milestone | Fable 5.2 |
| Reading Rust, inventories, porting templates and choice functions to Lean, the audit of the Reference verifier, repeating an established lemma pattern, test harnesses | Opus 5.6 |
| Approving any change to the statement file; exporting Nightfall inputs; decisions | you |

## 5. Structure of the code and the proofs

A sketch, to be corrected by the prototype. It is designed for four properties: a reviewer can
audit it by reading a few files; nothing is proved twice; every technique is a standard one; the
whole is small.

Yardsticks, measured on 2026-12-21: the Rust generator is about 19,000 lines without tests and
its templates 3,700; `formal/baseline` is 544,000 lines of Lean. The budget here is about 34,000
new lines (§5.9).

### 5.1 Design rules

1. **One of each.** One code type, one check, one soundness theorem, one invariant, one frame
   clause (`MemKeep`), one layout, one printer. A second definition of any of these is a
   defect.
2. **Data before code.** Every piece of the contract is a value of the annotated code type,
   produced by a builder from a plan record. It gets no emitter of its own and no lowering
   lemma of its own (§5.6).
3. **Derived, not written.** What a piece of code reads and writes is computed by the check.
   Its meaning is computed by one recursive function (`semL`).
4. **Definitions and proofs live apart.** Everything a person must read is outside `Proofs/`.
   Nothing under `Proofs/` needs reading: Lean checks it.
5. **Imports go one way** (§5.3), enforced by a script. The generator imports no proof. The
   Reference verifier imports no Yul. The algebra proofs import no Yul.
6. **Statements are definitions.** Each headline statement is a `Prop` defined in
   `Statements.lean`, and proved elsewhere. The statement file contains no proof and its hash is
   pinned.
7. **Size limits**, reported by CI: a file at most 500 lines; a proof at most 100 lines, after
   which it is split into named lemmas. Going over is a signal to refactor.

### 5.2 File tree

```
formal/
  Midfall.lean                    root: imports everything, prints the axioms of the theorems
  Midfall/
    Statements.lean               READ   the statements as Props; two compositions proved
    Spec/                         READ   what the statements mention
      Input.lean                           GenInput, the layout mode, Decodes
      Shell.lean                           model of the Solidity outside `assembly` (trusted);
                                           Artifacts, Call, Linked, Contract.Accepts
      Verdict.lean                         Meaning.run, Meaning.Accepts
      Precompiles.lean                     HonestPrecompiles
      Setting.lean                         the abstract objects and the six assumptions, bundled
      Exclusions.lean                      the three excluded events
      Supported.lean                       the supported class
      Assumptions/                         Eip2537.Holds, G1CodecLaws, and their support
    Reference/                    READ   the audited port of the Rust verifier
    Ir/                           the IR: no proofs, no field arithmetic
      Layout.lean                          regions, slots, stores, the meaningful-slot map
      Expr.lean                            annotated expressions, their value, their Yul
      Code.lean                            the code type, erasure, call-site numbering
      Sem.lean                             the meaning, a total function on a store
      Check.lean                           the static state, the check; Lint.lean (unproved)
      Names.lean                           indexed names (`x4_pow_3`), injective in the index
      Deco.lean  Cst.lean                  printing decorations; the decorated Yul tree, `toAst`
      PCode.lean                           the code type with decorations; `toACode`
      Blocks/                              one file per family: how it builds its decorated value
        VkLoad  Accumulator  Transcript  Lagrange  Quotient  Linearization  Opening  Final
      Helpers.lean                         the Yul helper functions, as code values
      Qvm/Instr.lean  Qvm/Interp.lean      instruction type, encoding, the interpreter's code
    Gen/                          the generator: runs, no proofs
      Input.lean                           GenInput, readers
      Plan/                                choice functions, ported from Rust line by line
        Protocol  ProofLayout  Quotient  QvmCompile  Opening  MemLayout  VkPayload
      ToCst.lean  Print.lean               `PCode.toCst`; the one printer, on `Cst`
      Main.lean                            gen
    Proofs/                       CHECKED BY LEAN, not read
      Yul/                                 the run judgement, expression lemmas, the two worlds,
                                           byte-level memory and word lemmas
      Lowering/
        Inv.lean                           what ties a run to the check's state and the meaning
        Stmt  Loop  Call  Precompile       soundness, one constructor group per file
        Sound.lean                         the soundness theorem and its two corollaries
        Block.lean  Sites.lean             a whole block with its helper definitions; "returns
                                           `w` iff a run returns `w`", "rejects iff a run reverts"
        Window.lean                        memory outside the window is untouched
        MayFail.lean                       the ghost cell; failure monotonicity for checked code
        Qvm.lean                           the hand-proved blocks (the interpreter's loops)
        Shell.lean  Main.lean              the dispatcher as checked code; `lowering`
      Text/Link.lean                       the printed tree erases to the code's Yul
      Coverage/
        Mono.lean                          the check is monotone
        Triples.lean  Frame.lean           acceptance triples, the loop rule, the frame lemma
        Attr.lean                          the simp attribute `st_simp` for static states
        Cursor.lean                        the cursor-loop rule, with a flag state
        Ext.lean                           a larger helper table keeps every acceptance
        Seq.lean  Flags.lean               sequencing with posts as functions; flag-free code
                                           keeps a clean state clean
        Helpers.lean                       each helper's call instance erases to its table entry
        Blocks/<Family>.lean               per builder: its triple, its erasure, `noFlag`, sites
        Layout.lean  Main.lean             layout fixpoints; `coverage`
      Algebra/
        Rules.lean                         loop rules for the meaning; sequencing; variable lists
        Word/ModR.lean                     words as numbers modulo `r`
        Word/Modexp.lean                   the honest precompile's answer as a field inverse
        Meaning/<Family>.lean              the meaning of each family in closed form
        Typed.lean                READ   the contract's algorithm on field values (optional)
        Agree/<Stage>.lean                 the closed forms give the Reference's verdict
        Garbage.lean  Main.lean            bad encodings reject; `sound`, `complete`
      Main.lean                            certified_generator, failure_monotone
  test/                           block execution, replay, footprint, byte identity
  tools/spillcheck/               Python: the deployment gate for the pinned layout (F14)
  tools/fixture-export/           Rust, outside proofs/solidity-verifier
  corpus/                         inputs, expected .sol files, calls, replay tables
```

What a reviewer reads to trust the result:

| File | Why | Budget |
| --- | --- | --- |
| `Statements.lean` | The claims | 150 lines |
| `Spec/` | Every definition a claim mentions | 800 lines |
| `Reference/`, definitions only | The Rust verifier as Lean functions | what the port has today |
| The axiom printout of `Midfall.lean` | Nothing beyond the standard three axioms | 5 lines |

Everything else is either checked by Lean (`Proofs/`), or its errors show up as a failed build,
a failed byte comparison, or a generator that refuses an input (`Ir/`, `Gen/`).

### 5.3 Import layers

Each layer imports only layers above it.

```
 1  vendored Yul semantics                    mathlib, ArkLib interface
 2  Ir          (words, layout, blocks)       Reference   (field, group, transcript)
 3  Gen         (plan, printer, gen)
 4  Spec, Statements                          (import both columns of 1 to 3)
 5  Proofs/Yul
 6  Proofs/Lowering    (the only Yul)         Proofs/Algebra    (no Yul; imports Ir only)
 7  Proofs/Coverage    (imports Lowering)
 8  Proofs/Main, Examples                     (where the three meet)
```

- **As built (2026-12-21):** `Proofs/Coverage` imports `Proofs/Lowering`, because the proof
  that the check is monotone uses the orders defined with the soundness theorem. An earlier
  version of this section had the two independent. `Proofs/Algebra` imports `Ir` only, with
  one exception: `Algebra/Word/Modexp.lean` imports `Spec` for the precompile model, and
  `Proofs/Yul/Bytes.lean` for three lemmas about the bytes of a word (no execution in them).
- `Ir` and `Gen` need no field arithmetic and no proof library, so the generator builds in
  minutes and can run without mathlib.
- `Proofs/Algebra` imports neither `Proofs/Lowering` nor `Proofs/Coverage`, and neither
  imports it. They meet only in `Proofs/Main` and in the examples, so the algebra can be
  worked on apart from the other two.

### 5.4 What the generator calls

Names in the first column are those of the tree, as far as they are names.

```
gen                                     Gen/Generator
├─ Plan.build                           Gen/Plan            ported choices; decide text, not truth
│  ├─ protocol facts                      counts, rotations, query lists
│  ├─ proof layout                        calldata offsets
│  ├─ quotient plan                       which gates are native, which bytecode
│  │  └─ the compiler                     identities to instructions to bytes (SPEC.md §7.4)
│  ├─ opening schedule                    point sets, final MSM terms
│  ├─ memory layout                       regions; both fixpoints; the Lagrange table
│  └─ key payload                         bytes of the verifying-key contract
├─ the builders                         Ir/Blocks           plan records to decorated code (PCode)
├─ checkL                               Ir/Check            the check; gen fails if it refuses
├─ toCstL, Shell.wrap                   Gen/ToCst, Spec     decorated code to syntax tree
└─ the printer                          Gen/Print           syntax tree to text
```

Four functions have the same spine, which is what keeps the proofs aligned:

| Function | Is | Shape |
| --- | --- | --- |
| `emitL` | the Yul | concatenation of the erasures of the statements |
| `semL` | the meaning on words | composition of the statements' meanings |
| the typed program (`stagesOf`, `Program.Tacc`) | the algorithm on field elements and points | a chain of six stages and a verdict (`STAGES.md`) |
| `verifyMsgs` | the Rust verifier | `prepare`, then the pairing check |

### 5.5 What proves what

The structure as built (2026-12-22). Names are those of the tree. The short version is in
`ARCHITECTURE.md`; the two large parts have their own documents, `STAGES.md` and `COVERAGE.md`.

```
certified_generator                                  Statements.certifiedGenerator_of   [proved]
├─ lowering                                          Proofs/Lowering
│  ├─ gen facts            unfold gen once: the code is the plan's, checkL accepted it,
│  │                       the text is the print of the shell around its erasure
│  ├─ entry                the shell model and Linked give the invariant at the first statement
│  ├─ holds_block_any      accepted code, run as a Yul block from a state that satisfies the
│  │  │                    invariant, ends as semL says: every run, and one exists     [once]
│  │  ├─ step_block          a block hoists its helper definitions                      [once]
│  │  └─ sound, soundL       induction on the code, one case per construct              [once]
│  │     ├─ expressions        Proofs/Yul/Expr, Bytes, Memory
│  │     ├─ statements         Proofs/Lowering/Stmt
│  │     ├─ loops              Proofs/Lowering/Loop
│  │     ├─ helper and precompile calls   Proofs/Lowering/Call, Precompile
│  │     └─ read-only region, switch, key load   Proofs/Lowering/Rom
│  └─ block_returns_iff, block_rejects_iff   the two readings of a block's end
├─ algebra                                           Proofs/Algebra, Main
│  ├─ meaning lemmas       per builder: semL of its code is a named function on words
│  │  │                    Algebra/Meaning/*, with the rules of Algebra/Rules (forIter, sequencing)
│  │  └─ interpreter         block_sem: the block computes Qvm.run of the program
│  ├─ compiler             Qvm.run of the compiled program is the reference's grouped sum of
│  │                       identities, pass by pass (SPEC.md §7.4)
│  ├─ Part1                words against the typed program, one theorem Refines for each section;
│  │  └─ Garbage             calldata that encodes nothing is rejected
│  └─ Part2                the typed program against the Rust verifier, stage by stage; here the
│                          exclusions are used (Algebra/Stages/*, STAGES.md)
└─ (the hypotheses: gen = ok, Linked, dummy queries off, RustConstants, Decodes, G1CodecLaws,
   HonestPrecompiles, Eip2537.Holds, not Excluded)

failure_monotone                                     Proofs/Lowering/MayFail
├─ holds_mayFail           the same soundness theorem in the world where each call may fail
├─ the ghost cell          a failed flag call sets it; ret needs a clean state         [once]
└─ failure_monotone_of_check   for any accepted code, no per-block proof

memory_safe                                          Proofs/Lowering/Window
└─ memorySafe_of           from MainChecked: the check accepted from an entry state that knows
                           nothing in the window, and no region meets the window

printed_text                                         Proofs/Text
└─ printed_of_textOk       what the printer writes, the reader reads back, if textOk holds;
                           gen tests textOk, and coverage proves the test never fails

coverage                                             Proofs/Coverage, Main
├─ every check in Plan.build passes on a supported input
├─ both layout fixpoints converge
└─ checkL accepts the plan's code
   ├─ check_mono           the check is monotone in what the static state knows       [once]
   ├─ acceptance triples   Acc S code T, one per builder: Coverage/Blocks/*
   │  ├─ rules               Acc.cons, Acc1.forN, Acc1.forCursor, Acc.ext, Frame      [once]
   │  └─ interpreter         block_ok, for every program Qvm.wf accepts
   └─ the compiler emits programs Qvm.wf accepts
```

Proofs compose in six ways and no others:

| What composes | The one rule | Where |
| --- | --- | --- |
| Statements, one after another, within and across blocks | the list case of soundness (`soundL`); `Acc.cons` for acceptance; `semL_append` for meanings | `Lowering/Sound`, `Coverage/Triples`, `Algebra/Rules` |
| Iterations of a loop | the `forN` case of soundness; `Acc1.forN` and `Acc1.forCursor` with states indexed by the iteration; `forIter_inv` for meanings | `Lowering/Loop`, `Coverage/Triples`, `Coverage/Cursor`, `Algebra/Rules` |
| A call to a Yul helper | the helper table `Fns`: the call site carries the body annotated for it | `Lowering/Call`, `Coverage/Helpers` |
| A precompile call site | the two call constructs, in three worlds | `Lowering/Precompile`, `Lowering/MayFail` |
| Code and what surrounds it | `MemKeep` in soundness; `Frame` for acceptance | `Lowering/Inv`, `Coverage/Frame` |
| Layers and stages | transitivity of `↔`, composition of functions | `Statements`, the `Main` files |

### 5.6 Constructs: one soundness case per construct, not one proof per block

The inventory has 32 block kinds. Proving each by hand is how the ZKsync proof reached 41 proof
lines per line of code. Every block is built from a few constructs, so the constructs are
proved and the blocks are values. ADR 0007 and the prototype logs call the constructs
"kernels".

| Construct | Its soundness case proves | Covers |
| --- | --- | --- |
| expressions | a pure expression evaluates to its value on words; a load reads a meaningful slot | every expression |
| `letE`, `assign`, `store`, `copyCd`, `copyM`, `ifNZ`, `block`, `revert0`, `ret`, `leave` | the statement moves the invariant from the check's entry state to its exit state | every straight-line part |
| `forN` | a loop with a known count, from the check of each iteration | every counted loop |
| `call` | a helper call, from the helper's body annotated for the call site | squeezes, absorbs, inversions, the curve helpers |
| `callRevert`, `callFlag` | the `staticcall` pattern with its failure test and length test | all 18 call sites of the deployed contract |
| `rom`, `ext`, `switch`, `codeCopy` | reads of the read-only region carry their value; a switch on a known value runs one arm; the key load defines the region | the key check and load, the quotient interpreter |

What is left to a family, now for every family including the interpreter:

| Part | What it is | Serves |
| --- | --- | --- |
| The builder | plan record to decorated code; printed text compared with the deployed contract | `gen`, byte identity |
| The acceptance triple | the check accepts the builder's code for every plan | `coverage` |
| The meaning lemma | `semL` of the builder's code is a named function on words | `algebra` |

No family has a lowering proof. For the deployed instance alone, not even the acceptance
triple is needed: the check is run on the concrete code (milestone M3).

How the address problem is kept out of the proofs: addresses and loop bounds are known when the
generator runs, data is not. The generator computes every address, and the check confirms that
each store lands on the slot its annotation names. Soundness is proved for code that passes
the check. That the check passes for every supported key is a fact about the layout and the
builders, proved in coverage.

History. This refines ADR 0001, which says one lemma per block family; you approved it on
2026-12-21 (ADR 0007). After prototype round 3 the separate theorems `Word`, `Straight`,
`Loop` and `Helpers` became the constructors of one annotated code type with one check and one
soundness theorem. `Call` joined in round 4. The interpreter, first planned as a block proved
by hand and entered through a table, became checked code with milestone M2 (decisions 47 and
51), and the table was deleted.

### 5.7 Standard techniques, one per need

| Need | Technique | Known from |
| --- | --- | --- |
| Reasoning about code | A static check run by the generator and proved sound once | Vale; CompCert's validators; typed assembly |
| Memory | An abstraction relation, with frames given as footprint sets | data refinement; dynamic frames, as in Dafny |
| Reused memory | A liveness check over a straight-line program | compiler dataflow analysis |
| Arithmetic | Proof by reflection over an expression type | fiat-crypto; `ring` |
| Loops | An invariant indexed by the iteration; the meaning is a fold | Hoare logic; Rupicola |
| Addresses | Split what is known at generation from what is known at run time | partial evaluation |
| "If and only if" | A run exists, and the semantics is deterministic | CompCert |
| Generator | `gen = ok` as hypothesis, checks inside, coverage outside | fiat-crypto; CompCert's validators |
| Algebra | Refinement through one intermediate program | seL4; the ZKsync proof |
| Interpreter | Its program is known at generation, so its loop is checked like any loop: partial evaluation of the check | the first Futamura projection |
| Compiler to the interpreter | Small passes over a normal form, one theorem each | CompCert, CakeML, fiat-crypto |
| Confidence before proof | Printed text compared with the deployed contract; blocks run in the vendored interpreter; differential tests against the Rust generator | compiler testing |

Deliberately not used: separation logic, a custom proof language, per-key computation in proofs,
SAT or SMT certificates, generated proof text.

### 5.8 What changing one thing costs

| Change | Files touched |
| --- | --- |
| A template's text changes at a re-pin | the family's IR builder; no lowering proof; its `Refine` stage lemma if the order of operations changed |
| A new straight-line block or counted loop | its IR builder; a line in the typed program; its stage lemmas |
| A new interpreter instruction | `Ir/Qvm/Instr`, its arm in the builder, one acceptance lemma, one meaning lemma, one case in the compiler |
| A new exclusion | `Spec/Exclusions`, `Statements` (your approval), one stage of `Agree` |
| The memory layout moves | `Gen/Plan/MemLayout`; coverage re-checks; no lowering proof |

### 5.9 Size budget

My estimates, to be replaced by measurements after milestone M1.

| Part | Lines | Source |
| --- | --- | --- |
| `Statements`, `Spec` | 1,000 | new; shell adapted |
| `Ir`, with family builders and helpers | 4,100 | new. Measured core: 1,700. Family builders and helpers: 2,500, from the generator inventory |
| `Gen/Plan` | 9,500 | port of the part of the Rust generator that the v1 profile uses: about 16,700 Rust lines (`generator-inventory.md` §14) |
| `Gen` syntax tree and printer | 600 | new; five number printers and the include whitespace must be reproduced |
| Parser and round-trip theorem | 1,500 | new; see the note below |
| `Proofs/Engine`, `Mem` | 2,500 | reused and trimmed; the prototype's copy is about 2,200 so far |
| `Proofs/Lowering` and `Proofs/Yul`: soundness, calls, may-fail world, flag check | 5,200 | measured in the main tree: 3,325 and 1,872. The code type and check are in `Ir` (1,634 so far) |
| The quotient interpreter: builder, acceptance, meaning | 6,000 | my estimate. The prototype has 4,564 lines in its interpreter directories (measured 2026-12-22, with its third round still running); native arm bodies are not in it |
| The quotient compiler, deployed set | 9,100 | `quotient-compiler-inventory.md` §10: 3,400 definitions and 5,700 proof, before documentation |
| `Proofs/Algebra` | 8,000 | new |
| `Proofs/Coverage`: check monotone, triples, loop rule, frame lemma | 2,700 | measured in the main tree: 2,734 |
| `Proofs/Coverage`: one triple per loop shape, layout fixpoints | 3,000 to 3,500 | Measured with the cursor-loop rule and automated slot sets (SPEC.md §5.8): about 100 lines per loop with its hypotheses, against 206 and 231 before. About 20 distinct loop shapes among about 40 loops (my count from the inventory's block list): one G1 read loop serves advice, lookup, permutation, trash and quotient commitments. Plus 1,000 for the layout |
| **New in total** | **about 40,500 to 42,000** | |
| `Reference` | 22,400 | reused; measured 2026-12-21 after the documentation pass and decision 45 (37 files) |
| `Spec` assumptions and precompile byte model | 4,400 | reused; measured after the copy (6 files) |

**After milestone M1 (2026-12-21).** Measured on the slice: 9 to 15 proof lines per printed Yul
line for a block, about 50 lines of composition per segment, and 880 lines of shared library
that the estimates above did not have (flags, helper-table extension, sequencing, block-level
lowering, words modulo `r`). The total stays at about 42,000 new lines:

- the deployed verifier has 2,304 lines of code in about 30 segments and 16 helpers, but only
  1,141 distinct line shapes once numbers are abstracted, and a second call of a helper or
  a longer unrolled block costs nothing more;
- about 850 of those lines are the quotient interpreter and the key-dependent code around
  it, which go through the same check (since milestone M2);
- so the block proofs come to about 650 shapes at 13 lines, 8,500 lines, plus 1,500 of
  composition, against 11,000 to 11,500 budgeted for the two rows above.

A linear reading of the slice (16 lines per Yul line over 3,500 lines) gives 55,000; it
counts every repetition as new work and is not the estimate.

For comparison: 544,000 lines in `formal/baseline`; 70,000 lines for one key in the ZKsync proof.

One saving is open. ADR 0003 ties the text to the syntax tree by a round-trip theorem, which needs
a parser written and proved in Lean. The alternative is a test: print, let solc parse the text,
and compare solc's tree with ours on every corpus item. It is about a tenth of the code and it
checks against the real parser, but it is a check per output and not a theorem. The budget keeps
the theorem; say if you prefer the test.

## 6. Phases

Sizes are my judgement (S, M, L, XL) and are replaced by measurements after milestone M1.

Every phase has three exit checks that are not repeated below:

- **Documented.** Everything added meets the documentation standard of SPEC.md §13.4: module
  docstrings with the six headings, a docstring on every declaration, a plain-words reading and a
  hypothesis-by-hypothesis explanation for every theorem, a strategy comment on every proof.
- **Findings logged.** What the phase found is in the bug register.
- **No silent weakening.** Any change to a statement went through your approval.

### Phase 0. Prototype (before anything else)

- **Goal:** test the layering in SPEC.md on a toy before committing to it.
- **Deliverables:** a self-contained Lean package under `formal/prototype` with one arithmetic
  block, one block that can revert, one constant-bound loop, sequencing with an overwritten slot,
  a toy `gen` with its lowering and coverage theorems, and a printer; then the `Straight` and
  `Loop` kernels (round 1, done); a precompile call block with the may-fail rule of SPEC.md §3.3
  (round 2, `formal/prototype-call`); one annotated code type covering the constructs of the
  deployed contract, run on a real excerpt of it (round 3, `formal/prototype-code`); precompile
  calls, hashing and the failure check in that type, on the contract's tail (round 4a,
  `formal/prototype-merge`); acceptance and meaning for every loop count (round 4b,
  `formal/prototype-param`).
- **Exit:** builds with no `sorry` and no extra axioms; documented to the standard of SPEC.md
  §13.4, which also tests how much the standard costs; reviewed critically (are the statements
  the intended ones, are they non-vacuous, do the comments match what is proved); a written list
  of what was awkward; SPEC.md and this plan revised.
- **Size:** S.

### Phase 1. Scaffold and gates

- **Done 2026-12-21:** the Lake project under `formal/` with the pinned toolchain, building
  against local copies of the prebuilt libraries; the port copied into `Midfall/Reference` and
  `Midfall/Spec`; the conformance runner and its two bundles. The rest of this phase is open.
- **Blocked here, 2026-12-21: the Rust outputs at the pin.** Byte identity needs the two `.sol`
  files the Rust generator prints at the pin for each corpus item. This machine has no Rust
  toolchain (the crate asks for 1.90.0). The five dumps tracked under
  `proofs/solidity-verifier/target/` date from 2026-05-21 and 22; the templates and the
  generator changed in at least ten commits since, so they are not outputs of the pin. Until
  the outputs exist, a ported block is compared with the templates by reading, not by a test.
  Either a toolchain is installed here (a download, so it needs your yes), or the exporter is
  run elsewhere and its outputs are added to `formal/corpus`.
- **Deliverables:**
  - Lake project under `formal/` with the pinned toolchain and the file tree of §5.2, with the
    import-layer script of §5.3 and the size report of §5.1 in CI.
  - CI on the long-lived branch: build every file; fail on `sorry` and on any axiom outside the
    allowed list; fail if the statement file's hash changes without an approval marker; fail on
    `native_decide` under the generic theorems; report proof lines per emitted line.
  - Documentation gates: `linter.missingDocs` on with warnings as errors; a script that fails when
    a file lacks its module docstring or a required heading; the API documentation built as HTML.
  - Fixture exporter (Rust, outside the generator crate): for one fixture it writes the generator
    input, the two rendered `.sol` files, accepting calls and mutated rejecting calls, and for
    each call the precompile and Keccak answers recorded in revm (the replay tables).
  - Test harnesses of SPEC.md §13.5: block execution in the Yul interpreter, replay, static
    footprint, mutation.
  - Corpus v1 without Nightfall: `poseidon`, `rsa_signature`, `sha_preimage`, `hybrid_mt` (no
    accumulator), one point-and-scalar key and one point-pair key from `src/test.rs`.
  - Byte-identity harness: compares whole files, and compares one block's text as a substring of
    the Rust output so blocks can be checked before the whole generator exists.
- **Exit:** CI green on an empty project; the exporter round-trips one fixture through Lean's
  reader; the harness fails as expected on a one-byte change.
- **Depends on:** Phase 0. **Size:** M.

### Phase 2. Reference verifier audit (parallel with Phase 3)

- **Done 2026-12-21:** the port is copied in, with an inventory (`reference-port-inventory.md`);
  the verdict is stated and compiled: the proof part for every hash
  (`Midfall/Reference/Verdict.lean`), the accumulator part for both encodings
  (`Midfall/Reference/AccumulatorVerdict.lean`) and the two together
  (`Midfall/Reference/Accepts.lean`). The three exclusions are defined and compiled
  (`Midfall/Spec/Exclusions.lean`), with their directions proved up to the schedule facts.
- **Found so far in the port** (inventory §11): the fixed-base table is wrong at `-G`; the
  point-pair layout and the batching scalar follow older templates; the read schedule is assumed
  where a docstring says proved.
- **Review table, first pass done 2026-12-21** (`port-audit.md`, 12 findings). Apart from the
  dummy-query switch (decision 22), the port does what Rust does wherever it was compared,
  including the order of every read, absorb, squeeze and check. The second pass covered
  `repack`, the exclusions' definitions and the rest of the constraint-system code, and found
  that the verdict did not fix the number of public inputs (decision 29).
- **Corrections to the port, done 2026-12-21** (verified: build from deleted outputs, 3,875
  jobs, 51 s; headline axioms unchanged; both conformance replays agree; decision 41):
  - the dummy-query switch is one Boolean, `VerifierEnv.dummyQueries` (audit F1);
  - `scatterIndexed` keeps the default where Rust does, instead of faulting (F7);
  - the four silent fallbacks are the panics Rust has (F11);
  - deleted, about 1,500 lines, none used by the verdict: the older repacker, the `0x240` batch
    frame, the stale point-pair layout, the contract-side accumulator models and the
    fixed-base table that was wrong at `-G` (G4, G5). The verdict already used the right
    table, `selfVkFixedBases`;
  - stale citations and docstrings (F12, G5). Three stale citations outside the audit's list
    remained and were removed by the header pass below.
  - **Documentation pass, done 2026-12-21.** A strategy comment on each of the 203 proofs over
    8 lines, step markers on every proof over 40, about 350 docstrings; warnings from 200 to
    22 (17 are import notices, 2 are exponent notices, 3 are unused arguments of ported
    definitions). No statement changed: the coordinator compiled the originals apart and
    compared all 3,987 user-facing declarations by kind, type and, for definitions, value;
    all are identical up to bound-variable names.
  - **Removed 2026-12-21** (decision 45): `Theory/Relation.lean`, `Theory/Degrees.lean`,
    `Exec/Poly.lean`.
  - **Header pass, done 2026-12-21.** All 50 files of `Reference` and `Spec` open with the
    six-heading module docstring; `Reference/README.md` gives the map and the reading
    order. No declaration changed (5,182 compared). The 122 known-answer checks now fail
    the build when false (`#guard`); before, they only printed. What the pass found false
    is in `port-audit.md`, last entry.
- **Deliverables:**
  - The port re-synced to the pin. Since its fork point `proofs/src` changed in comments and
    imports only; citations into the generator and templates are stale.
  - The Reference verdict as in SPEC.md §2.3: the Rust entry point on native proof bytes, and the
    calldata as the conversion of that proof. The message form is a proved corollary for every
    hash (`acceptsProof_iff`, done 2026-12-21).
  - The accumulator part of the verdict for both encodings. Rust's `Accumulator::check` is
    already ported (`KzgAcc.check`); what is missing is reading the accumulator from the public
    inputs, and the fixed bases. (The port's `batchedCheck` modelled an older contract's
    batching; deleted 2026-12-21.)
  - The many-pair MSM lemma from the existing clauses of `Eip2537.Holds`; the two layout
    hypotheses of `calldata_roundtrip` for the new proof layout.
  - Documentation to the standard: 436 missing docstrings, 46 files without a module docstring,
    namespaces renamed to match module paths, stale headers and two wrong Rust citations fixed
    (inventory §10, §11).
  - A decision, for your approval, on identity points in the point-pair layout (register A4).
  - Already present and only re-checked: truncated challenges, rejection of trailing bytes.
  - Fixtures moved out of definition files; the remaining `sorry` in `Common/Codec` closed or cut.
  - Conformance runner: accept and reject vectors from the exporter, compared with the Rust result
    and with exported intermediate values.
  - A review table: one row per Rust function, with the Lean definition and the reviewer's check
    (first pass done, see above).
- **Exit:** conformance passes on the whole corpus; review table complete; `Reference.verify` fixed
  in the statement file.
- **Size:** M.

### Phase 3. Foundations

Started 2026-12-21 (decision 28). The design is SPEC.md §5; the sources are prototype rounds 4a
and 4b, which are two separate trees and are merged here.

**Status, 2026-12-21.** The merge is in the main tree and verified (SPEC.md §18.6): `Ir`,
`Proofs/Yul`, `Proofs/Lowering`, `Proofs/Coverage` with the frame lemma, `Proofs/Algebra/Rules`,
and the regression examples. Still open in this phase:

- the helpers' triples and meanings (their code values are in `Ir/Helpers.lean`);
- the word-to-field bridge, the precompile model, a parser for the printed fragment;
- strategy comments on about 110 ported proofs.

**Closed 2026-12-21** (verified: build from deleted outputs, 3,878 jobs, 52 s; no warning in
`Ir`, `Proofs`, `Examples`):

- the cursor-loop rule, the slot-set automation (`slots`) and the helper step
  (`Proofs/Coverage/Cursor.lean`, `Proofs/Lowering/Block.lean`; SPEC.md §5.8, §12.1). A loop's
  acceptance triple dropped from about 135 lines to 75 and 82;
- `memory_safe` reduced to five facts about the generator's output (`MainChecked`,
  `memorySafe_of`); the guard as checked code (`Examples/Guard.lean`);
- the syntax tree, the one printer and the proof that the printed tree erases to the code's
  Yul (decision 42; 3,887 jobs). `midfall-text-test` reproduces nine pieces of the deployed
  Nightfall verifier byte for byte;
- the free-memory pointer as a parameter of the statements (decision 43);

- no statement file imports a proof file (`Ir/World.lean` holds the two call relations);
- soundness and failure monotonicity in the world `Contract.Accepts` uses, where `gas()` may
  report any word (`holds_ordinaryAny`, `failure_monotone_of_check_any`);
- soundness also concludes that memory outside the layout's footprint is unchanged, and from
  it `WindowUntouched` for checked code that calls no helper (SPEC.md §12.1). `memory_safe`
  for the generator's output still needs the helper step of Phase 7;
- the 254 deprecated lemma names;
- the address-interval map of meaningful slots (decision 24), with `kill` for decision 38 and
  `memory_safe` for an empty window. Benchmark in SPEC.md §5.5: a program sized like the
  deployed verifier is checked in 6 s interpreted.

**Statement file, 2026-12-21.** `Midfall/Statements.lean` and `Spec/{Input, Shell, Verdict,
Precompiles, Supported}.lean` are in the tree (1,427 lines), built from deleted outputs
(3,873 jobs, 54 s). Seven statements as properties of a generator since decision 43 (the
free-memory pointer as a parameter, `guard_fails_closed`); two compositions proved.
`Supported` holds only what is certain today and is completed with the generator's port.

- **Deliverables:**
  - `Ir`: layout and stores, annotated expressions, the code type with its erasure, the meaning,
    the check with the address-interval map of meaningful slots, the lint.
  - `Proofs/Yul`: the run judgement (every run ends in `Q`, and a run exists), expression
    lemmas, the ordinary and the may-fail world, three byte-level memory lemmas.
  - `Proofs/Lowering`: the invariant; soundness per constructor group; the soundness theorem
    with its two corollaries; failure monotonicity for any checked program.
  - `Proofs/Coverage`: the check is monotone, now including the two flag fields; acceptance
    triples; the loop rule; the frame lemma for names the code does not assign.
  - `Proofs/Algebra/Rules`: the two loop rules for the meaning; the normal form of variable lists.
  - The helpers as code values, each with its acceptance triple and its meaning: `common_word`,
    `common_uncompressed_g1`, `scalar_inv`, `batch_invert`, `ec_pairing`, the squeeze.
  - The real excerpts of rounds 3 and 4 as regression examples: the instance and advice loops
    for every count; the contract's tail with `ec_pairing`; `batch_invert`; `scalar_inv` in a loop.
  - Word-to-field bridge for the algebra side; the precompiles' behaviour under the EIP-2537
    hypothesis, with a toy model that satisfies it.
  - Concrete syntax tree with trivia, printer, parser, round-trip theorem.
- **Not in this phase, and no longer planned:** the stepping engine for hand-proved blocks.
  Only the quotient interpreter needed it, and decision 47 makes the interpreter checked
  code.
- **Exit:** every item closed with no `sorry`; the regression examples accepted by the check and
  their theorems obtained from the general ones alone.
- **Depends on:** Phase 1. **Size:** L.

### Phase 4. Milestone M1: vertical slice

- **Blocks:** one calldata read loop, one squeeze, one straight-line arithmetic block, `scalar_inv`.
- **For each:** its code value built from the plan by a family builder; its acceptance triple;
  its meaning in closed form; then the four composed and the composed lowering statement
  obtained from the soundness theorem.
- **Exit (go or no-go):**
  - each block's text is a substring of the Rust output on every corpus item;
  - the composed lowering statement is closed in both directions;
  - no block has a proof that mentions Yul;
  - at most 15 proof lines per emitted line outside the shared library (my target; Nethermind's
    proof of one fixed ZKsync verifier is about 41), and the family files within the limits of
    §5.1;
  - an acceptance triple costs at most 80 lines per loop and a meaning at most 80.
- **If it fails:** revise SPEC.md before starting Phase 5; do not scale a pattern that is too heavy.
- **Status, 2026-12-21: passed, with two numeric targets missed narrowly** (SPEC.md §18.7,
  §18.8; decisions 44 and 46). Proved outside the tree, for every number of advice points,
  every number of point sets and both variants: each block's triple and meaning, the
  composition ending in `return`, and the composed statement in both directions; and the
  link from `scalar_inv` to the inverse modulo `r` under honest precompiles.
- **In the tree since 2026-12-21, verified by the coordinator** (SPEC.md §18.8, "In the
  tree"): the slice and its library, split over `Ir`, `Proofs/Coverage`, `Proofs/Algebra`
  and `Examples/Slice.lean`; the cursor rule generalised in place with a flag list
  (`Acc1.forCursorPostF`; the flag-free rule is its instance), exercised by
  `Examples/FlagLoop.lean`; the call-site, glue and return lines compared with the deployed
  contract (13 comparisons, none differs). The composed statements are word for word those
  of the prototype. `Examples/ParamAdv.lean` and `ParamAdvMean.lean` are deleted: their
  content is in the family files.
- **Depends on:** Phases 2 (statement types only) and 3. **Size:** M.

### Phase 5. Milestone M2: quotient interpreter

- **Design (decision 47):** the interpreter is checked code. No proof against the Yul
  semantics outside the core's new cases.
- **Deliverables:**
  - core: the read-only region, `rom`, `switch`, the key load, each with its case in the
    soundness, monotonicity and frame proofs and in the printer;
  - instruction type and encoder; the builder `interp prog` (prologue, one iteration per
    instruction, epilogue) and the Boolean well-formedness;
  - per arm: its acceptance triple and its meaning; for the loop: acceptance for every
    well-formed program and the meaning as the word-level machine `Qvm.run prog`;
  - the compiler from quotient expressions to bytecode, proved against expression
    evaluation (algebra side, no Yul).
- **M2 (prototype, running 2026-12-21 in `formal/prototype-qvm`):** the core additions and
  a kernel of the interpreter (two pushes, `add`, `mul`, `neg`, the two folds, the affine
  sum with its inner loops) for every well-formed program over those instructions.
  - **Pass:** the loop's theorem holds for a symbolic program; no Yul-level proof outside
    the core; an arm costs at most 15 proof lines per Yul line; the core grows by at most
    about 1,500 lines.
  - **If it fails:** fall back to a hand-proved block with a "stuck" result in the meaning
    (the alternative weighed in decision 47), and say why.
- **Status, 2026-12-22: M2 passed** (SPEC.md §18.9, §18.10; decisions 51 to 55).
  - The fallback is void, and the table for hand-proved blocks is deleted from the core.
  - **In the tree, checked by the coordinator:** the read-only region, `rom`, `ext`,
    `switch` and the key load, with their cases in soundness, monotonicity, frame and
    printer; `Examples/Rom.lean`; builders with text tests for the key check and load and
    for the interpreter's loop head with six arms. Built from deleted outputs: 3,887 jobs,
    no error, no warning in `Ir`, `Gen`, `Proofs`, `Examples`; 38 text comparisons, none
    differs; both conformance replays agree; 157 axiom reports, all within `propext`,
    `Classical.choice`, `Quot.sound`. Reads of the read-only region are constant time:
    1,500, 3,000 and 6,000 reads of a 17,056-byte payload check in 27, 54 and 163 ms (one
    run each).
  - **Moved into the tree the same day** (decision 60, SPEC.md §18.12): the interpreter's
    builder, its acceptance and meaning proofs, and the run on the deployed program.
  - **The compiler** is its own body of work now: decision 55 and SPEC.md §7.4.
- **Exit:** closed for all bytecode; the Nightfall and fixture programs evaluate to the
  values the Rust trace reports.
- **Depends on:** M1. **Size:** L.

### Phase 6. Remaining block families

Work packages, each ending with "text matches on the corpus", "contract obtained" and
"findings in the register". They are independent after M1 and can run in parallel. The inventory
is SPEC.md §6: 32 block kinds on the `verifyProof` path. With the constructs of §5.6 a
package is builders, their acceptance triples and their meaning lemmas; none has a lowering
proof.

**Milestone M3 comes first inside this phase** (decision 53): the whole deployed Nightfall
verifier printed and checked.

- **Step 1 of each package, for M3:** builders whose printed text equals the deployed lines,
  with annotations that the check accepts on the Nightfall plan record.
- **M3 is reached when** the builders' output prints the deployed verifier byte for byte and
  `checkL` accepts its code from the shell's entry state. The check is run, not proved to
  accept: that is a computation on one concrete contract.
- **What M3 gives without any per-block proof:** for the deployed instance, the
  Yul-to-meaning theorem (`holds_block_any`), failure monotonicity
  (`failure_monotone_of_check`) and memory safety (`memorySafe_of`, after decision 56).
- **What it does not give:** that the meaning is the Rust verifier's verdict (`algebra`),
  and anything for other keys (`coverage`). Step 2 of each package: the acceptance triple
  and the meaning lemma of each builder, for every plan.
- **State on 2026-12-22**, of the deployed file's 3,494 lines: printed and compared, lines
  810 to 897 (key section; one statement still given as a syntax tree, decision 58), 899 to
  1232 (transcript), 1608 to 1666 and 2476 to 2480 (interpreter loop head, six arms, end),
  and the helper functions of the text test. Accepted by the check so far: the slice (lines
  917 to 1009 with three helpers) and the tail (3426 to 3492).
- **Order:** text first for each segment, then annotations; after the first commit, one
  worktree per package, merged back in turn.

| Package | Content | Size |
| --- | --- | --- |
| A | Solidity shell, entry checks, verifying-key loading and code-hash check, return | M |
| B | Transcript and proof parsing: commitments, challenges per phase, evaluations, instances | L |
| C | Lagrange and instance evaluation, with the table registered in the layout; batch inversion proved fresh | L |
| D | Quotient blocks outside the interpreter: inline identities, permutation, lookup, trash, native gates, the `y` fold | L |
| E | Quotient check and linearization | M |
| F | Multi-open: explicit opening schedule, rotation points, powers, evaluation sets, final MSM | XL |
| G | Accumulator decode for both encodings, plain and batched final pairing | L |
| H | Verifying-key contract: payload, constructor, linked deployments | S |

- **Started 2026-12-21, package B, text only:** the transcript and proof-parsing segment
  (lines 899 to 1232 of the deployed Nightfall verifier) printed from a plan record and
  compared with the deployed text, whole range and per builder. No proofs in this step: it
  serves byte identity and the bug register whatever the grilling after M2 decides about
  the proof pattern.
- **Done the same day, verified by the coordinator:** `transcriptPC` over the record
  `TranscriptPlan` (`Ir/Blocks/Transcript/`) prints lines 899 to 1232 byte for byte
  (17,884 characters); the text test has 33 comparisons, none differs; ten addresses
  derived from the record equal the deployed constants; the erasure runs in the vendored
  interpreter for the Nightfall record and for a small made-up one. One G1-loop builder
  serves six loops and one scalar-loop builder two. Built from deleted outputs: 3,883 jobs,
  no error, no warning in the new code; the composed statements of the slice are unchanged.
  - **Open in package B:** acceptance and meaning are proved only for the G1 loop at the
    advice names and for the squeeze at a constant name, not for the generalised builders;
    the region names in the annotations are not yet tied to a layout; the `trace` and
    `gas_checkpoints` switches are not in the record (both are off in Nightfall).
  - **Findings:** `contract-improvements.md` C8, D4 (additions), D5, E5.

### Phase 7. Generator assembly and the lowering theorem

- **Status (2026-12-22): exit reached**, decision 85: byte identity on the 23 recorded circuits of the
  version 1 class, and `gen_lowering` proved for every input on which `gen` succeeds.

- **Deliverables:** choice functions and layout planner ported literally; `gen`; the generic
  composition theorem over a well-formed program; the shell model joined to the Yul body.
- **The join, designed 2026-12-21.** The main block holds the printed definitions of the
  helper table and the erasure of the code, guard included (decision 40). One lemma, used by
  `lowering` and `memory_safe`: a block's own definitions are in scope for its statements (Yul
  hoists them), so the function environment the soundness theorem asks for (`FunsOk`) holds
  inside the block, and a definition is a no-op as a statement. Soundness for the code then
  gives the run of the whole block (`holds_block`, SPEC.md §12.1).
- **Exit:** whole-file byte identity on the corpus; lowering theorem closed for every input on
  which `gen` succeeds.
- **Depends on:** Phases 5 and 6. **Size:** L.

### Phase 8. Algebra theorem

- **Deliverables:** exclusion predicates in the statement file; the typed program (the contract's
  algorithm on field and group values); part 1, words refine the typed program; part 2, the typed
  program gives the Reference verifier's verdict; both stage by stage (transcript, parsing,
  Lagrange, quotient, linearization, multi-open, accumulator and pairing); failure monotonicity.
  - The schedule lemma: the kinds and the number of the messages the Rust verifier reads depend
    only on the key and the features, and are the generator's proof layout. Its layout-free
    targets are fixed: `ReadKindsDetermined`, `ReadKindsPrefix`, `PrefixRunDetermined`
    (`Spec/Exclusions.lean`). The port assumed
    this and never proved it. It is a fifth walk over the verifier, in the style of the port's
    four (about 600 to 1,000 lines, my estimate).
- **Exit:** headline theorem closed; every further disagreement found is either a new named
  exclusion you approved or a note in `contract-improvements.md`.
- **Can start** as soon as a block's meaning is fixed, so it overlaps Phase 6. **Size:** XL.

### Phase 9. Coverage theorem

- **Deliverables:** the supported class as a predicate on the input alone; proof that every check
  in `gen` passes on it, including that the layout never lets a block overwrite a live slot and
  that the layout fixpoint converges.
- **Exit:** theorem closed; each corpus input shown to be in the class by a test.
- **Depends on:** Phase 7. **Size:** L.

### Phase 10. Nightfall and release

- **How to get Nightfall's key without its key generation** (done on 2026-12-22, decision 97; the
  program is `corpus/nightfall-key`). The key is not on this machine. To generate it takes the setup file of
  402 MB, and Nightfall's guide recommends a server with 750 GB of memory. But most of the key is in
  the deployed key contract: the commitments, the domain, the digest and the setup points. Only the
  constraint system is missing.
  - `WrapCircuit::configure` (`aggregation/src/proof_recursion/context.rs:347` in Moonlight, at
    `a7fc1be`, the commit that Nightfall pins) makes it from no parameter. The step that turns
    selectors into fixed columns gives the same constraint system for all values of the selectors
    (`proofs/src/plonk/circuit.rs:2160`).
  - *The check that it is the right key:* the digest (`transcript_repr`, word 0 of the key contract)
    is a hash of `k`, all commitments, the domain and the constraint system
    (`proofs/src/plonk/mod.rs:229-280`). Computed again from the parts, it must be the word that is
    deployed.
  - Then `gen` runs on it, and its two texts are compared with the deployed files: both are equal,
    byte for byte, after Nightfall's renaming (`midfall-deployed-key`).
- **Deliverables:** fixture bundle exported from `nightfall_4_PV` (verifying key, the SRS points
  the generator reads, configuration, the rename rule); byte identity against the committed
  Nightfall files; a document listing every trusted assumption; axiom audit of the headline.
- **Deployment gate** (decisions 32 and 33), per verifier, with the compiler and settings the
  deployment uses:
  - `raised` layout: nothing to run; the guard and `memory_safe` cover it.
  - `pin` layout: `formal/tools/spillcheck` reports no interference. Run on the Nightfall
    verifier on 2026-12-21 with solc 0.8.35 and 0.8.30: none (register F14). Since 2026-12-23 it also
    looks at what no run executes. For block size 8: no interference on the executed paths, and 7
    statements that no run executes cannot run with this key.
- **Exit:** Nightfall files reproduced byte for byte after the rename; the deployment gate
  passed on the deployed bytecode; trusted-base document reviewed by you.
- **The export:** done with the user's word. The key is not stored here; its recipe is.

### After v1

- Direct quotient lowering: in the Lean generator since 2026-12-22 (decision 107). Its Rust text waits
  for `origin/quotient-hybrid` to be merged, then re-pin.
- A real BLS12-381 instance to discharge the precompile hypothesis.
- Embedded verifying key, external quotient evaluator, single-H, fewer point sets.

## 7. Order and parallelism

```
0 prototype -> 1 scaffold -> 3 foundations -> 4 M1 -> 5 M2 ----+
                    |                           |              +-> 7 assembly -> 9 coverage -> 10 release
                    +-> 2 audit ----------------+-> 6 A..H ----+
                                                +-> 8 algebra (overlaps 6 and 7)
```

From 2026-12-22 (M1 and M2 passed; decisions 53 to 55), inside phases 5 to 9:

```
commit -> M3: whole deployed contract printed and checked        (phase 6, step 1 of each package)
            |-> trials T1 (compiler pass) and T2 (algebra block), started now     (§7.1)
            |-> interpreter moved from the prototype into the tree          (phase 5)
            |-> compiler passes, deployed set; first measurement: files 1, 2, 5 and 7
            |   of the inventory, then emission without modarith7           (decision 55)
            +-> Rust generator built at the pin: corpus, differential tests  (decision 54)
        then, per package and in parallel worktrees:
            acceptance triples (coverage) and meaning lemmas (algebra)      (phase 6, step 2)
        then gen, the Main files and the headline theorems                  (phases 7 to 9)
```

### 7.1 Review points and early trials

Decisions 63 and 66. At R1, R2 and R3 the user gets a written report and work goes on; the user
can veto later. **Only R4 stops the work:** what depends on it waits for the user's yes.

| Point | Reached when | What the user reviews | What builds on it |
| --- | --- | --- | --- |
| R1 | M3: the whole deployed contract is printed byte for byte, and `checkL` accepts the main block from the entry state | The result, the findings, and the decisions of §3 still open to veto | Step 2 of the packages of Phase 6 |
| R2 | Trial T1 is proved | The statement, the measured cost against the inventory's estimate, any design change | The other compiler passes |
| R3 | Trial T2 is proved | The same, for the algebra | The rest of Phase 8 |
| R4 | The statement file, the exclusions and the list of trusted assumptions are final, before the headline proofs are assembled | Whether the theorems say what is wanted: each hypothesis, each exclusion, and the parts of the Reference verifier they rest on | The `Main` files and Phase 10 |

**The trials** start now, beside the printing work of M3, each in its own copy of the tree. They
test the two parts of the plan that nothing has tried end to end, and are the likeliest to force
a design change.

- **T1, one compiler pass:** expression lowering, without folding, limb recognition or
  `modarith7`. To prove: for every gate expression the pass accepts, `Qvm.run` on the emitted
  instructions gives the value of the expression as the Reference verifier computes it. This is
  also the first link between the interpreter and the circuit.
- **T2, one algebra block:** the evaluation of `f` in the multi-open argument (deployed
  sub-block 8: Lagrange basis, shared inversion, Horner over the point sets). To prove: for every
  list of point sets, the meaning of the code is the value the Reference verifier computes, under
  named hypotheses only (such as distinct points). Its builder comes from package F.
- **Both end at a theorem, not a sketch:** no `sorry`, only the standard axioms, no hypothesis
  that hides the difficulty.
- **If a trial fails** (it needs a changed statement or a new assumption, or costs more than twice
  its estimate, which is written down before it starts), it stops, and the design is revised
  before anything is built on it. A changed headline statement or a new assumption goes to the
  user first (decision 66).
- **No date for the whole project** is given before R2 and R3.

### 7.2 The skeleton pass

Decision 64. It is reported at R1, beside M3.

- **What it closes:** the algebra has no typed program and no stage statements; `Plan.build` has
  no plan record, memory planner or error list; `Supported` is too weak for coverage; no rule
  says how far the class may shrink; the later phases have no task briefs.
- **Done when** the headline statements are derived in Lean from the skeleton's intermediate
  statements, every remaining `sorry` is one named task with its files and dependencies, and the
  new definitions are in the R1 report. The user's review of them is part of R4.
- **What it does not show:** that each task is provable. The trials of §7.1 test that.

## 8. Risks

| Risk | Sign | Response |
| --- | --- | --- |
| Proof cost per block too high | M1 misses its targets | Stop and revise the layering before Phase 6 |
| A fourth disagreement between contract and Rust verifier | A stage of Phase 8 does not close | New exclusion if you approve it; never a silent change of statement |
| A point reaches acceptance without a subgroup check | Analysis of precompile use in package B or G | Same as above |
| Identity points in the point-pair layout (register A4) | Writing the Reference accumulator check | Reference decoder rejects them, or a fourth exclusion, your choice |
| A layout fixpoint does not converge for some supported key | Phase 9 | Narrow the supported class by an explicit size bound |
| (Closed by M1 and M2.) A construct cannot be proved in the general form of §5.6 | Prototype, then Phase 3 | Fall back to one lemma per family for the blocks concerned, as ADR 0001 has it; the rest of the structure is unchanged |
| Layout safety hard to prove for all keys | Phase 9 stalls | The check stays in `gen`, so correctness is unaffected; coverage is narrowed by a size bound until proved |
| Byte identity blocked by a text-level heuristic | Corpus mismatch in Phase 7 | Port the heuristic literally as a choice function; its result stays data |
| Rust `main` moves | Pin differs from `main` | Re-pin deliberately, one merge at a time; CI shows which blocks changed |
| Reference verifier port differs from Rust | Conformance failure | Fix the port; the link stays a trusted assumption |
| Toolchain or ArkLib churn | Upstream break | Stay on the pinned set until v1 |
| The compiler proof costs more than the inventory's estimate | The first four files (expression lowering, affine form, constant table, folding) take more than twice their estimate | Narrow v1 to the fused forms the deployed program uses; the others return an error |
| The compiler proof or the algebra does not fit the design | Trial T1 or T2 fails (§7.1) | Stop and revise the design before the other passes or blocks are started; the user decides any changed statement or new assumption |
| A theorem is proved but does not say what is wanted | Nothing automatic shows it | Review points R1 to R4 (§7.1), R4 above all |
| The check is too slow or too large to run on the whole contract | M3: `checkL` on the deployed code does not finish in minutes | Check per segment with the exit state of one as the entry state of the next; the composition lemma exists (`Acc.cons`) |

## 9. What stays trusted at the end

- The Lean port is the Rust verifier (tests and review).
- The emitted text equals the Rust output (CI on a corpus, not a theorem).
- The Solidity shell model, the Yul semantics, solc and its optimizer, the EVM.
- For a contract in the pinned layout: that solc's memory variables and the verifier's memory do
  not collide. This is tested per artifact, not proved (register F14). The raised layout does
  not need it.
- The precompiles satisfy the EIP-2537 hypothesis on the real curve.
- The Keccak the generator runs with is the EVM's.
- The exported input describes the verifying key you mean.
- solc reads the printed text as the small reader of `Spec/Text.lean` does, or refuses it (decision 88).
- For a concrete contract: that the compiled Lean program computed `gen H I = .ok A` correctly.
  The theorems are about the function; one run of it is compiled code, which the kernel does
  not re-check (SPEC.md §5.10 measured that it cannot, for a whole contract). Added
  2026-12-22: it was missing from this list. It applies to milestone M3 as well.
