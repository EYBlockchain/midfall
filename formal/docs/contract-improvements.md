# Bug register and improvement notes

Everything the formalisation finds wrong, fragile or needlessly hard in the Solidity verifier
contract and in the Rust generator that emits it. Finding these is a goal of the work, not a side
effect.

- **Target of the references:** `main` at `33281c58`. Template paths are under
  `proofs/solidity-verifier/templates/partials/`.
- **The Rust generator is not changed by this work.** A bug is fixed in the Lean generator, or
  kept as a named exclusion, and recorded here for whoever maintains the Rust side.
- **An entry is "read in code" until its status says otherwise.** *Reproduced* means that a run
  showed it; *proved* names the theorem.

## How an entry gets here

1. A block lemma, a stage of the algebra theorem, the coverage proof or the byte-identity gate
   does not close, or an analysis pass reads something suspicious.
2. The cause is classified: verdict difference, generator bug, hardening, assurance gap,
   structure, hygiene.
3. A falsifier is attached when one exists: a Lean `example` with concrete values, or a call
   replayed in revm.
4. The entry gets a severity and a status, and the status is updated when a proof or test settles
   it.
5. **Every entry says how it was found** (asked for by the user, 2026-12-22), in a "Found by" bullet:
   which activity turned it up, what gave it away, and how it was confirmed if it was. An entry
   without it is incomplete. The bullets of the entries before that date were written afterwards,
   from the reports and the history of the sessions: the activity is recorded there, the clue that
   gave a finding away is in some entries the most likely reading.

Severity: **high** = a bad proof could be accepted; **medium** = honest proofs rejected, or a
check that does not check what it claims; **low** = latent, unreachable with today's keys;
**info** = design or documentation.

## Register

| ID | Title | Kind | Severity | Status |
| --- | --- | --- | --- | --- |
| A1 | Lookup with a zero denominator | verdict difference | high | read in code; exclusion; what it is, proved (`linearize_panics_iff_gen`); soundness without this exclusion proved against a verifier that does not divide (`SoundDespiteFailuresZeroSafe`, 2026-12-23); the difference from Rust remains |
| A2 | Challenge `x` with `x^n = 1` | verdict difference | medium | read in code; exclusion |
| A3 | Batched accumulator pairing | verdict difference | high | read in code; exclusion |
| A4 | Point-pair accumulator rejects identity points | verdict difference | info | read in code; by design; Reference decoder rejects them too |
| A5 | **The Rust verifier fails on honest proofs when a fixed column is opened at two rotations, or at none** | native verifier bug | medium | **reproduced** (2026-12-22; no rotation: 2026-12-23) |
| A6 | The contract cannot take an honest proof when key generation lowers the degree below the domain's | verdict difference | low | **reproduced** on a generated key (2026-12-23); the Lean generator refuses such keys |
| B1 | `x = 0`, `x3` on an opening point, zero in `f_eval` | same verdict | info | read in code |
| B2 | Point validation is indirect | hardening | medium | read in code |
| B3 | Accumulator validated before the instance range check | hardening | low | read in code |
| B4 | Pairing result tested by its low bit | hardening | info | read in code |
| B5 | Identity flag makes the coordinate words free | hardening | low | read in code |
| B6 | The verifier does not check the key representation or the decider | by design | info | read in code; two more functions outside the claim named (2026-12-23) |
| B7 | The final `return true` is unconditional | hardening | low | prototype check, by mutation |
| C1 | `staticcall(gas(), …)` everywhere | structure | info | |
| C2 | Memory reused across phases | structure | info | |
| C3 | Two layout fixpoints with iteration caps | structure | low | read in code |
| C4 | Fixed-size PCS windows | structure | info | |
| C5 | On-chain quotient certificate hash | structure | info | |
| C6 | Interpreter stack checked offline only | structure | info | read in code |
| C7 | The main fold stores the accumulator twice | structure | info | read in code |
| C8 | The transcript tests `success` twice | structure | info | read in code and in the deployed text |
| C9 | Seventeen multiplications by one in the deployed quotient program | gas | info | measured on the deployed program |
| D1 | Identities printed as text and parsed back | structure | info | |
| D2 | G1 generator assumed, not checked | hardening | low | read in code |
| D3 | Native-gate choice made by counting substrings | structure | info | read in code |
| D4 | The printed text depends on template mechanics | structure | info | reproduced byte for byte |
| D5 | Lookup sections guarded by two different expressions | structure | info | read in code; equivalent today |
| D6 | **Nobody checks the setup's secret point** | hardening | high with a bad setup | read in code, and seen in the recorded contracts; neither generator checks; `tools/release.py` does, before a deployment |
| F1 | Lagrange table missing from the memory layout | generator bug | medium | read in code; the Lean generator refuses such keys |
| F2 | `selector_accumulators` has the wrong lifetime | generator bug | low | read in code |
| F3 | Linearization trace scratch not in the layout | generator bug | low | read in code; trace builds only |
| F4 | A drift check that compares a value with itself | generator bug | low | read in code |
| F5 | Lagrange code assumes two negative rotations | generator bug | low | read in code |
| F6 | Pairing-batch domain tag is 29 bytes, comment says padded | documentation | info | read in code |
| F7 | Executed quotient code and certified expression built separately | assurance gap | medium | read in code |
| F8 | Accumulator fixed bases sorted by name string | generator hazard | low | read in code; not confirmed as a bug |
| F9 | Dead lookup branch that would be wrong if reached | generator bug | low | read in code |
| F10 | No code-size check at generation | hardening | low | read in code |
| F11 | Precompile smoke test omits modexp | hardening | info | read in code |
| F12 | Challenge truncation is a build switch that the contract does not record | hazard | low | read in code |
| F13 | Dummy queries: the generator and the proof system decide by different switches | hazard | low | port audit; read in code |
| F15 | A template path uses a variable that is not declared on that path | generator bug | low | read in code; unreachable today |
| F16 | Default diagnostics come from build features | hazard | low | read in code |
| F17 | Two low frames are placed by a size and a literal, and share one word | generator hazard | low | read in code; matters when the base moves |
| F18 | `degree - 2` with no guard in the permutation chunk count | hardening | low | read in code; probably unreachable |
| F19 | A constant slot is checked, then more constants are added, then the slot is assumed to fit | generator bug | low | **reproduced** (2026-12-22): the generator panics |
| F20 | The 7-limb fusion can remove a name a later line uses | generator bug | low | **reproduced** (2026-12-22): solc rejects the output |
| F21 | More than 256 simple selectors, or a fold gap above 65,535, panics | hardening | low | read in code |
| F22 | The configured number of public inputs is not compared with the circuit | hardening | low | read in code; a mismatched contract was rendered without error |
| F23 | The API documentation of the bytecode hash omits the domain string and length | documentation | info | read in code |
| F24 | The generator reads and stores more than it uses in the opening section | gas | info | read in code and in the deployed text |
| F25 | Comments of the opening section that are wrong or stale | documentation | info | read in code |
| F26 | Quotient lines that compute with constants | gas | info | read in the deployed text |
| F27 | The constructor probe accepts any contract that returns 128 zero bytes | hardening | low | read in code |
| F28 | `batch_invert` runs its backward pass after a failed inversion | gas | info | read in the deployed text |
| F29 | One inversion per point set in the evaluation of `f` | gas | info | read in code |
| F30 | Constants that nothing in the contract uses | structure | info | measured on the deployed contract |
| F31 | `hex_padded(2)` can print an odd number of digits | structure | info | read in code |
| F32 | The bound on the transcript's length counts the cushion twice | structure | info | read in code |
| F33 | A memory address is cut to 32 bits without a test | generator bug | low | read in code; unreachable |
| F34 | Evaluations are looked up by column and rotation, not by query | structure | info | read in code; tested in the Lean generator |
| F35 | A comment counts fixed columns where the code counts queries | hygiene | info | open |
| F36 | A challenge after the last advice phase is squeezed by the contract only | generator bug | low | refused by the Lean generator |
| F37 | The generator orders the opening queries differently from the verifier | structure | info | same point sets on 25 outputs |
| F38 | The transcript buffer can be too small for the first run | generator bug | high for such a key, none for the deployed one | read in code; the Lean generator refuses such keys |
| F39 | The direct quotient prints gate names into comments as they are | generator bug (unmerged branch) | low | read in code; fixed in the Lean generator; for names with a directional override since 2026-12-23 |
| F40 | solc cannot compile the interpreter's verifier of one small key | generator hazard | low | **reproduced** on a generated key (2026-12-23); the Lean text is Rust's |
| H1 | The comparison of the two memory layouts compared nothing | our test | medium | fixed; has a control now |
| H2 | The lint of written slots did not finish on a real contract | our tool | low | fixed |
| H3 | The interpreter's well-formedness test refused a valid program | our check | low | fixed |
| H4 | The printer could write a text that says something else than its tree | our printer | medium | fixed: the generator refuses such a tree |
| H5 | The Lean generator accepted keys for which its contract and the Rust verifier would differ | our generator | medium | fixed: four more refusals |
| H6 | The trusted reader could take the statement `leave` for a number | our trusted reader | medium | fixed: the reader refuses such a constant |
| H7 | The trusted reader accepted a constructor probe that overwrites solc's memory | our trusted reader | medium | fixed: the reader asks for scratch areas from `0x80` on |
| H8 | The check's reason for a refusal could name the wrong fault | our check | info | fixed: one function decides and gives the reason |
| H9 | The corpus reader built the domain from the degree, which hid A6 | our test | low | fixed: the reader builds the key's own domain |
| H10 | The corpus reader refused gates with challenges or scaled terms | our test | low | fixed |
| H11 | The supported class left out keys that the generator accepts | our class | low | fixed: the class tests the gates that the program holds |
| H12 | **The MODEXP model reads a short header without EIP-198's padding** | our assumption | medium | run and proved: no real chain satisfied `HonestPrecompiles`; **fixed** 2026-12-23: the model pads, and honesty is asked only on inputs the contract sends |
| H13 | The Yul semantics has no rule for `leave` in the `init` or `post` block of a `for` | our semantics | low | proved for `init`; in none of the 38 recorded verifiers; **closed** 2026-12-23: the generator refuses it, proved (`gen_loopHeads`); the semantics is unchanged |
| H14 | `MemorySafe` speaks only of the world where no precompile call fails | our statement | low | read; **fixed** 2026-12-23: `MemorySafeDespiteFailures`, proved |
| H15 | The reader accepts more kinds of text that solc refuses than its docstring says | our trusted reader | info | run; none reachable from `gen`; **fixed** 2026-12-24: the docstring names the kinds known |
| H16 | Documents and docstrings that say something else than the tree | documentation | info | read; **fixed** 2026-12-23, the vendored files 2026-12-24 |
| I1 | **No gate checks that the headline theorems have their stated types** | gap in a check | medium | read; not exploited: the types are right today; **fixed** 2026-12-23 (`Proofs/Headline.lean` and a gate) |
| I2 | **`release.py` can say MAY BE DEPLOYED for a checkout with `sorry` or changed statements** | gap in a check | medium | read; **fixed** 2026-12-23, with controls run |
| I3 | The axiom gates do not see a declaration added with the kernel's check off | gap in a check | low | run in an experiment; not used in the tree; **fixed** 2026-12-23: the words are refused, and `gates.py --recheck` runs the kernel again |
| I4 | Corpus tests pass on an empty folder and skip what they cannot read | gap in a check | medium | **reproduced**; **fixed** 2026-12-23: lists of what must be there, and an unreadable file is a failure |
| I5 | Nothing ties the recorded Rust outputs to the pinned generator but a manual list | gap in a check | medium | checked; **fixed** 2026-12-23 (`tools/manifest.py`, a gate) |
| I6 | No call with untruncated challenges, and an accumulator decoder of our own, in the tests against Rust | gap in a check | low | checked; calls without truncation **added** 2026-12-23; the decoder is still the test's own, and said to be |
| I7 | The conformance bundles cannot be made again, and some known-answer tests are not guards | gap in a check | low | checked; **fixed** 2026-12-23; one bundle not exported again |
| I8 | The comparison with solc's syntax tree skips the constructor's probe | gap in a check | low | read; **fixed** 2026-12-23: the probe is compared |
| I9 | What the fingerprints do not cover, and who may renew them | gap in a check | low | read; **fixed** 2026-12-23, but for who may renew them |
| I10 | `ALL OK` does not say what was skipped, and other small gaps of the tools | gap in a check | low | read, one part run; **fixed** 2026-12-23; the workflow was not seen to pass |
| F14 | The memory layout starts where solc puts spilled stack variables; `memory-safe` is false | compiler hazard | latent: the two share memory in the deployed build but never collide (measured) | shell model; fixed in the Lean generator (decision 33); for `pin`, a test per contract and key, which since 2026-12-23 also covers the constructor and statements that no run executed; the compiler's hash is in the release record since 2026-12-24, and any version is still taken |
| E1 | Sepolia demo cannot be regenerated | hygiene | info | |
| E2 | Nested CI workflow probably never runs | hygiene | low | not confirmed |
| E3 | Nightfall contracts renamed, inputs not kept | hygiene | info | |
| E4 | Text printed that nothing uses | hygiene | info | read in code |
| E5 | Two comments in the transcript say the wrong thing | hygiene | info | read in code |
| E6 | Tracked contract dumps are older than the generator | hygiene | info | dates checked; difference reported by the corpus agent |
| E7 | `midnight-aggregation` does not compile with its default features at the pin | hygiene | info | reported by the corpus agent; not re-run |

## A. Places where the contract and the Rust verifier give different verdicts

Each of A1 to A3 is a named exclusion in the headline theorem. Fixing one in the Rust generator
or the Rust verifier removes its exclusion. For A1 there are since 2026-12-23 two statements without
the exclusion, proved in Lean alone, which compare the contract with a verifier that does not divide
(A1).

### A1. Lookup with a zero denominator

- **Found by:** comparing the first readings of the contract templates and of the Rust verifier,
  before the design (2026-12-21). The question was whether "equivalent to the Rust verifier" can
  hold as an exact statement: Rust inverts `f + beta`, the contract multiplies instead, so they
  part when it is zero. The quotient compiler inventory met it again.
- **Rust:** `proofs/src/plonk/logup.rs:458-461` computes `product * f.invert().unwrap()` and panics
  when `f + beta = 0`, so the verifier rejects.
- **Contract:** the native lookup block builds each partial product as prefix times suffix, with
  no inversion and no zero check (`src/lowering/quotient.rs:1662-1703`; the legacy emitter does
  the same at `src/lowering/quotient_numerator/yul_emit.rs:412`, `496-500`).
- **Direction:** the contract returns a verdict, possibly accept, where Rust rejects.
- **Proved:** for a generated contract, Rust's linearization panics exactly when some input `f` of
  some lookup has `f(x) + β = 0` (`linearize_panics_iff_gen`, `Midfall/Proofs/Algebra/Main.lean`). The
  event no longer names the line of the panic (PLAN §3, decision 114).
- **Who can reach it:** any prover. Rust computes `f(x)` from the evaluations in the proof, which the
  prover sends after `x`; an input that is one advice column with the evaluation `-β` does it. The
  contract then goes on, and accepts only if its multi-open check passes on a wrong evaluation, which
  the binding of KZG commitments excludes: an assumption, not proved here. So the event is not rare;
  the event with the contract accepting is. Earlier text said that no prover can steer a proof into
  A1, and was wrong.
  - **Found by:** writing the counts of the rarity argument in Lean (`Midfall/Proofs/Rarity.lean`,
    2026-12-22, PLAN §3, decision 113). The count for `x` needs polynomials fixed before `x` is drawn,
    and the evaluations of a proof are chosen after it. Not run; read in the Rust code
    (`logup.rs:416-461`) and in the Lean port.
- **What it means for the security statement (2026-12-23).** `SoundDespiteFailures` assumes that A1 does
  not happen, and any prover can make it happen. So the statement is silent on a set of calls that an
  attacker chooses. Read as a specification, the statements are satisfied by a generator whose contract
  returns `true` on every A1 call. That the contract goes on correctly there was said in prose
  only (this entry and `design/07-events.tex`) until the fix below.
  - **The exclusion can be removed in Lean alone.** `design/07-events.tex` said that removing the
    events would mean changing the Rust templates. For A1 that is wrong. The fault is in the
    Rust verifier, which divides (`proofs/src/plonk/logup.rs:460`); the contract multiplies the other
    factors, which is the identity that the protocol states. The proof has most of what is needed:
    - `lookup_run` (`Midfall/Proofs/Algebra/Stages/QuotientV/Lookup.lean:233`) says that Rust's
      identities are the values without a division (`lookupVals`), or that it panics;
    - `Part1` (`Stages/Parts.lean:175`), which relates the contract's meaning to the typed program,
      has no exclusion;
    - A1 enters only where the panic is taken out (`linearize_err`, used in `main_sound_of_stages`,
      `Stages/Split.lean:162`).
  - **Found by:** the fourth review, which read the statements as a specification and asked which
    generators satisfy all of them. A contract that returns `true` on every A1 call was one. Reading then
    where the exclusion enters the proof showed that it is not needed for this direction. It was
    read then, and proved the same day (next point).
  - **Fixed by (2026-12-23), in Lean only:** a second security statement,
    `Statements.SoundDespiteFailuresZeroSafe`, proved for `Midfall.gen`
    (`gen_soundDespiteFailuresZeroSafe`, `Midfall/Proofs/Main.lean`). If the contract returns `true`, then the
    *zero-safe verifier* accepts, with no exception for a zero denominator; A3, on that verifier's run, is
    the only exclusion. That verifier is the Rust verifier with one line replaced:
    `product * f.invert().unwrap()` (`logup.rs:460`) becomes the product of the other factors. So the
    event is no longer a hole in what is proved about the contract. It remains a difference from the
    Rust program, and the suggested change stands for whoever wants the two to agree.
    - **Definitions:** `Midfall/Reference/ZeroSafe.lean` (`rustPartials`, `zeroSafePartials`, `AcceptsVia`,
      `ZeroSafe.Accepts`) and `Midfall/Spec/ZeroSafeEvents.lean`, both trusted. The functions from the
      verdict down to the line are written once, with the line as a parameter; at Rust's line each is
      proved equal to the port's, up to `acceptsVia_rust` (`Midfall/Proofs/ZeroSafe/Ties.lean`).
    - **The two verifiers:** if Rust accepts, so does the zero-safe one (`zeroSafe_accepts_of_accepts`); if
      the zero-safe one accepts, Rust does or A1 happens (`accepts_or_a1_of_zeroSafe`). So the new
      statement implies the old one, for every generator (`soundDespiteFailures_of_zeroSafe`).
    - **The two-sided form** is `Statements.CertifiedGeneratorZeroSafe` (`gen_certifiedZeroSafe`).
    - **Run:** the library builds; the new theorems rest on `propext`, `Classical.choice` and `Quot.sound`.
      No earlier statement and no earlier definition of the Reference changed (0 changed, 33 added).
    - **Not proved:** that the zero-safe verifier is sound as a proof system on such a call.
- **Suggested change:** revert when the denominator product of a chunk is zero (one `iszero` per
  chunk, on a value already computed).

### A2. Challenge `x` with `x^n = 1`

- **Found by:** the same comparison as A1: the contract's `batch_invert` fails on a zero, Rust's
  `BatchInvert` skips it. A later fact-finding pass read both sides again and found that Rust's
  one inversion of `x^n - 1` is in trace code only.
- **Contract:** `verifier/Lagrange.yul:19-45` inverts every `x - omega^i` and `x^n - 1` through
  `batch_invert`, which returns failure when any input is zero
  (`verifier/AssemblyHelpers.yul:127-209`); the block then reverts (`Lagrange.yul:89`).
- **Rust:** `proofs/src/poly/domain.rs:463` uses `BatchInvert`, which leaves zeros as zero.
- **Direction:** the contract rejects where Rust may accept.
- **Checked:** `(xn - 1).invert().unwrap()` at `proofs/src/plonk/verifier.rs:450` is inside
  `#[cfg(feature = "solidity-verifier-trace")]`, so it is not on the production path and the
  difference stands. Whether Rust then accepts or rejects for another reason is for the Lagrange
  stage of the algebra theorem.
- **Suggested change:** make the Rust verifier reject a challenge in the domain explicitly.

### A3. Batched accumulator pairing

- **Found by:** the same comparison as A1: Rust makes two pairing checks, the contract one, with a
  hashed `alpha`. The earlier Lean work on `formal/baseline` already treated the batched check as
  its reference and named the collision, which pointed at the difference.
- **Contract:** `verifier/FinalPairing.yul:14-59` derives `alpha` from Keccak over a domain tag and
  four points and makes one pairing call.
- **Rust:** two separate checks (`proofs/src/poly/kzg/msm.rs:284` and
  `circuits/src/verifier/accumulator.rs:139`).
- **Direction:** the contract may accept where Rust rejects, when both equations fail and the
  `alpha` combination cancels. It never rejects when both hold.
- **Suggested change:** two pairing calls. Costs roughly one extra two-pair pairing call in gas
  (estimate from EIP-2537 pricing).

### A4. Point-pair accumulator rejects identity points

- **Found by:** comparing the deployed contracts with the generator at the pin (2026-12-21): a
  commit had changed the point-pair layout to reject identity points. Reading the Rust accumulator
  check and its tests then showed that Rust accepts them.
- **Contract:** in the point-pair layout, a point that decodes to `(0, 0)` is rejected
  (`verifier/AccumulatorHelpers.yul:135-160`).
- **Rust:** `Accumulator::check` accepts a pair of identities
  (`proofs/solidity-verifier/src/test.rs:395-400`, `420-428`).
- **By design:** the `api.rs` documentation says the circuit constrains both points to be
  non-identity, and the test's own comment says identity points "satisfy the accumulator pairing
  trivially" and that rejecting them is the intended behaviour of the decoder.
- **Effect on the proof:** the Reference decoder for this layout rejects identities (PLAN.md §3,
  decision 7), so this is not an exclusion.
- **Further evidence (2026-12-21):** Moonlight's native verifier rejects identity points as well
  (`proving.rs:152-164`), and its circuit forces the flag to zero.

### A5. The Rust verifier fails on honest proofs when a fixed column is opened at two rotations, or at none

- **Found by:** proving that the contract and the Rust verifier read a proof's values in the same
  order and number (task S1 of the algebra, 2026-12-22).
  1. The two reading orders were written out in Lean. They are equal only if every fixed column
     that is no simple selector is opened once, so the theorem needed that as a hypothesis:
     `CountsAgree`.
  2. The hypothesis was evaluated on the 23 recorded keys. 22 satisfy it, `ethereum-signature`
     does not.
  3. The Lean port of the verifier, run on that key, stopped at the port of `verifier.rs:410`. It
     keeps Rust's panics, with their source lines.
  4. The Rust source showed the cause: the prover counts openings, the verifier counts columns.
  5. The real Rust was run on an honest proof and panicked at the predicted line; a control
     circuit verified.
  6. The recorded contract alone does not show it: contract and prover agree with each other. The
     upstream report was found only afterwards.

This is a bug of the native verifier (`midnight-proofs`), not of the contract.

- **Prover:** `proofs/src/plonk/prover.rs:861-876` writes one evaluation per fixed **query** whose
  column is no simple selector.
- **Verifier:** `proofs/src/plonk/verifier.rs:398-401` reads `num_fixed_columns -
  num_simple_selectors` evaluations, one per **column**, then inserts a 1 for each query of a simple
  selector (`:408-412`). The two counts agree only when every such column is queried once.
- **Contract:** the generator counts queries (`proof_evaluation_counts.json`: 28 for this circuit).
- **When it matters:** any circuit that queries a fixed column at two rotations. Of the 23 recorded
  keys, one does: `ethereum-signature` (44 queries of 38 columns, 16 simple selectors; the prover
  writes 28, the verifier reads 22). Six columns are queried at rotations 0 and 1.
- **Reproduced:** prove, then verify, with midfall's own code: the verifier panics at
  `verifier.rs:410` with "insertion index (is 24) should be <= len (is 22)". The control circuit
  verifies. Program, command and output: `corpus/native-verify/README.md`. The Lean port of the
  verifier had predicted the panic and its line.
- **Origin:** the lines come from commit `392d7d07` ("Linearize prover and verifier", #190), which is
  upstream code.
- **Upstream: reported and fixed** (looked up 2026-12-22). Issue `midnightntwrk/midnight-zk#355`
  (2026-04-27) shows the same example and the same panic; PR `midnightntwrk/midnight-zk#356`, merged
  the same day as `fd368e63`, reads one evaluation per fixed query. The pin `33281c58` does not
  have the fix.
- **Effect on the theorem:** for such a key the Reference accepts nothing, while the contract reads
  the layout the prover writes. The equivalence would be false, so the certified generator has to
  refuse the key (condition `CountsAgree`). The deployed Nightfall configuration is not concerned: its
  27 fixed columns are queried once each.
- **Suggested change:** read one evaluation per fixed query that is no simple selector, as the prover
  writes them. No proof that verifies today changes.
- **A column never opened (2026-12-23).** The same counts differ the other way when a fixed column
  that is no simple selector has no query at all: the verifier reads one evaluation more than the
  prover writes, and rejects every honest proof when it prepares (`probe-unused-fixed` in
  `corpus/generated`; the Rust contract accepts the proof). `CountsAgree` refuses such a key as well.
  **Found by:** the first reduction of the generated key of finding F40 left a fixed column unread;
  the Lean planner refused the key with `countsAgree`, and a probe key with one unread column gave
  Rust's verdicts above.

### A6. The contract cannot take an honest proof when key generation lowers the degree below the domain's

- **Where:** `proofs/src/plonk/keygen.rs:247` makes the evaluation domain from the degree of the
  constraint system as configured. Key generation then rebuilds the gates in
  `replace_selectors_with_fixed` (`plonk/circuit.rs:2204-2259`) with the operators `*` and `+`, and
  `*` turns a product with the constant zero into zero (`circuit.rs:1416`). The key's `cs_degree`
  is computed after that, and can be lower than the degree of the domain.
- **What:** the pinned prover and verifier take the number of quotient limbs from the domain
  (`quotient_poly_degree`); the Rust generator takes it from the key's degree (`cs_degree - 1`,
  `lowering/protocol/mod.rs:348-352`). The contract expects one limb fewer than the prover writes.
- **Effect:** the verifier accepts the honest proof, and the contract can never accept one: Rust's
  own `repack_proof` fails on it (a length mismatch of 48 bytes, one G1 point). No proof is accepted
  wrongly.
- **When it matters:** a gate with a product by the constant zero. A circuit written with the
  operators never has one, because `*` drops it already; it takes an expression built by its
  constructors. The smallest case is `probe-zero-product` in `corpus/generated`: the gate
  `s0*(0*a0*a0*a0 + a0 - a1)` at `k = 5` gets a domain for degree 4 and a key of degree 3. 1 of the
  370 generated keys has it (seed 276).
- **Found by:** widening the test of Rust against the port to generated keys (PLAN §3, decision 127). On seed
  276 the program that runs Rust's pipeline panicked in `repack_proof`, and the Lean check of the
  recorded facts (`extended_k`, `quotient_poly_degree`) failed; the key was reduced by hand.
- **Lean:** the third clause of `CountsAgree` compares the two counts, so the Lean generator refuses
  such a key. The corpus reader hid the difference (H9); with it fixed, the class leaves the two
  keys out.
- **Suggested change:** in the Rust generator, take the number of limbs from the domain, as the
  verifier does; or in key generation, make the domain after the gates are rebuilt.

## B. Same verdict, but worth making explicit

### B1. `x = 0`, `x3` equal to an opening point, zero in `f_eval`

- **Found by:** the same comparison as A1. `x = 0` was first listed as a fourth difference,
  because Rust groups opening points by value and the contract by a fixed plan; reading on showed
  that both sides reject.
- Both sides reject: the contract through `scalar_inv` reverting on zero, Rust through
  `DuplicatedQuery` (`proofs/src/poly/kzg/utils.rs:57-59`) or an `unwrap` panic
  (`proofs/src/poly/kzg/mod.rs:479`).
- At `x = 0` that is true when some polynomial is opened at two rotations, which every key with a
  permutation or a lookup has. Without one, Rust goes on, and may form fewer point sets than at
  other challenges. The certified generator refuses such keys (`PointSetsFixed`). Found by the second
  audit of the port (2026-12-22), reading `construct_intermediate_sets` for this case.
- In `f_eval` the contract inverts one product per point set and Rust inverts each factor; both
  fail exactly when some factor is zero.
- **Suggested change:** an explicit early revert on `x = 0`.
- Rust compares `Linear` commitments by value (`proofs/src/poly/query.rs:129`). Two cannot coincide:
  one is made per verification (`plonk/linearization/verifier.rs:96`, the only call of `new_linear`),
  and a `Linear` never equals a commitment of another kind (second audit, 2026-12-22).

### B2. Point validation is indirect

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21): the point reader checks the coordinates' range and nothing else, so the
  reader looked for where the curve and subgroup checks happen.
- The contract checks coordinate range when it reads a point, not curve or subgroup membership.
  Every caller point later reaches G1MSM (`0x0c`) or the pairing; G1ADD (`0x0b`), which does not
  check the subgroup, only ever receives MSM outputs.
- A generation-time check enforces this for proof points
  (`src/lowering/kzg/mod.rs:602-619`).
- **Relies on:** the precompile checking the subgroup for every MSM term, including terms with a
  zero scalar. That is in the EIP, not checked in this repository.
- **Effect on the proof:** one obligation per caller point, and the assumption must be stated in
  the precompile hypothesis.

### B3. Accumulator validated before the instance range check

- **Found by:** the inventory of the generator's blocks for the specification (2026-12-21), by
  listing the blocks in execution order: the accumulator block comes before the test `< r` of the
  instances.
- `validate_public_accumulator` runs (`verifier/VkLoading.yul:116-132`) before instances are
  checked to be below `r` (`verifier/TranscriptProofParser.yul:63`, `68`), so accumulator scalar
  words reach G1MSM unchecked. Every such input still reverts later.
- **Suggested change:** range-check first, so the agreement does not depend on a deferred revert.

### B4. Pairing result tested by its low bit

- **Found by:** reading every precompile call site to see what happens when a call fails (the
  audit in G1, 2026-12-21). The last line of `ec_pairing` masks the result instead of comparing it
  with 1.
- `ec_pairing` ends with `ret := and(ret, mload(scratch))` (`verifier/AssemblyHelpers.yul:227-231`).
  With `ret` equal to 1 this keeps bit 0 of the precompile's output word, so any odd word counts
  as "pairing holds", not only the word 1.
- No effect with a conforming precompile, which returns exactly 0 or 1.
- **Effect on the proof:** the meaning of this block says "bit 0 of the output is 1". That it
  means "the pairing product is one" comes from the precompile hypothesis.
- **Suggested change:** `eq(mload(scratch), 1)`.

### B5. Identity flag makes the coordinate words free

- **Found by:** the study of how accumulators are encoded in Rust and in the contract, made to
  write the Reference decoder (`accumulator-study.md`, 2026-12-21).
- In the point-and-scalar layout, when a side's identity flag is 1 the contract does not look at
  its four coordinate words (`verifier/AccumulatorHelpers.yul:176-187`). The circuit allows the
  same ("the values of `x` and `y` are irrelevant and can be anything",
  `circuits/src/ecc/foreign/ecc_chip.rs:167-169`). Rust's encoder always writes the encoding of
  `p - 1` there.
- So one accumulator has many encodings as public inputs, and a prover can choose among them.
  Harmless for the verdict. It matters to an application that hashes the public inputs or uses
  them as an identifier.
- **Effect on the proof:** none. The Reference reads a flag of 1 as the identity whatever the
  coordinate words (SPEC.md §2.3).
- **Suggested change:** require the canonical words when the flag is 1, in the circuit and in
  the contract.

### B6. The verifier does not check the key representation or the decider

- **Found by:** the same study as B5, when asking which Rust function the Reference verdict should
  correspond to.
- Rust's `verify_final` checks that the instance's key representation is the verifying key's and
  that the application's decider accepts the state (`aggregation/src/ivc/verifier.rs:119-125`).
  The contract checks neither.
- By design: the contract's own comment says application contracts must bind the meaning of the
  instances, "expected IVC outputs" included.
- **Effect on the proof:** none. The Reference verdict is the proof check and the accumulator
  check, not `verify_final`. Listed so that nobody reads the theorem as covering `verify_final`.
- **Two more functions outside the claim (2026-12-23).**
  - `zk_stdlib::verify` with a committed instance that is not the identity
    (`zk_stdlib/src/lib.rs:1804-1832`): the Reference has the identity in that column (`[[1]]` in
    `Midfall/Reference/Verdict.lean`).
  - `zk_stdlib::batch_verify` (`lib.rs:1837`): several proofs in one check.
  - **Found by:** the fourth review, which asked of each public Rust function that verifies a proof
    whether `Reference.Accepts` is its verdict. This entry had `verify_final`; the design document
    had none of the three. No fault was found in what `Reference.Accepts` means.
  - **Fixed by (2026-12-23):** `design/04-objects.tex` and `05-statements.tex` name the three now.

### B7. The final `return true` is unconditional

- The verifier ends with `if iszero(success) { revert(0, 0) }`,
  `success := ec_pairing(success, …)`, `mstore(RETURN_MPTR, 1)`, `return(RETURN_MPTR, 0x20)`
  (`verifier/FinalPairing.yul`, the last lines; deployed contract lines 3484 to 3492). The value
  of `success` after `ec_pairing` is never tested, and the returned word is the constant 1.
- This is correct today for two reasons that sit in different places: the guard before the call
  rejects any earlier failure, and `ec_pairing` reverts by itself when the pairing fails. But
  `ec_pairing` begins with `ret := success` and `if iszero(ret) { leave }`: called with
  `success = 0` it returns quietly. Without the guard, a failed MSM or addition would end in
  `return true`.
- **Found by:** prototype round 4a. With the guard removed, the static check refuses the code
  with "return while an earlier failure is untested". With the guard, it accepts.
- **Effect on the proof:** none; `failure_monotone` covers it as the code stands.
- **Suggested change:** return the flag (`mstore(RETURN_MPTR, success)`) or test it after the
  call, so that the last line does not depend on two earlier ones.

## C. Things that make the contract harder to prove than it needs to be

### C1. `staticcall(gas(), ...)` on every precompile call

- **Found by:** the survey of verified Yul compilers at the start of the project (2026-12-21): one
  of them rejects `gas()`. It then showed that completeness depends on the gas left at each call.
- Completeness then depends on the gas remaining at each call. A literal gas argument per call
  site would turn "enough gas" into a fixed inequality, and would allow verified Yul compilers
  that reject `gas()`.

### C2. Memory regions reused across phases

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21), from the memory map: several regions start at the same address, so the
  usual "all regions are disjoint" invariant is not available.
- The transcript buffer, the PCS pairing scratch and both return frames start at `0x80`; the
  accumulator batch frame is at `0x100` and the final pairing frame at `0x300`, inside the
  transcript buffer; batch-inversion scratch shares bytes with the selector buckets; the final MSM
  frame shares bytes with the quotient state (`src/lowering/layout/memory.rs:581-939`).
- **Effect on the proof:** no global "all regions are disjoint" invariant exists. The design
  tracks which slots are live (SPEC.md §5.2).
- **Suggested change:** disjoint regions, paid for in memory-expansion gas.

### C3. Two layout fixpoints with iteration caps

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21), by following how `VK_MPTR` is computed: the loops stop at a fixed count
  and then panic.
- `src/lowering/vk.rs:363-379` iterates on `VK_MPTR` at most three times, then panics.
- `src/lowering/vk.rs:182-222` iterates on the quotient payload reservation at most eight times,
  then panics. Bytecode operand widths depend on addresses, which depend on the payload length.
- Neither has a termination argument in the code.
- **Effect on the proof:** the coverage theorem must show convergence for every supported input.

### C4. Fixed-size windows

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21) and the inventory of the generator's blocks for the specification
  (2026-12-21), when collecting the limits of the supported class.
- At most 28 distinct rotations, 65 commitments in a point set, 56 evaluations over all sets
  (`src/lowering/layout/mod.rs:564-568`; checked at `layout/memory.rs:998-1021`). These are bounds
  in the supported class.

### C5. On-chain quotient certificate hash

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21), when asking what the on-chain hash check protects against.
- `verifier/VkLoading.yul:82-89` compares a header word with a constant. The verifying key is
  already pinned by code hash, so the check detects drift between generator runs and adds no
  protection against a proof. See also F7.

### C6. Interpreter stack checked offline only

- **Found by:** the inventory of the quotient and opening code for the specification (2026-12-21):
  the interpreter has no stack test at run time. The later points of this entry came from
  modelling the interpreter in Lean and from decoding the deployed program.
- The quotient interpreter does not check stack underflow at run time
  (`quotient_numerator/QuotientNumeratorBlock.yul:162-1192`). Safety rests on the offline
  `validate_quotient_program` (`src/lowering/quotient_numerator/vm/mod.rs:1955-2207`) and on the
  code-hash pin.
- **Effect on the proof:** the interpreter theorem needs a well-formedness hypothesis on the
  bytecode, discharged for what the generator emits.
- **The offline check covers the stack only** (generator inventory, 2026-12-21). It takes the
  bytes alone (`vm/mod.rs:1955`), so it cannot compare a constant's slot with the length of the
  constant table, a native index with the number of native blocks, or a memory operand with the
  layout. An out-of-range constant slot would read another word of the key without an error.
  Well-formedness in the Lean port includes these ranges.
- **How the proof uses it (2026-12-21; PLAN.md §3, decision 47).** The interpreter is checked
  like any other code, with the program known to the check. Well-formedness is a Boolean that
  the Lean generator computes and fails on. It adds one condition that Rust has no check for:
  every address the program reads is a slot that earlier code wrote. If the Lean generator
  ever fails on it for an input the Rust generator accepts, the bytecode compiler emitted an
  address nothing wrote, and that is a finding for section F.
- **Run-time guards exist on other branches, not at the pin** (read 2026-12-21). Commits
  `1b300717` ("Bound-check quotient VM operands at build time and harden the interpreter")
  and `16333b9b` add guards on the stack pointer, the constant index and the native
  boundary, and a failure helper `q_program_fail()`. They are on `formal/baseline`,
  `origin/hold/ST.1` and `origin/v2/bundle`; neither is an ancestor of `33281c58`. The
  deployed Nightfall verifier has none of them.
- **Which arms the deployed verifier has** (read 2026-12-21, corrected 2026-12-22): eleven of
  the template's 31, pruned by `op_usage`: `push_mem_u16`, `add`, `neg`, `mul_const_u8`,
  `add_mem_u16`, `mul_mem_u16`, `modarith7`, `native_permutation`, `native_lookup`,
  `native_identity`, `fold_selector`.
- **What the deployed program does** (decoded 2026-12-22 from the deployed key contract):
  101 instructions in 4,559 bytes. It satisfies the stack discipline, never spills more than
  one word, and ends with nothing on the stack. Every value is consumed by `fold_selector`;
  no native arm discards a live value. `modarith7` never uses its pairwise group.
- **Four arms accept a missing operand silently** (read at the pin, 2026-12-22). `neg`,
  `mul_const_u8`, `add_mem_u16` and `mul_mem_u16` update `q_top` in place and neither read
  nor set `q_has_top`. Run with no live value they compute on the reset top (zero) and
  continue. The code stays memory-safe, so nothing reverts. Only the offline validator stands
  between a compiler bug of that kind and a wrong quotient.

### C7. The main fold stores the accumulator twice

- **Found by:** writing the interpreter's arms in Lean (2026-12-21): `fold_main` needed two stores
  where the meaning needs one.
- `fold_main` does `mstore(N, mulmod(mload(N), y, r))` and then
  `mstore(N, addmod(mload(N), q_eval, r))`
  (`quotient_numerator/QuotientNumeratorBlock.yul:1130-1140`). One store of
  `addmod(mulmod(mload(N), y, r), q_eval, r)` gives the same word and saves a store and a
  load per identity. `fold_selector` has the first store alone, so the split is not needed
  there either. Not changed: the output must match the pin.

### C8. The transcript tests `success` twice

- **Found by:** writing the builder of the transcript segment (2026-12-21), which had to say where
  `success` changes: nothing assigns it between the two tests.
- `TranscriptProofParser.yul:68` reverts when `success` is zero, right after the instance
  loop. Line `:420` tests it again at the end of proof parsing, with a comment saying that it
  carries failures from the instance reads.
- Nothing between the two assigns `success`: its only assignment in the partial is `:63`,
  inside the instance loop. In the deployed Nightfall verifier these are lines 966 and 1232,
  with no assignment in between.
- The second test can go. Kept by the Lean generator, for byte identity.

### C9. Seventeen multiplications by one in the deployed quotient program

- **Found by:** decoding the deployed quotient program for the interpreter prototype: 17
  `mul_const_u8` stand directly before a fold. The quotient compiler inventory explained why, and
  the constant was then read from the key contract: it is 1.
- The compiler does not remove a unit factor: a simple selector becomes the constant 1, so a
  gate `q * body` that matches no fused shape ends with a multiplication by 1
  (`quotient_numerator/vm/mod.rs:2378`, `:1679-1710`, `:2679`; compiler inventory, finding 4).
- **Measured on the deployed Nightfall program** (decoded from the key contract, 2026-12-22):
  20 `mul_const_u8` instructions; 17 of them come directly before a `fold_selector`, and all
  17 multiply by constant slot 0, whose value is 1. The other three multiply by large
  constants.
- Cost per verification: 17 trips through the dispatch loop with one `mload` and one `mulmod`
  each. Removing them changes the program bytes, hence the key contract and its code hash.
- The Lean compiler reproduces them, for byte identity.

## D. Generator structure

### D1. Identities are printed as Yul text and parsed back

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21): the path of the permutation, lookup and trash identities goes from an
  expression to text and back.
- Permutation, lookup and trash identities are emitted as strings and re-parsed into the quotient
  expression tree (`src/lowering/quotient.rs:911-919`). Building the tree first and printing it
  once would remove a parser from the generator.

### D2. G1 generator assumed, not checked

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21), when listing what the key contract contains and where each value comes
  from.
- `src/lowering/vk.rs:69-72` hard-codes `G1Affine::generator()` and assumes it equals
  `params.g[0]`. A check at generation time would turn the assumption into a failure.

### D3. Native-gate choice made by counting substrings

- **Found by:** mapping the generator's code emission for the proof design (2026-12-21); extended
  by the porting inventory, which looked for every decision taken on text.
- The knapsack that picks natively compiled gates estimates gas by counting occurrences of
  `mload(`, `mulmod(` and similar in a dummy Yul block (`src/lowering/quotient.rs:617-640`).
  Other text-level decisions: a subexpression cache keyed by strings
  (`quotient_numerator/yul_emit.rs:1113-1122`), a peephole matching literal coefficient strings
  (`quotient.rs:1146-1274`), helper inclusion by substring search (`quotient.rs:93-118`).
- Correctness does not depend on them, but byte identity forces the Lean generator to reproduce
  each one exactly.
- One more, where correctness could depend on it: the interpreter's arms for the three native
  opcodes are printed only when the opcode is used and the callback text is not empty
  (`quotient_numerator/QuotientNumeratorBlock.yul:1047`, `:1073`, `:1098`). If the two ever
  disagreed, every proof would revert at the default arm. Not confirmed reachable. The Lean
  port carries the flag as data.

### D4. The printed text depends on template mechanics

**Found by** reproducing pieces of the deployed Nightfall verifier byte for byte from a syntax tree
(2026-12-21; SPEC.md §9). None changes behaviour. Each is something the Lean generator has to
carry as data to be byte-identical, and something a formatter pass in the Rust generator would
remove.

- **One number, four spellings.** Template constants go through a filter that pads to an even
  number of hex digits (`0x0780`, `0x00`); Rust-built strings use `{:#x}` (`0x780`, `0x100`);
  some literals are decimal (`32`, `128`); some are Solidity constant names (`FR_MODULUS`).
  The same value appears in several spellings a few lines apart.
- **A comment glued to a closing brace** (Nightfall line 1335: `}`, twelve spaces, `// ====`).
  It is the first line of the next template, pulled up by whitespace trimming (`{%-`).
- **A partial's first comment line is indented four spaces more than the rest** (lines 317,
  1315): the include inherits the indentation of the include tag for its first line only.
- **Lines holding only spaces** (lines 37, 251, 803, 808, 1605, 3487).
- **Two spellings of an empty block** in `for` headers: `{}` (line 484) and `{ }` (line 1608).
- **Four layouts of `for`**, including one whose post block spans two lines aligned by two
  spaces (lines 1289 to 1297).
- **Call arguments padded with spaces to align them** in `ec_pairing` (lines 539, 540).
- **A local variable in upper case** (`Q_EVAL_CPTR`), next to constants in upper case. A
  reader cannot tell a constant from a variable by its name.
- **No newline at the end of the file.**

Added with the transcript segment (2026-12-21; lines 899 to 1232 of the deployed verifier
are now printed from a plan record and compared byte for byte):

- **Which blank lines are printed follows from the trim markers.** The blank template line
  in front of every optional section is eaten by that section's `{%- if`
  (`TranscriptProofParser.yul:141`, `:171`, `:194`, `:242`, `:355`). So there is no blank
  between deployed lines 991 and 992, 1011 and 1012, 1030 and 1031, 1042 and 1043, 1089 and
  1090, 1176 and 1177, while sections that are always present are separated by one. Changing
  one `{%-` to `{%` changes the output.
- **The four extra spaces again** on the first line of this partial (line 899) and of the
  next (line 1234), from the include tags at `contracts/Halo2Verifier.sol:115` and `:117`.
- **Loops that cannot run are printed.** The helper loop of a lookup is not guarded by its
  count (`:207`), so a lookup with no helper prints a loop over `add(proof_cptr, 0x00)`.
  The same holds for the quotient loop, an advice phase with no column and the instance
  loop with no instance. Read in the template; the deployed file has no such case.
- **A count in decimal next to its byte length in hex** (`19` at `:53`, `0x0260` at `:56`),
  and the word sizes typed as literals in some statements (`:42-45`, `:58`) and taken from
  `template_constants` in others.
- **One squeeze passes an expression** where all others pass a constant name: a user-phase
  challenge is stored at `add(CHALLENGE_MPTR, …)` (`:127`).

### D5. Lookup sections guarded by two different expressions

- **Found by:** writing the builder of the transcript segment (2026-12-21): the port needed one
  condition where the template has two.
- The multiplicity section is printed when `num_lookups != 0`
  (`TranscriptProofParser.yul:142`); the helper and accumulator section when
  `lookup_h_plus_acc != 0` (`:195`), which is the sum of the per-lookup chunk counts plus
  `num_lookups` (`src/lowering/artifacts.rs:134`).
- The two are equivalent because `num_lookups` is the length of the chunk list
  (`src/lowering/protocol/mod.rs:346`). The render model stores both as separate public
  fields, and its test fixtures set them separately (`render/models.rs:1035`, `:1076`).
- The Lean plan record has one list and derives the count from it.

### D6. Nobody checks the setup's secret point

- **Found by:** a review of the design (2026-12-22). To run the meaning of a whole contract on a recorded
  proof, the reviewer needed the pairing, and computed it with the secret of the test setup, which is
  in `corpus/pin-outputs/*/params.json`. So a contract had been generated, and all the theorems hold of
  it, although anyone who reads this repository can forge proofs for it. A search then found no word
  about this in the specification, and a fix in Rust on another branch (`4ec6baa1` on
  `origin/v2/bundle`).
- **What:** the key contract contains `-s·G2`, where `s` is the secret of the setup. It comes from the
  file that the generator is given (`src/lowering/vk.rs:75`). The generator does not look at it, and
  `scripts/ensure_srs_assets.sh` downloads that file without comparing a digest.
- **Effect:** with a setup whose secret is known, the last pairing equation can be solved for the last
  point of the proof, whatever the rest of the proof says. The Rust verifier, given the same setup,
  accepts such a proof too. The theorems compare the contract with that verifier, so they hold, and say
  nothing about this.
- **Seen:** `midfall-deployed-key --setup` names the setup of a key contract. The deployed Nightfall
  contract has the point of the Filecoin ceremony, as recorded in `corpus/conformance/poseidon`.
- **What is done (PLAN §3 decision 103):** `tools/release.py` refuses every setup but two. The two
  points were compared with files recorded in this repository, not with what the ceremonies published.
- **Better:** compare the two points with the ceremonies' own transcripts, once; check the digest of a
  setup file after the download.

## F. Generator bugs and hazards

### F1. Lagrange denominator table is not in the memory layout

- **Found by:** mapping the generator's memory layout for the proof design (2026-12-21). A proof
  needs every written word to belong to a region, and this table had none. A second pass was asked
  to confirm or refute it; it did the arithmetic and found the threshold of 175 words.
- **What:** `verifier/Lagrange.yul:19-33` writes `num_instances + |rotation_last| + 1` words (one
  more when there are no instances) starting at `X_N_MPTR`, word 26 of the theta window. The
  layout registers only words 0 to 52 of that window (`src/lowering/layout/memory.rs:674-680`) and
  nothing for the table.
- **When it bites:** `num_instances + |rotation_last| >= 175`, so from 168 instances upward. No
  bound exists in `GeneratorConfig`, `try_new`, `validate_generator_invariants` or
  `VerifierMemoryLayout::validate`.
- **Effect:** the table overwrites `q_eval_cptr_slot` (word 201), then `g1_identity` (209-212),
  then `decoded_evals`. The contract then rejects honest proofs. No path to accepting a bad proof
  was found.
- **Decided (2026-12-22, PLAN §3 decision 90):** the Rust generator is not changed. The Lean
  generator refuses a key whose table does not fit (`PlanError.lagrangeTable`). The first plan, to
  move the later slots up for such keys, was dropped before it was built.
- **Consequence:** the Rust generator keeps emitting broken contracts from 168 instances upward.
- **Further evidence (2026-12-21):** the scratch area for the batch inversion of this same table
  is sized from the table's length (`src/lowering/layout/memory.rs:1041-1059`), so the length was
  known to the layout code; only the table itself was left unregistered.

### F2. `selector_accumulators` has the wrong lifetime label

- **Found by:** the pass that verified F1 (2026-12-21), by comparing each region's lifetime label
  with where the code reads and writes it.
- Labelled `Phase(PcsFinalMsm)` (`src/lowering/layout/memory.rs:767-773`) but written in the
  quotient phase and read through to the final MSM. Latent today because nothing else is placed on
  those bytes.
- More generally, a lifetime is one phase label with no order: nothing ties it to where the
  templates read and write, and the validator cannot see a write that was never registered.

### F3. Linearization trace scratch is not in the layout

- **Found by:** the pass that verified F1, by looking for other writes with no region.
- `verifier/QuotientAndLinearization.yul:102-121` writes `(nq + nsel) * 0xa0` bytes after the
  selector buckets with no region reserving them. Trace builds only.

### F4. A drift check that compares a value with itself

- **Found by:** the pass that verified F1, when checking what the layout's own tests would catch.
- `src/lowering/plan.rs:253-259` compares `kzg::memory_requirements` with the same function called
  again on the same inputs.

### F5. Lagrange code assumes two negative rotations

- **Found by:** the inventory of the generator's blocks for the specification (2026-12-21), by
  asking what the Lagrange block needs from the key. Confirmed later in part: a Lean plan with one
  rotation is accepted by the check, so the check does not protect against it.
- `verifier/Lagrange.yul:49-69` assumes `num_neg_lagranges >= 2`. With one, the instance loop
  would start at the wrong slot. Midnight's `rotation_last` makes this unreachable today, and no
  generation-time check states it.

### F6. Pairing-batch domain tag is 29 bytes

- **Found by:** the inventory of the generator's blocks for the specification (2026-12-21): the
  tag's hex digits were counted, because the Lean meaning uses the exact literal.
- `PAIRING_BATCH_DOMAIN_TAG_HEX` (`src/lowering/layout/mod.rs:149-150`) has 58 hex digits. The
  stored word is three zero bytes, the tag, then eight zero bytes, which contradicts the
  "right-padded" comment. Harmless, since the tag is local to the verifier.

### F7. Executed quotient code and certified expression are built separately

- **Found by:** the inventory of the quotient and opening code for the specification (2026-12-21),
  by following the inline code and the certificate back to their sources: they do not share one.
- For inline and native gates, the Yul that runs comes from the evaluator's text lines, while the
  expression that enters the certificate hash is built by `quotient_expr_from_expression`
  (`src/lowering/quotient.rs:754-760`).
- For permutation, lookup and trash, the certified expression is re-parsed from evaluator text
  (`quotient.rs:815`, `832`, `858`), while the code that runs is a separate structured block.
- Nothing cross-checks either pair. The on-chain certificate hash therefore commits to a
  description of the identities, not to the code that evaluates them.
- **What the formalisation does about it:** the block lemmas are about the code that runs.

### F8. Accumulator fixed bases sorted by name string

- **Found by:** the inventory of the quotient and opening code for the specification (2026-12-21),
  by asking what fixes the order of the fixed bases.
- `src/lowering/artifacts.rs:187` sorts the fixed bases by their names, so
  `self_vk_fixed_com_10` comes before `self_vk_fixed_com_2`. This is right only if the circuit
  side orders its fixed-base scalars the same way. Not checked against the circuit code.

### F9. Dead lookup branch that would be wrong if reached

- **Found by:** the inventory of the quotient and opening code for the specification (2026-12-21),
  by comparing each branch of the lookup block with the Rust verifier.
- The `k == 0` branch of the native lookup block emits 0 where the Rust verifier would produce
  the helper value (`src/lowering/quotient.rs:1598-1608`). Unreachable, because chunks are never
  empty (`proofs/src/plonk/logup.rs:328-329`).

### F10. No code-size check at generation

- **Found by:** the inventory of the quotient and opening code for the specification (2026-12-21),
  when listing every way the generator can refuse an input: a size limit is not among them.
- Nothing checks the EIP-170 limit on the emitted verifier. Only a test helper lifts the limit
  (`src/evm.rs:521`). A key with a large inline quotient can produce a contract that cannot be
  deployed.

### F11. Precompile smoke test omits modexp

- **Found by:** the inventory of the generator's blocks for the specification (2026-12-21), by
  comparing the smoke test with the list of precompiles the contract calls.
- The constructor's smoke test covers MCOPY, G1ADD, G1MSM and the pairing
  (`verifier/PrecompileSmoke.sol:3-54`), not `0x05`.

### F12. Challenge truncation is a build switch that the contract does not record

- **Found by:** the first reading of the generator, its templates and the Rust verifier, before
  the design (2026-12-21): `x3` is truncated under a cargo feature. Writing the generator's input
  type for the statements then showed that the setting is recorded nowhere in the output.
- Whether the verifier truncates `x3` and the powers of `x1` and `x4` to 128 bits is decided by
  the cargo feature `truncated-challenges` of the generator crate
  (`src/lowering/artifacts.rs:117`, `275`; `Cargo.toml:60-76`). It is not part of the
  generator's input, and nothing in the verifier or the key contract says which setting was used.
- `Cargo.toml` says a mismatch with the prover's setting "silently produces invalid pairings".
  The effect is that every proof is rejected, so this is a completeness hazard, not a soundness
  one. The deployed Nightfall contract was built with the feature on.
- **In the certified generator:** truncation is a field of the render options, and the Reference
  verifier's features are read from the same field (SPEC.md §2.3).
- **Suggested change:** make it an explicit input in Rust as well, and bind it into the key
  digest so a mismatch is detected rather than silent.

### F15. A template path uses a variable that is not declared on that path

- **Found by:** the porting inventory of the Rust generator (`generator-inventory.md`,
  2026-12-21), by checking that each variable a template branch uses is declared on that branch.
  The template line was read again by the coordinator.
- `AccumulatorHelpers.yul:375` reads `rhs_scalar_ptr`. The variable is declared at `:333`, inside
  `{% if expected_acc_has_carried_scalars %}`. Line 375 is the other branch of the same
  condition, printed when there are fixed bases and no carried scalars. The printed Yul would
  not compile.
- Unreachable today: no carried scalars means a point-pair accumulator, and
  `fixed_scalar_count` rejects a point pair followed by a tail (`src/api.rs:198-213`), so the
  list of fixed bases is empty.
- **Lean generator:** the branch is not ported. Coverage does not need it, since the supported
  class has no such input.

### F16. Default diagnostics come from build features

- **Found by:** writing the generator's input type for the statements (2026-12-21): every option
  needed an explicit value, and this default comes from the build.
- `RenderDiagnostics::default()` takes `trace` and `gas_checkpoints` from the cargo features
  the crate was built with (`src/api.rs:469-478`). A caller that uses the default in a build
  with tracing enabled prints trace code into the contract.
- Same class as F12: the build decides what the contract is, and the contract does not record
  it. **Lean generator:** both are explicit fields of the input, fixed to off in v1.

### F17. Two low frames are placed by a size and a literal, and share one word

- **Found by:** the porting inventory of the Rust generator (`generator-inventory.md`,
  2026-12-21), by asking which addresses move when the layout base moves, the fix chosen for F14.
- The final pairing frame starts at `FINAL_PAIRING_SCRATCH_START`, defined as the size
  `PAIRING_TWO_PAIR_BYTES` (`src/lowering/layout/mod.rs:92`). The accumulator batch frame
  starts at the literal `0x100` (`:147`). Neither is written from `LOW_MEMORY_SCRATCH_START`.
- The batch frame is `[0x100, 0x320)`: its length is defined as `0x300 - 0x100 + 0x20`
  (`src/lowering/layout/memory.rs:42-43`). The final frame starts at `0x300`. They share
  `0x20` bytes, which is correct only because they are used one after the other.
- `ACC_MSM_MIN_SCRATCH_BYTES = 0x7000` (`layout/mod.rs:82`) is an address used as a floor,
  named as a size.
- **Why it matters:** moving `LOW_MEMORY_SCRATCH_START` alone, as a fix for F14, would leave
  both frames where they are. **Lean generator:** every low address is the base plus the
  offset it has at the pin (SPEC.md §9.1).

### F18. `degree - 2` with no guard in the permutation chunk count

- **Found by:** the porting inventory of the Rust generator (`generator-inventory.md`,
  2026-12-21), by looking for arithmetic that can fail.
- `permutation_chunk_len = cs_degree - 2`, then `div_ceil(permutation_chunk_len)`
  (`src/lowering/protocol/mod.rs:334-338`). For a degree of 2 this divides by zero; below 2 the
  subtraction underflows.
- Probably unreachable: the constraint system's degree is at least 3 when it has a permutation.
  The Reference states it as `3 ≤ csDegree` in the key's well-formedness.
- **Lean generator:** refuses the input with an error.

### F14. The memory layout starts where solc puts spilled stack variables

**It concerns the compiled bytecode, which the theorems do not reach. Measured 2026-12-21: the
deployed Nightfall verifier shares memory with solc's variables, and the two never collide. Block size 64
was tested on 2026-12-22, with the same result.**

**The hazard**

- Both assembly blocks of `verifyProof` are marked `assembly ("memory-safe")`
  (`templates/contracts/Halo2Verifier.sol:74`, `:95`). The body writes fixed addresses from
  `TRANSCRIPT_MPTR = 0x80` upward and never reads the free memory pointer.
- Solidity allows a memory-safe block fixed scratch below `0x40`, and memory at or after the
  free memory pointer's value when the block starts. So the annotation is true only if the
  pointer is `0x80` at that point.
- The annotation is what lets solc's via-IR optimizer move stack variables into memory. It
  reserves their slots upward from `0x80` and sets the pointer above them. The contract does not
  compile without the annotation (`docs/architecture/MIGRATION.md:345`; the test
  `generated_heavy_assemblies_keep_memory_safe_for_via_ir`).
- When solc reserves anything, its variables and the verifier's data share bytes. Only the
  order in which the two happen to use them keeps them apart.
- **Known in the repository and fixed on other branches, not at the pin.** Commits `6333673`
  (2026-07-19) and `2058d8e` (2026-10-23) move the layout base to `0x1000` and add a guard and a
  build gate. They are on `origin/misc-fixes` and
  `origin/solidity-verifier-wrap-adversarial-suite-and-spec`. Neither is an ancestor of
  `33281c58`, where `SOLIDITY_ALLOCATABLE_MEMORY_START` is `0x80` (`lowering/layout/mod.rs:25`).

**What was measured on the Nightfall verifier** (`Halo2VerifierFee12345B8.sol`, read-only copy)

| | solc 0.8.35 (Nightfall's `foundry.toml`) | solc 0.8.30 (the generator's pin) |
| --- | --- | --- |
| Runtime code begins | `6108e0604052` | `6108e0604052` |
| Reserved for moved variables | `[0x80, 0x8e0)`, 67 slots | the same |
| Slots used on a run | 66, in 479 accesses | the same |
| Collisions | none | none |

Both with via-IR, the optimizer on with its setting `runs = 200` (this is not a number of tests), EVM
version cancun. Binaries from
`binaries.soliditylang.org`, SHA-256 checked against its list, kept in `formal/.toolchain/solc`.

- **The verifier's own use of the reserved window:** the transcript buffer, `[0x80, 0xd60)` at
  its longest; the accumulator batch frame, `[0x100, 0x320)`; the final pairing frame,
  `[0x300, 0x600)`; the return word at `0x80`.
- **Why nothing collides:** the three uses do not overlap in time.

  | Order | Who | Where in the optimized IR | Bytes |
  | --- | --- | --- | --- |
  | 1 | verifier: transcript | lines 238 to 413 | `[0x80, 0xd60)` |
  | 2 | solc: 66 variables of the quotient evaluation | lines 499 to 1101 | `[0xa0, 0x8e0)` |
  | 3 | verifier: batch frame, pairing, return word | lines 1548 to 1614 | `[0x80, 0x600)` |

  The slot at `0x80` holds a loop counter of a quotient-interpreter branch that this key's
  program never takes.
- **How it was checked** (`formal/tools/spillcheck`):
  1. solc's optimized IR is produced twice: as deployed, and with the optimizer's
     `stackAllocation` step off, which leaves every variable on the stack.
  2. Both are run on the same inputs in a small interpreter: three random well-formed proofs
     and one rejected input. Everything visible from outside is equal: the 11 hash inputs, the
     18 precompile inputs, the result.
  3. Each byte remembers who wrote it last. No byte is read by solc's code after the verifier
     wrote it, or the other way round: 0 events.
  4. The split between solc's accesses and the verifier's is checked, not assumed: the
     verifier's 187 accesses in the window equal, in order, all accesses of the unmoved code.
  5. The check has teeth: one planted write over a live slot gives 36 events and a different
     outside view.
  6. Since 2026-12-22: each precompile call fails in turn (18 runs), no event. And a run must end in
     `return true`, or the tool says "not checked". Before, it said "no interference" for a contract
     that had stopped at its first test of the public inputs. That concerned the accumulators with
     two flag words (`ivc-decider`), not Nightfall's; with the flags set, there is no event either.
     Found by the second audit: it planted an overlap in two contracts, and in one it was missed.
     `tools/spillcheck/selftest.py` repeats this, and is one of the gates.
- **Block size 64** (`Halo2VerifierFee12345B64.sol`, read-only copy, 2026-12-22)
  - Its source differs from that of block size 8 in two lines, the name and the key's code hash. So does the
    optimized IR: the hash, twice, and the metadata. The keys are different.
  - The same test, with solc 0.8.35 and 0.8.30: the same numbers as in the table, 0 events.
  - With solc 0.8.35 also 200 more random proofs, and 15 whose accumulator has a coordinate that decodes to 0
    (a branch that random inputs do not reach): 0 events, and the outside view is equal.
  - For 102 random proofs the list of accesses to the window was compared: it is the same for all, address by
    address. This suggests that the accesses do not depend on the data. It does not prove it.
  - What never ran: statements that reject; the branch for a batch inversion of 0, which needs a particular hash
    value and ends in a rejection; arms of the interpreter that this key's program does not use; and
    the getter `AUTHORIZED_VK()`.
- **Limits.**
  - It is a test of executed paths, not a proof.
  - It is run on the optimized IR, the last Yul before code generation, not on bytecode.
  - It compiles the source again, with fixed settings (via-IR, cancun, the standard optimizer
    steps). A deployment with other settings is not covered.
  - The curve precompiles are stubs and the pairing check answers 1, so the accepting path is
    executed with proofs that are not valid.
  - Not executed: guard reverts; interpreter branches this key's program does not take; the
    zero-product branch of batch inversion; the "coordinate equals the modulus" branch of the
    accumulator decoder. None of them is a verifier write inside the reserved window: I read
    each one.

**Second measurement: the Sepolia deployment in the repository**
(`proofs/solidity-verifier/deployments/sepolia/moonlight-wrap`, a historical demo; 2026-12-21).

- The compiled code is the deployed code. With solc 0.8.30, via-IR, 200 optimizer runs and no
  metadata, the runtime is 21,161 bytes and equals the bytes recorded from the chain everywhere
  outside the two 32-byte places of the immutable. EVM version `cancun` and `prague` give the
  same bytes. For Nightfall I have no on-chain bytes to compare with.
- Same reservation: `[0x80, 0x8e0)`, 67 slots, 66 used on a run, 479 accesses.
- Same order of use: the verifier (146 accesses), then solc's variables, then the verifier (41).
  No interference on three accepted inputs and one rejected input; the outside view equals the
  unmoved code's on each.
- Not executed: guard reverts; the two branches that zero a frame for an identity accumulator
  point (they write at `0x6bc0` and above, outside the window); the getter; and the same
  interpreter branch as in Nightfall, the only user of slot `0x80`. If a key's program took
  that branch, the next verifier access to `0x80` is a write (`mcopy(128, 10336, 128)`): read
  in the IR, not tested.

**Verdict.** Neither deployed build is affected. The hazard stays: where solc's variables are
live is decided by the compiler, and nothing in the source controls it. Another circuit,
compiler release or optimizer setting can put a live variable under a verifier write. The
commits above measured reservations of `0xe0`, `0x3c0` and `0x8e0` for other circuits.

**Effect on the proof.** The theorems are about the Yul that the text means. solc guarantees
that meaning only for assembly that keeps the memory-safe promise. For the pinned layout the
promise is not kept, so what covers the bytecode is this test, per artifact (SPEC.md §12.1).

**Fix: in the Lean generator, by your instruction (PLAN.md §3, decision 33).** The Rust generator
is not touched.

- The low regions start at `0x1000` instead of `0x80`: the transcript buffer and return word,
  the accumulator batch frame, the final pairing frame, the constructor's self-test scratch.
  Everything planned after them moves with them.
- The main block and the constructor's self-test begin with a guard that reverts when the free
  memory pointer is above the base. With it the annotation is true whatever solc reserves.
- The pinned layout stays available, to reproduce existing deployments byte for byte.
- **Found by:** drafting the shell model for the statement file, which has to say what state the
  assembly block starts in.

**In the statements since 2026-12-21 (PLAN.md §3, decision 43).** The model used to set the free
memory pointer to `0x80`, which assumed this hazard away. The pointer is now a parameter of the
model, any word, and the statements say what they need of it:

- For the raised layout, `certified_generator` assumes the pointer is at or below the base
  (solc reserved at most `0xf80` bytes). `guard_fails_closed` (proposed) says that above the
  base the contract accepts nothing, so soundness holds whatever solc reserved.
- For the pinned layout nothing is assumed: the pinned code does not read the pointer, and the
  statements hold of its Yul for every value. What they cannot give is the step from the Yul
  to the bytecode, because solc's promise does not cover a block that uses `[0x80, fmp)`. For
  the Nightfall build (`fmp = 0x8e0`) that step remains the test above.

**Three limits of the check, 2026-12-23**

- **The verdict ignores what did not run, and `release.py` did not show it.** `spillcheck.py:232`
  prints the statements that were never executed, and the verdict at line 237 does not depend on them.
  `release.py` kept only the last line of the output, so whoever deployed never saw the list. An
  experiment: `mstore(0x300, 5)` was planted in the interpreter's arm `q_pair_block` of
  `ivc-decider--acc-point-pair`, which no test proof reaches. The tool ended with exit code 0 and
  "VERDICT: no interference on the executed paths."
- **The constructor is not looked at.** `spillcheck.py:141-153` takes only the `_deployed` object. In
  `pin` the constructor's probe writes `[0x80, 0x380)`, and solc's own memory of the creation code is
  there too (`memoryguard(0xa0)`, with the immutable's value at `0x80`). Read in the IR it looks harmless.
  It was not executed.
- **One way to compile.** The tool compiles via-IR, for cancun, with the standard optimizer steps; only
  the path of solc and `--runs` can be chosen. `release.py` accepts any version of solc and does not
  hash the binary. (That other settings are not covered is said above; that nothing pins the version is
  new.)
- **Measured on the corpus**, with solc 0.8.30 and 0.8.35: the free memory pointer is `0x80` for the
  small shapes, and `0xe0`, `0x100`, `0x380` to `0x3e0` and `0x8e0` for others; the largest is `0x960`.
  All are below `0x1000`, the base of the layout `raised`.
- **Found by:** the fourth review, which read `spillcheck.py` and `release.py` with the question what a
  yes rests on, then planted the write in a branch that does not run. The pointer was measured by compiling
  the recorded contracts.
- **Fixed by (2026-12-23), in the tools only, the first two limits:** the rule on unexecuted statements
  (`tools/spillcheck/unrun.py`), a run with the call unknown (`tools/spillcheck/reach.py`), and the run of the
  constructor (`tools/spillcheck/spillcheck.py`). `tools/spillcheck/README.md` has the method and the argument.
  - **Statements that no run executed.** Such a statement counts against the contract, and the verdict is NOT
    CHECKED, unless one of two things holds:
    1. *Its addresses are outside solc's part of memory.* An interval for each address is computed from the text.
    2. *It cannot run with this key.* The code is run once more with everything that depends on the call
       unknown: calldata, gas, the value sent, the success and the answer of every call. What the key fixes is
       known. A decision on an unknown value goes both ways. A statement that this run does not reach cannot
       run in any call with this key.
  - **The creation code.** The constructor runs in the same interpreter, on solc's optimized creation IR,
    with a record of who wrote each byte: with the right key, with a key that has one changed byte, and with
    each of the three precompile calls failing. The runtime code that it returns is compared with solc's, byte
    for byte. Interference has its own verdict and exit code 1.
  - **`release.py`** always prints the line about the statements that were never executed, and all of the
    output when the verdict is not clean.
  - **Found by the review:** a store planted in an arm that no program reaches was called clean, because
    statements that no run executed were ignored.
- **What the review's control says now.** The meaning of the answer changed, not the answer: **a store planted
  in an arm that no program of this key reaches is again called clean.** The reason is now stated, no call can
  run it with this key, and the verdict counts it. What the review objected to was a statement ignored only
  because the tests did not happen to run it. That now counts against the contract: the same store behind
  a test of one word of calldata gives NOT CHECKED.
- **Verdicts** (run by the agent that wrote the change, the same with solc 0.8.30 and 0.8.35; the creation
  code is clean in all):

  | Verifier | Verdict | Set aside: cannot run with this key |
  | --- | --- | --- |
  | `poseidon` | clean | none |
  | `ivc-decider`, `ivc-decider--acc-point-pair`, `moonlight-wrap` (Sepolia), Nightfall with block size 8 | clean | 7 statements in each |

  The 7 are in the interpreter's arm for opcode `0x21` (`modarith7`): one store under `if q_has_top`, and six
  statements of the loop `q_pair_block`, three of them solc's own, for a loop counter that it keeps at `0x80`.
  The verdict gives their number. In none of the five is there a store at an address that depends on the call.
- **Controls:** `selftest.py`, run on the integrated tree with solc 0.8.30 and 0.8.35: 18 lines ok, 0 FAIL, each.
  Among them: the store behind a test of the calldata, behind a variable that such a test sets, and before a
  `revert` (NOT CHECKED); a key whose program uses the arm, with the planted store (INTERFERENCE) and without it
  (clean); a store at an address from calldata without a bound (NOT CHECKED). `release_selftest.py`, with solc
  0.8.35: every case that ran is ok; the deployed Nightfall pair was not given.
- **A flaw in `reach.py` itself, corrected before it was used for a record.** In the first block of a `for`,
  after a statement that is a decision on the call, the tool went on with the state from before the decision. What
  the decision's side did was dropped. In

  ```yul
  let z := 0 for { if c { z := 5 } } lt(z, 3) { z := add(z, 1) } { pop(1) } if eq(z, 5) { pop(2) } if eq(z, 3) { pop(3) }
  ```

  with `c` a word of calldata, it did not reach `pop(2)`, which a call with `c ≠ 0` runs. No verdict on a verifier
  changed: solc's optimized code has no such loop.
  - **Found by:** reading `reach.py` rule by rule against the invariant that it states, when the changes were put
    together. The random programs could not find it: their loops all began with `let v := 0` alone.
  - **Fixed:** the tool goes on with the joined state. The program above is the 17th with a known answer in the
    self-test, and the random programs now put a statement in the first block of some loops. With them the
    old `reach.py` fails, and the new one passes 6,000 programs with 72,000 runs.
- **What this rests on, and what it does not cover:**
  - It is an argument about a Python program, not a theorem. It rests on the key contract at the linked
    address being the one examined (`Linked`), and on the tool's reading of Yul. As a check of the second, every
    statement that a test run executed must have been reached, or the answer is NOT CHECKED.
  - The answer is for one key. Another key needs its own run, also with the same verifier text.
  - Statements that do run are still tested only, on the values tried.
  - In the creation code every unexecuted statement that may touch memory counts, as `reach.py` is not used
    there; no recorded verifier has one. A constructor in which solc moved variables to memory gives NOT
    CHECKED, and one with other arguments than a key address is not covered.
  - No run of this form is recorded for Nightfall's block size 64. The measurement above is of the older form.
- **The third limit, fixed in part (2026-12-24).** `release.py` now prints the SHA-256 of the solc binary in its
  record, and says whether the list of official builds beside the binary (`list.json` of
  `binaries.soliditylang.org`, as `formal/.toolchain/solc` keeps it) has that hash (`compiler` in
  `tools/release.py`).
  - **What was run:** the function on the two binaries of `.toolchain/solc` ("an official build,
    0.8.30+commit.73712a01" and "0.8.35+commit.47b9dedd"), on a copy with no list beside it ("no list.json
    beside it to compare with"), and on a copy with one byte added ("NOT in the list.json beside it").
  - **What is left, on purpose:** it is a record, not a verdict. The tool still takes any version of solc; which
    versions are acceptable is for whoever deploys to decide (PLAN §3, decision 165). The answer about memory
    is for the compiler given. The other settings are fixed in the tool, and a deployment with others is not
    covered.

### F13. Dummy queries: the generator and the proof system decide by different switches

- The generator lays out the proof with dummy evaluations when its own feature
  `outer-fewer-point-sets` is on (`lowering/vk.rs:337`).
- The native verifier adds dummy queries when `midnight-proofs` is compiled with
  `fewer-point-sets` and a run-time switch is on; the switch is on by default
  (`proofs/src/poly/kzg/mod.rs:31-36`, `:331-334`).
- The feature `in-circuit-fewer-point-sets` turns the proof system's feature on through the
  aggregation crate (`aggregation/Cargo.toml`), without `outer-fewer-point-sets`.
- So in a build with `in-circuit-fewer-point-sets` alone, a prover or native verifier that does
  not call `scoped_fewer_point_sets(false)` uses a proof layout the generated contract does not
  have. The IVC pipeline makes the call; nothing forces another caller to.
- **Effect:** the contract rejects such proofs, so this fails closed. It is a way to get a
  native verifier and a contract that disagree on every proof.
- **Not affected:** the Nightfall build, which does not compile the feature in.
- **Found by:** the audit of the Lean port against the Rust (`port-audit.md`, F1), whose
  comment on this switch was wrong.
- **Suggested change:** let the generator read the same switch the proof system uses, or make
  the proof system's default off when only the in-circuit feature is requested.

## E. Deployment hygiene

### E1. The Sepolia demo cannot be regenerated

- **Found by:** fact-finding on existing deployments (2026-12-21): which commit and inputs made
  the files could not be established from what is stored.
- `deployments/sepolia/moonlight-wrap` records no generator commit and no input digest, its circuit
  lives in another repository, and three later commits changed what the generator emits.
- **Suggested change:** record the generator commit, the input digests and the flags in
  `deployment.json`, and add a test that regenerates the files and compares them.

### E2. Nested CI workflow

- **Found by:** the same fact-finding as E1, when looking for a test that checks the deployed
  bytecode.
- `proofs/solidity-verifier/.github/workflows/ci.yml` is not in the repository's root workflow
  directory, so it probably never runs. Not confirmed.

### E3. The Nightfall contracts are renamed after generation, and their inputs are not kept

- **Found by:** comparing the Nightfall contracts with the templates at the pin (2026-12-21): the
  literal text agrees except the two contract names, and the inputs needed to generate the files
  again are missing.
- `nightfall_4_PV` generates `fee_12345/block_size_{8,64}` with this generator at `33281c58`, then
  rewrites the two `contract` names. The verifying key, the SRS and the generation manifest are not
  committed, and no test regenerates the files.
- **Since then** (2026-12-22): the inputs can be had back. The key was rebuilt from the deployed key
  contract and the circuit, its digest is the deployed one, and both generators, Rust's and ours,
  print the two files from it (`corpus/nightfall-key`).
- **Suggested change:** commit the raw render's hash, the input digests and the rename rule.

### E4. Text printed that nothing uses

- **Found by:** the porting inventory of the Rust generator (`generator-inventory.md`,
  2026-12-21), by noting which template text stands outside every condition.
- The accumulator decode helpers are printed when no accumulator is configured:
  `AccumulatorHelpers.yul` is included unconditionally (`contracts/Halo2Verifier.sol:106`) and
  its lines 1 to 212 are outside the `expected_has_accumulator` condition at `:214`.
- `QUOTIENT_RETURN_MPTR` and `TRACE_U256_MPTR` are printed in every build
  (`Constants.sol:142`, `:144`).
- No effect on the verdict. Byte identity makes the Lean generator print them too.

### E5. Two comments in the transcript say the wrong thing

- **Found by:** writing the builder of the transcript segment (2026-12-21): byte equality needed
  the exact text of each comment, and what these print is not what they mean.
- **The phase number in the user-challenge comment is the challenge number.** The comment
  "User-phase challenge `j` for phase `loop.index`" (`TranscriptProofParser.yul:124`) is
  inside the inner loop over `j`, and in the template engine `loop` refers to the innermost
  loop. So it prints `j + 1`, not the phase. Read in the template and in the engine's
  source (reported by the agent that built the segment; the engine's source was not
  re-read by the coordinator). Not visible in the Nightfall verifier, which has no user
  challenge. The Lean generator reproduces it.
- **"Fq" where the field is Fr.** Comments call the transcript input "Keccak Fq" and the
  `q_eval` words "one Fq per point set" (deployed lines 920, 948, 963, 1188); the values are
  checked against `r = FR_MODULUS` (lines 961, 1202).

### E6. Tracked contract dumps are older than the generator

- **Found by:** looking for reference outputs to test the Lean printer against; the corpus agent
  compared the dumps with fresh output of the pin (2026-12-22).
- `proofs/solidity-verifier/target/*-dump` holds generated contracts under version control. They
  were last changed on 2026-05-22, before the on-chain certificate hash was added
  (`46d28d29`, 2026-11-03). They are not what the pin prints. Do not use them as references;
  `corpus/pin-outputs` replaces them for this project.

### E7. `midnight-aggregation` does not compile with its default features at the pin

- **Found by:** building the Rust generator at the pin and recording its outputs for the test
  corpus (2026-12-22): the crate was compiled with its default features first.
- Reported by the corpus agent, not re-run: error E0277 at
  `aggregation/src/light_aggregator/mod.rs:452`, a missing `TranscriptInputBytes` bound. It
  compiles with `truncated-challenges`, which removes that module.

### F19. A constant slot is checked, then more constants are added, then the slot is assumed to fit

- **Found by:** the inventory of the quotient compiler, made to plan its port and proof
  (`quotient-compiler-inventory.md`, 2026-12-22): the reader followed the constant table's size
  between the check and the use, and wrote down an input that breaks it. The corpus agent then
  built that input and ran the Rust generator, which panicked.
- In `try_emit_add_product` the fused form is chosen first (`product_add_macro`, which checks
  that the constant's slot fits one byte), then the base expression is emitted, which may add
  constants to the table, then the product is emitted with
  `u8::try_from(slot).expect("const slot checked")`
  (`quotient_numerator/vm/mod.rs:1590-1602`, `:1648-1664`; the same pattern at `:1359-1373`).
- **Reproduced at the pin** (2026-12-22, from outside the crate): with 255 constants in the
  table, a gate `b*c1 + c*c2` with both constants new panics at
  `quotient_numerator/vm/mod.rs:1660` with `const slot checked: TryFromIntError(())`. In a
  sweep of 245 to 261 filler constants only the count that gives 255 entries panics, and
  the control without the two-constant gate never does. The coordinator read the recorded
  panic; the sweep is the corpus agent's.
- It fails closed: a valid circuit gets no contract.
- **In the Lean port:** an error value in place of the panic. The deployed program does not
  use this fused form.

### F20. The 7-limb fusion can remove a name a later line uses

- **Found by:** the inventory of the quotient compiler, made to plan its port and proof
  (`quotient-compiler-inventory.md`, 2026-12-22): a peephole pass removes names, and the reader
  asked whether a later line can still use one. The predicted gate was then given to the Rust
  generator, and solc rejected the output.
- The native gate emitter fuses seven lines into one `q_limb7` call and drops the
  intermediate names (`quotient.rs:1178-1238`). The reuse cache of the line emitter can still
  hand one of those names to a later line (`quotient_numerator/yul_emit.rs:1113-1122`).
- **Reproduced at the pin** (2026-12-22). A gate `(x0 + B*x1 + …) * (x0 + B*x1)` with the
  coefficients of `LIMB7_YUL_COEFFS` (`2^56, 2^112, 2^34, 2^90, 2^12, 2^68`) gives Solidity
  that solc 0.8.30 rejects: `Identifier "var3" not found`. The coordinator compiled the four
  files of `corpus/pin-outputs/defects/`: both shared-prefix outputs fail, at line 1308
  (inline path) and line 1502 (native path); both controls compile.
- The generator reports nothing; only solc catches it. It fails closed. The deployed contract
  compiles, so it is not affected.
- **In the Lean port:** the fusion checks that the removed names are unused, or returns an
  error.

### F21. More than 256 simple selectors, or a fold gap above 65,535, panics

- **Found by:** the inventory of the quotient compiler, made to plan its port and proof
  (`quotient-compiler-inventory.md`, 2026-12-22), by listing each conversion to a narrower
  integer. Not run.
- `quotient_numerator/vm/mod.rs:1143-1151` narrows the bucket index to one byte and the gap to
  two with `expect`. A circuit with 257 simple selectors and a bytecode gate on the last one
  panics instead of returning a typed error (compiler inventory, finding 5; not run).
- **In the Lean port:** an error value.

### F22. The configured number of public inputs is not compared with the circuit

- **Found by:** building the Rust generator at the pin and recording its outputs for the test
  corpus (2026-12-22): a circuit with 16 public inputs was rendered with a configured 19, and
  nothing complained.
- `try_new` validates the instance columns and the accumulator encoding
  (`builder/api.rs:36-78`) and stores `config.num_instances` unchecked. The verifying key does not
  carry the count, so the generator cannot check it alone; it could take it from the circuit
  or say so in its documentation.
- Seen: a circuit with 16 public inputs was rendered with 19 without an error
  (`corpus/pin-outputs/ivc-decider--acc-point-pair`). That output is a sample of text only.
- **Effect:** an honest proof is rejected. In the theorems the count is part of the input `I`,
  and `Reference.Accepts` uses the same count, so they speak about the configured number.

### F23. The API documentation of the bytecode hash omits the domain string and length

- **Found by:** building the Rust generator at the pin and recording its outputs for the test
  corpus (2026-12-22): the documented hash was compared with the code that computes it.
- `api.rs:289` says "Keccak256 over the quotient VM bytecode bytes". The code hashes a domain
  string, the length as eight bytes, then the bytes (`lowering/diagnostics.rs:174`, `:408-416`);
  the hash of the constants likewise. A port must follow the code.

### F24. The generator reads and stores more than it uses in the opening section

- **Found by:** writing the Lean builder of the opening section and comparing its text with the
  deployed contract (2026-12-22): to port a store, one has to say who reads it, and nobody does.

Rust `src/lowering/kzg/mod.rs`.

- Row 0 of each source table is stored and never read (`:1063-1073`).
- `mstore(X1_POWERS_MPTR, 1)`: power 0 of `x1` is stored and never read.
- `q_eval_base` is unused, and its value is wrong for a later set (`:1034`, `:1155`).
- Every `lbasis_j` starts at 1, then is multiplied; `x3 - rot_pt_i` is computed again in every set
  that contains the point (all five for the current row).

### F25. Comments of the opening section that are wrong or stale

- **Found by:** the same work as F24, and trial T2 on the evaluation of `f`: its proof needed the
  reason why a zero cannot pass, and the comment gives another reason than the code.

Rust `src/lowering/kzg/mod.rs`.

- `:1399-1406` gives the probability that `x3` is an opening point as about 2⁻²⁵⁶. With truncated
  challenges `x3` has 128 bits, so it is about 2⁻¹²⁸. The conclusion "no zero check needed" holds for
  another reason: `scalar_inv(0)` reverts (proved: `fEval_reject_iff`).
- `:1297` says `mload(Q_EVAL_CPTR + …)`; the code uses `calldataload`.
- `:318-333`, `:1008`, `:31-34` and "Scale z*pi - vG" describe earlier versions of the code.
- `vk.rs:461-463` is stale as well.

### F26. Quotient lines that compute with constants

- **Found by:** writing the Lean builders of the native quotient code against the deployed text
  (2026-12-22). The counts on the recorded circuits come from the port of the bytecode compiler.

Deployed contract, native bodies and inline identities.

- Every identity multiplies by `var0 = 0x1` (the simple selector, replaced by 1). The bytecode has the
  same multiplications (C9): 26 of 38 constant products in `bitcoin-signature`, 17 of 20 in
  `ivc-decider`.
- The first fold of a list by a challenge computes `mulmod(0, …)` (lines 1995, 2029, 2049, 2092 and
  the trash block); the first product of a loop starts from 1 (2003–2005).
- The inline identities multiply the accumulator by `y` while it is still 0.
- `q_perm_num_sets` is declared and never used (1870); the test at 1938 can never succeed for 18
  columns in sets of 3.
- The comment at 1401 names `FOLD_MAIN`, which this contract does not have. The comment on `q_pow5`
  says that gates use it; only lookups and trash constraints do.

### F27. The constructor probe accepts any contract that returns 128 zero bytes

- **Found by:** printing the contract shell from Lean (2026-12-22): all the inputs of the probe
  had to be written out, and they are all zero.
- `PrecompileSmoke`: the constructor's test of the BLS12-381 precompiles compares results with zero
  bytes for some inputs, uses hard-coded offsets, and does not test `modexp` (F11). An address that
  always returns 128 zero bytes passes.

### F28. `batch_invert` runs its backward pass after a failed inversion

- **Found by:** reading `batch_invert` for G1 and G2 (2026-12-21), and again when its Lean builder
  was written (2026-12-22).
- The helper computes the backward pass even when the inversion of the product has failed, and then
  returns 0. The caller rejects either way. Skipping the pass would save gas only on rejected proofs.

### F29. One inversion per point set in the evaluation of `f`

- **Found by:** writing the opening section's builder and trial T2 on the evaluation of `f`
  (2026-12-22): the list of precompile calls has one inversion per point set.
- Sub-block 8 calls `scalar_inv` once per point set (five times in the deployed contract). One batch
  over all sets would need one call. Each call costs a `modexp`.

### F30. Constants that nothing in the contract uses

- **Found by:** printing the contract shell from Lean (2026-12-22): each declared constant was
  looked up in the code of the deployed contract. Two of the five were already in the porting
  inventory.
- The deployed verifier declares `CHALLENGE_MPTR`, `Q_COM_MPTR`, `G1_IDENTITY_MPTR`,
  `QUOTIENT_RETURN_MPTR` and `TRACE_U256_MPTR` and never uses them (search of the code without its
  comments, 2026-12-22). They cost nothing at run time; they make a reader look for uses.

### F31. `hex_padded(2)` can print an odd number of digits

- **Found by:** printing the contract shell from Lean for small circuits (2026-12-22): byte
  equality needed a second number format for two constants.
- `NUM_INSTANCE_CPTR` and `INSTANCE_CPTR` are printed with `hex_padded(2)`
  (`templates/partials/verifier/Constants.sol:41-42`), which pads to two digits only
  (`render/models.rs:919-926`). An address of three digits prints as `0x3a4`, while every other
  constant has an even number of digits. The value is right; the text is irregular.

### F32. The bound on the transcript's length counts the cushion twice

- **Found by:** porting the size computation of the transcript buffer while printing the contract
  shell (2026-12-22).
- `abi/proof.rs:313-333`: the bound adds 32 words of cushion after a squeeze, where one word (the
  digest) stays in the buffer; the comment in `vk.rs:455` says 32 bytes. One of the terms adds the
  same 32 words again as absorbed words. The buffer is larger than needed, never too small.

### F33. A memory address is cut to 32 bits without a test

- **Found by:** the inventory of the quotient compiler, made to plan its port and proof
  (`quotient-compiler-inventory.md`, 2026-12-22), by the same list of narrowing conversions as
  F21; seen again when the compiler was ported.
- `quotient_numerator/vm/mod.rs:2442`: `QuotientMem::Literal(offset as u32)` after a test that the
  offset is not negative. An address above 2^32 would be cut silently and the program would read
  another word. Unreachable: the layout's addresses are far below 2^17.
- The Lean generator refuses every address above 0xffff by name (PLAN §3 decision 69).

### F34. Evaluations are looked up by column and rotation, not by query

- **Found by:** trial T1, the first proved gate of the quotient compiler (2026-12-22): its
  statement compares the generator's lookup with the Reference's, and they use different keys.
- The lowering finds the word of a query by its column and rotation. The query's index, which the
  Rust verifier uses, is not compared. The two agree when no column is queried twice at the same
  rotation, which the constraint system's builder ensures; the Lean generator tests it.
- The interpreter's negation (`sub(r, x)`) is right only for `x < r`. Every operand is reduced,
  because the program's constants are printed reduced and the evaluations are range-checked on
  reading. The Lean proof carries this as a condition on the memory (`EvalWords`).

### F35. A comment counts fixed columns where the code counts queries

- **Found by:** the proof of what the Rust verifier reads from a proof (task S1, 2026-12-22). The
  number of fixed evaluations had to be stated exactly, and the comment, the generator's code and
  the native verifier gave two different numbers. Confirmed on the recorded circuits: the counts
  differ for `ethereum-signature` only (A5).
- `src/lowering/protocol/mod.rs:445` says "Read (num_fixed_columns - num_simple_selectors) fixed
  evaluations". The code below it adds one evaluation per fixed *query* that is not a simple
  selector's. The two are equal unless a fixed column is opened at two rotations. The code is what
  the prover writes; the comment describes the native verifier's old count, which is the bug of A5.
- Fix: correct the comment.

### F36. A challenge after the last advice phase is squeezed by the contract only

- **Found by:** porting the planner (task P1, 2026-12-22), by reading the generator's loop over the
  phases next to the Reference verifier's. The clue: the generator goes up to the largest phase of
  any column *or challenge*, the verifier up to the largest phase of an advice column. Not run: no
  recorded circuit has such a challenge.
- `src/lowering/protocol/mod.rs:374-400` gives every challenge a phase and squeezes it there. The
  native verifier's phases end with the last advice column's (`proofs/src/plonk/circuit.rs:2435-2441`),
  so it would never squeeze the challenge. The two transcripts would then differ from that point
  on, and the contract would reject honest proofs.
- The circuit's builder normally creates a challenge after a phase that has a column, so the case
  should not occur. The Lean generator refuses it (`PlanError.challengePhase`).
- Fix: refuse such a constraint system when the generator starts.

### F37. The generator orders the opening queries differently from the verifier

- **Found by:** porting the planner (task P1, 2026-12-22): the port takes the query list from the
  Reference verifier, and it did not match the generator's list line by line.
- The generator keeps the three queries of a permutation product together
  (`src/lowering/protocol/mod.rs:494-551`). The verifier lists the queries at the last usable row of
  all products after the others (`proofs/src/plonk/permutation/verifier.rs:154-181`).
- The order matters only through the point sets and the order of the commitments in them. Both are
  the same for the two lists on the 25 outputs compared. The Lean generator uses the verifier's
  order, so nothing about the order is left to prove.

### F38. The transcript buffer can be too small for the first run

- **What:** the contract collects what it hashes in a buffer that it empties at every challenge. The
  bound for the first run, before any challenge, counts the commitments of the FIRST advice phase
  only (`lowering/abi/proof.rs:313-324`, `phase_1_advices`). If that phase has no challenge, the
  commitments of the next phase join the same run. The other bound (`total_run_bytes`) counts all
  commitments but no public inputs. So a key with two or more advice phases, no challenge after the
  first, and many public inputs needs more room than it gets.
- **Effect:** the buffer ends where the key's words begin (`VK_MPTR`), and the key is already
  loaded. A run that is too long writes public inputs and commitments over the key: first the
  digest, the count of public inputs and `k`, which are not read again; then `n⁻¹`, `ω` and their
  relatives; further on the generators used by the pairing. The Rust source describes exactly this
  damage for an older sizing mistake (`lowering/vk.rs:461-466`). Valid proofs would be rejected.
  Whether an invalid proof could be accepted was not analysed; data chosen by the prover standing in
  for key constants must be taken as unsafe.
- **Who is affected:** a key with more than 67 public inputs, and at least two advice phases, and no
  challenge of the first phase; all three are needed (`FirstRunFits.of_input` proves that any other
  key is safe). None of the 25 recorded circuits. **Not the deployed Nightfall contract**, which has
  19 public inputs.
- **Found by:** the coverage proof of the transcript section. It needs "everything absorbed before
  the first challenge fits the buffer"; the clue was that the whole run was needed where the size
  counts one phase (`userAdvices.headD 0` in the Lean port).
- **Confirmed:** by a run of the Lean generator on a changed circuit (`shape-3-second-phase-lookup`
  with 12 more columns in the second phase and 160 public inputs): the first run has 230 words, the
  buffer 210, and the generator refuses it because the check finds the write outside its region. For
  Rust by reading: no test there refuses such a key. The Rust generator was not run on one.
- **Status:** the Lean generator refuses these keys. The Rust generator is left as it is. Fix there:
  count the commitments of every phase up to the first challenge.

### F39. The direct quotient prints gate names into comments as they are

- **Where:** the Rust branch `quotient-hybrid`, commit `d5a7e306`, which is not merged into the pin
  (`lowering/quotient_numerator/direct/emit.rs:457-464, 1151`). The generator at the pin prints no
  gate name into a contract.
- **What:** each gate function has a comment with the names of its gate and its constraint, and the
  section has one before the gate's first call. The names come from the circuit's source and are
  printed as they are. A line break in a name ends the comment, and the rest of the name is Yul.
- **Effect:** such a contract does not compile, or it compiles and does something else than the
  circuit says. For the second the name must be made for it.
- **Who is affected:** nobody today. Names are written by the author of the circuit, who is trusted,
  and none of the recorded circuits or Nightfall has such a name.
- **Found by:** building the direct quotient in the Lean generator. Its last check refuses a comment
  that does not end at the end of its line, and the proof that this check always passes needed a
  condition on the names, which come from outside.
- **Status:** the Lean generator prints a fixed text in place of such a name (`note` in
  `Gen/Plan/Direct/Comment.lean`); for every other name its text is Rust's. `noteOk_note` proves that
  the comment is always one harmless line. The Rust branch is left as it is. Fix there: refuse or
  escape a name with a line break.
- **"One harmless line" is too much (2026-12-23).** `note` tests only `isInert`
  (`Gen/Plan/Direct/Comment.lean:52`). A name with a bidirectional override passes it: U+202A, U+202B,
  U+202D or U+202E without its end, or U+202C alone. solc refuses a comment with one ("Mismatching
  directional override markers"). Then there is no contract, so the harm is that a key cannot be
  served, not a wrong verdict. It needs `quotientLowering := .direct` and a circuit with such a name.
  `noteOk_note` is true: it says that `isInert` holds, and the sentence that explains it
  (`Proofs/Coverage/Text/Direct/Tree.lean:45`, and the status above) says more.
  - **Found by:** the fourth review, which gave every Unicode character in a comment to the reader and
    to solc and looked for those that only the reader accepts. `note` and the comment were tested
    apart, not end to end through `gen`.
  - **Fixed by (2026-12-23), in Lean only:** `note` puts the fixed text in place of a name with any of
    U+202A to U+202E or U+2066 to U+2069 too (`isDirectional`, `Gen/Plan/Direct/Comment.lean`).
    `note_undirected` (`Proofs/Coverage/Text/Direct/Tree.lean`) proves that the result has none, and the
    docstring of `noteOk_note` says what is proved: one line that the reader drops. The test is
    stricter than solc's, which accepts these characters in matching pairs. The trusted reader is
    unchanged.
    - **Run:** `midfall-corpus --direct corpus/direct-outputs corpus/pin-outputs`: "25 circuits, 0
      failures", so the text of the recorded circuits is unchanged.
    - **Not run:** solc on a name with such a character through the generator. That solc refuses the
      comment is from the review.

### F40. solc cannot compile the interpreter's verifier of one small key

- **What:** on one generated key inside the class (seed 65, `gen-065-k6-d5-ph1-g3-l2-t1-p0`), solc
  0.8.30 with Rust's own options (`--via-ir --optimize --optimize-runs 200 --evm-version cancun`)
  stops on the interpreter's verifier: "Cannot swap Variable usr$f with Slot TMP[mload, 0]: too
  deep in the stack by 1 slots". The verifier with the direct quotient compiles.
- **Smallest case:** `reduced-065` in `corpus/generated`: one gate `s0*(a6+f0+a2+a5-a7)`, a lookup
  without selector of `(a4*a1, -(a7*a3)+11*a0)` into `(f2, f3)`, and one of `f1*(a1+8*a0)` into
  `f4`. Every smaller shape tried compiles, and so does a shape with the same lookups over other
  columns. It compiles with `--optimize-runs 1` and without the optimizer, and fails with 200,
  10,000 and 1,000,000 runs and with the legacy pipeline. So it depends on how solc places the whole
  block on the stack, not on one construct.
- **Effect:** no wrong verdict. Such a key cannot be deployed with the interpreter; the direct
  quotient serves it, and its 39 calls agree with Rust's verdicts. 1 of 370 generated keys.
- **Lean:** the key is inside the class, and the Lean text is Rust's byte for byte, so the Lean
  contract does not compile either. The theorems are about the text's meaning in Yul; that solc
  compiles it is outside them (SPEC §2, the row "Shell model" of the trusted base).
- **Found by:** the program that judges the generated keys' calls compiles each verifier with
  Rust's `compile_solidity`, and it panicked on seed 65; the reducer and the probes of
  `pin-outputs/helper/src/circuits/generated.rs` then found the smallest case.
- **Status:** reproduced. Not fixed: the text that goes on chain is Rust's (PLAN §3, decision 101).

## G. Checked by reading and found sound

Things looked at with a specific failure in mind, where nothing was found. Listed so they are not
audited twice, and so the proof that later covers each one is named. "Sound by reading" is not
"proved".

### G1. Every precompile call site turns a failed call into a rejection

Checked 2026-12-21 for the v1 profile. Fifteen `staticcall` occurrences, four patterns, none ignores the
failure flag. To be proved by `failure_monotone` (SPEC.md §2.4).

| Pattern | Sites | Why a failure rejects |
| --- | --- | --- |
| Revert at once on a failed call or a wrong output length | `scalar_inv` (`verifier/AssemblyHelpers.yul:19-20`), called from the multi-open code (`src/lowering/kzg/mod.rs:1366`, `1455`) | immediate `revert(0, 0)` |
| `if success { success := staticcall(…)  success := and(success, eq(returndatasize(), n)) }` | final MSM and pairing inputs (`src/lowering/kzg/mod.rs:1676-1760`, five sites); accumulator batch (`verifier/FinalPairing.yul:35-56`, four sites) | an earlier failure is kept because the call is skipped; `if iszero(success) { revert(0, 0) }` at `FinalPairing.yul:78` |
| Helper that returns a flag | `batch_invert` (`AssemblyHelpers.yul:127-209`), tested at `Lagrange.yul:89`; `validate_public_accumulator` (`AccumulatorHelpers.yul:295-301`, `407-423`), tested at `VkLoading.yul:131` | the caller's revert |
| Helper that reverts itself | `ec_pairing` (`AssemblyHelpers.yul:213-233`) | `if iszero(ret) { revert(0, 0) }` |

Two things a proof still has to confirm, because reading does not settle them:

- After a failed call the code goes on computing with stale memory until the next test of the
  flag. Nothing written in between may be read after a path that returns `true`. This holds by
  construction if every such path passes `FinalPairing.yul:78`.
- `batch_invert` on failure still runs its backward pass and overwrites its input range with
  wrong values. Its only caller reverts.

### G2. Batch inversion: arithmetic and scratch size

- The prefix-product scheme of `batch_invert` computes the inverses for two elements, three, and
  the general case (checked by hand on the loop bounds, `AssemblyHelpers.yul:164-208`).
- Its scratch needs `N - 2` words of prefix products and one modexp frame, and the layout
  reserves exactly that (`src/lowering/layout/memory.rs:1041-1059`).

## H. Faults in this development, found by its own controls

Not bugs of the contract or of the Rust generator. They are here because a test that cannot fail, or
a check that is too strict, hides the bugs that the rest of this file is about. H12 to H16 were found
by the fourth review (2026-12-23), not by a control. What a check would let through, without a fault
behind it, is in section I.

### H1. The comparison of the two memory layouts compared nothing

- **What:** `raisedDiff` (`test/corpus/PlanCheck.lean`) tests that every address of the raised layout
  is that of the `pin` layout plus one fixed distance. It read every numeral as 0, because one
  function removed the prefix `0x` and the next one required it. Any distance passed.
- **Effect:** none on a theorem. The claim "the two layouts differ by a shift" was untested for a day.
- **Found by:** a control added while the planner's functions were joined: the test was run with
  another distance, which must fail, and it did not. Confirmed by evaluating the function that
  collects the addresses on one line: it gave `[0, 0, 0]`.
- **Status:** fixed; the control is part of the test now. The repaired test showed one address that
  does not move by the distance: `TRACE_U256_MPTR` in `native-gadget` and `rsa-signature`, because
  its maximum has the fixed floor `0x7000` in it. Only builds with a trace use it.

### H2. The lint of written slots did not finish on a real contract

- **What:** the list of written slots was appended to itself at every `switch` inside a loop, so its
  length doubled each time (`Midfall/Ir/Lint.lean`).
- **Effect:** the lint gave no output on the deployed contract; on the small examples it was fast.
- **Found by:** running it on the deployed contract, to see whether it could be a pass of the
  generator. What gave it away: no output after 100 seconds. Confirmed by reading the step (the
  appended list already contained the first one) and by the run after the change, 8 seconds.
- **Status:** fixed. The lint reports one false alarm on the deployed contract, a read of `y^0` that
  happens only under a condition (PLAN §3 decision 84).

### H3. The interpreter's well-formedness test refused a valid program

- **What:** `Qvm.wf` asked for a power `y^gap` in the table also for a gap of 0, for which the
  contract multiplies by nothing (`if q_sel_gap { … }`).
- **Effect:** a program with a gap of 0 and an empty table would have been refused, although the
  contract runs it correctly. No recorded circuit is one.
- **Found by:** the proof that a compiled program is well formed: its last goal asked for a table of
  at least one power, which the compiler does not promise. Confirmed by reading the template.
- **Status:** fixed: the condition is `gap = 0 ∨ gap < npow` (PLAN §3 decision 82), and the proof is
  complete (`compile_wf`).

### H4. The printer could write a text that says something else than its tree

- **What:** the printer (`Midfall/Gen/Print.lean`) writes whatever a tree holds, and some trees give
  a text that solc reads differently:
  - a comment inside a block printed on one line hides the statements behind it;
  - a carriage return or U+2028 in a comment ends the comment for solc;
  - `@solidity` in a comment is an instruction to solc;
  - a variable named like a keyword, a built-in or a constant;
  - `let` with no names; the number 0 in the format `hexPad 0`, printed as `0x`.
  The test there was, `namesAgree`, looked only at the values behind the names of constants.
- **Effect:** none on a printed contract: no tree of the 23 recorded circuits or of the deployed
  contract has one of these. Before, a theorem about the tree would have said nothing about such a
  text.
- **Found by:** reading the printer to list what a proof about its text needs; the `0x` case by the
  proof that a printed number reads back, whose last case could not be closed. Confirmed by 15
  changed trees, each of which reads back as something else (`midfall-printed-text`).
- **Status:** fixed: `gen` refuses a tree that fails `textOk`, and `gen_printedText` proves that this
  is enough (PLAN §3 decision 88).

### H5. The Lean generator accepted keys for which its contract and the Rust verifier would differ

- **What:** four things that a key must satisfy were true for every key Rust makes, and neither
  stated nor tested:
  1. the domain's `barycentric_weight` is `1 / 2^k`. The Rust verifier multiplies by the key's value,
     the contract by an inverse it takes from the key contract;
  2. every column of the permutation argument is queried in the current row. Without the query the
     Rust verifier panics (`plonk/circuit.rs:2067-2109`), and the contract reads some other word;
  3. the table of the Lagrange block fits before the next words in use (F1);
  4. the key has a commitment. The quotient's program is the last thing before the commitments, and
     the interpreter reads it in whole words, so without one the last reads end past the key's data.
- **Effect:** none on a real key of version 1's size. For a key with a wrong value in one of these
  places `gen` returned a contract, so the theorem `Statements.Algebra gen` was false as stated for
  all inputs, and no proof of it could have been finished.
- **Found by:** writing the exact statement of each stage of the algebra proof. Each stage lists what
  it needs from the key, and each need must come from a check of the planner; these four came from
  none. The first three were confirmed by an example of an accepted key; the fourth by the proof that
  the program is well formed, which needs a word after the program (`Qvm.QCfg.ok`).
- **Status:** fixed: `gen` refuses them (`domainOk`, `permQueried`, `lagrangeWords`, `keyChecks` in
  `Midfall/Gen/Plan/Protocol.lean`), with a changed key for each in `midfall-corpus --plan`.

### H6. The trusted reader could take the statement `leave` for a number

- **What:** Solidity allows a constant with the name `leave`, which is a word of Yul's only. Inside an
  assembly block solc still reads `leave` as the statement. The reader (`Midfall/Spec/Text.lean`)
  replaced it with the constant's value, as it does with every constant.
- **Effect:** none on a contract of `gen`, which never declares such a constant (`printable` refuses
  it). But the reader is trusted: for another generator, the printed-text theorem could have held of a
  text that solc compiles to another program, so its docstring promised too much.
- **Found by:** an independent audit of the final statements, which looked for texts that solc and the
  reader read differently, by going through the words that are keywords in only one of the two
  languages. Confirmed by running both: solc 0.8.35 compiles a recorded contract with the added line
  `uint256 internal constant leave = 0;` to the same bytecode as without it, and the reader gave
  another list of tokens (no `leave`, seven more zeros).
- **Status:** fixed: the reader refuses a constant with a reserved name, and
  `midfall-printed-text` has this change among its controls. PLAN §3 decision 92.

### H7. The trusted reader accepted a constructor probe that overwrites solc's memory

- **What:** the constructor first tests the precompiles, in an assembly block with two scratch areas.
  The reader (`isProbe` in `Midfall/Spec/Text.lean`) compared the block with a fixed one "for some
  three numbers", two of which are the addresses of the areas, and asked nothing of the numbers. Its
  docstring said that the block "reverts or does nothing else, so what is deployed does not depend on
  it". With the first area at 0 that is false: the area covers the word `0x40`, where solc keeps its
  free-memory pointer. The constructor goes on with the pointer 0 and copies the code to be deployed
  over the place where it had put the key's address.
- **Effect:** none on a contract of `gen`, whose areas start at `0x80` or `0x1000`. No theorem was
  wrong: `Linked` does not hold of the contract that such a text deploys. But the reader is trusted,
  and the sentence a reviewer had to believe was false.
- **Found by:** a review of the finished development, which asked of each free number in the reader's
  fixed text what happens for its worst value. Confirmed by a run. In a recorded contract (`poseidon`)
  `let scratch := 0x80` was changed to `0x00`. The reader gave the same tokens for both texts, and
  solc 0.8.30 and 0.8.35 (`--optimize --via-ir`) compile both. The creation codes were run in a small
  EVM interpreter with stubs for the precompiles: the original deploys code that contains the key's
  address twice, the changed one deploys code that does not contain it.
- **Status:** fixed: the reader asks for `0x80 ≤ s` and `0x80 ≤ m`, and `probe_above` proves this of
  every contract of `gen`. `midfall-printed-text` has two such changes among its controls. For the
  layout `pin`, whether solc keeps variables of the constructor from `0x80` on is still a matter of
  F14. PLAN §3 decision 100.

### H8. The check's reason for a refusal could name the wrong fault

- **What:** the check of the annotated code (`Midfall/Ir/Check.lean`) decided with `AExpr.ok` and
  `ioOk`, and explained a refusal with `AExpr.why` and `ioWhy`, written by hand beside them with
  the same cases. `ioWhy` had no case for the output of a call in the read-only region, so it said
  "not meaningful before the call" instead, and it tested the length before the regions, in
  another order than `ioOk`. The refusal of a call inside an expression always gave the reason of
  the expression, even when the fault was its result name (already in scope, or the variable of the
  key's address).
- **Effect:** none on a theorem or a contract: only the text of an error was wrong, and what the
  check accepts was never in question.
- **Found by:** writing one function that does both, as the second review asked (decision 122):
  `AExpr.chk`, `ioChk` and `aroundChk` return the reason, have the cases of `ok`, `ioOk` and of
  `ACode.check`, in their order, and `chk_eq`, `ioChk_eq`, `aroundChk_eq` prove that they accept
  what the old ones accept. Writing their cases next to the old reasons showed the three gaps.
- **Status:** fixed: `why` and `ioWhy` are now the reasons of `chk` and `ioChk`, so they cannot
  drift from the decision.

### H9. The corpus reader built the domain from the degree, which hid A6

- **What:** `readKey` in `test/corpus/Corpus.lean` rebuilt the key's evaluation domain with the
  port of `EvaluationDomain::new` from `cs_degree`. For a key of A6 the domain was made from a
  higher degree, so the reader gave the generator a key that was consistent where the real one is
  not, and the third clause of `CountsAgree` could never fail in the tests. `--supported` put the
  two keys of A6 inside the class, and `--stage` found Rust's text.
- **Effect:** on the tests only. The check of the recorded facts failed on these keys
  (`extended_k`, `quotient_poly_degree`), and `midfall-generate` refuses a key whose facts fail, so
  no contract was made. The docstring of `CountsAgree` said "Rust's constructor of the domain makes
  the two equal", which is false for such keys.
- **Found by:** the generated keys (PLAN §3, decision 127): seed 276 was inside the class while its facts
  failed.
- **Status:** fixed: the reader builds the domain with the degree that key generation used,
  `quotient_poly_degree + 1`, and the docstring of `CountsAgree` names the case.

### H10. The corpus reader refused gates with challenges or scaled terms

- **What:** `readExpr` in `test/corpus/Corpus.lean` had no case for the expressions `scaled` and
  `challenge`, because no recorded circuit has them in a gate. So the port and the generator were
  never tested on such gates.
- **Found by:** the first run of `midfall-corpus` on the generated keys ("unknown expression
  scaled"): 257 generated keys have scaled terms and 50 have challenges.
- **Status:** fixed. The recorded facts, which compare the degree of every node, hold on all of
  them, and the port gives Rust's verdicts on the 21 keys with challenges whose calls ran.

### H11. The supported class left out keys that the generator accepts

- **What:** two fields of `Supported` read "the gates of the interpreter's program" as "every
  gate polynomial after the first four". `QuotientReadable.inProgram` asked each of them for a
  simple selector, and `CompilerOk.proved` asked that each compile to proved instructions. The
  program holds fewer: the generator evaluates some of those gates in generated Yul instead
  (native gates, chosen by a gas heuristic, Rust `quotient.rs:500-528`), and these need neither.
  So three generated keys with a native gate without a selector, or with an instruction that is
  not proved (`push_mem_token`), were outside the class while the generator accepted them.
- **Effect:** none on a contract or a theorem: `Coverage` says that the generator accepts every
  key of the class, and a class that is too small keeps that true. A user who asked the class
  about such a key was told no.
- **Found by:** the generated keys (PLAN §3, decision 127): `midfall-corpus --supported` reported
  three disagreements on `gen-044`, `gen-064` and `gen-065`, which a run of the planner on each
  explained. The recorded circuits have no native gate of either kind, so they showed none.
- **Status:** fixed (decision 130): `inProgram` is gone from `QuotientReadable`, and `CompilerOk`
  tests the gates of the program as the generator picks them, at the first plan. `gen_coverage` is
  still proved; the second plan picks the same native gates (`quotientProgram_up`). The class and
  the generator agree on the 25 recorded circuits and the 53 generated keys.

### H12. The MODEXP model reads a short header without EIP-198's padding

- **What:** EIP-198 reads its input as if zeros followed it without end. The byte model does so for the
  operands (`bytesSlicePad`, `Midfall/Spec/Externals.lean:198`) and not for the three length words:
  `modexpSizes` (`:555`) and `modexpExpHigh` (`:596`) use `bytesSlice`, which stops at the last byte
  present. The docstring of `modexpSizes` says that it follows the padding rule.
- **Example:** 94 zero bytes and then the byte 1. By the EIP the modulus length is `0x0100`, so the
  answer is 256 zero bytes. The model reads the length 1 and answers with one byte.
- **Effect:** on what the theorems are worth, not on a contract. `HonestPrecompiles P product`
  (`Midfall/Spec/Precompiles.lean`) asked that `P` be the model on *every* input. The precompile
  function of a real chain is not, so the hypothesis was false for it, and so was `S.Faithful I P`.
  `SoundDespiteFailures`, `CertifiedGenerator`, `Algebra` and `CertifiedText` then said nothing
  about a real chain. No step of a proof is wrong, and the generated contract sends only MODEXP
  frames of `0xc0` bytes, on which the model and the EIP agree.
- **Why the theorem on the hypotheses did not show it:** in `hypotheses_hold` the function `P` *is* the
  model (`honestFn`, `Midfall/Proofs/Witness/Main.lean`). It shows that the hypotheses do not
  contradict each other, not that a chain satisfies them.
- **Seen in the same audit:**
  - `HonestPrecompiles` has no gas in it, so "every input" has to be read as "with enough gas".
  - The known-answer tests lack several failure cases. Run on them, the model was right.
  - The rules for valid points of G1ADD, G1MSM and the pairing check, and every clause of `Holds`,
    `G1CodecLaws` and `Decodes`, were compared with their sources and are correct.
- **Known before:** only that the hypothesis is false on a chain without the length limit of EIP-7823
  (PLAN §3, decision 93).
- **Found by:** the fourth review: an agent compared the byte model of each precompile with its EIP,
  clause by clause; the operands are read with one function and the header with another. Confirmed by
  running the model on the 95 bytes (an answer of 1 byte) and on the same input padded to 96 bytes
  (256 bytes), and by a proof in Lean, with the standard axioms, that a `P` which answers the first
  input with 256 bytes is not honest.
- **Fixed by (2026-12-23), twice:**
  - **The model.** `modexpSizes` and `modexpExpHigh` (`Midfall/Spec/Externals.lean`) read with
    `bytesSlicePad`, so a header or an exponent that the input cuts short is completed with zero bytes. No
    clamped read is left in the MODEXP model. On the 95 bytes it now answers 256 bytes.
  - **The assumption.** `HonestPrecompiles` asks `P` to be the model only on the inputs that the contract can
    send, by their shape (`SentByContract`, `Midfall/Spec/Precompiles.lean`): for MODEXP 192 bytes that begin
    with the lengths 32, 32, 32; for G1ADD 256 bytes; for G1MSM a positive multiple of 160 bytes; for the
    pairing 768 bytes. The contents stay free, because soundness needs the precompiles to refuse bad
    points. The hypothesis is weaker, so every theorem that has it is stronger, and it no longer depends
    on short inputs or on the length limit of EIP-7823. The proofs needed that each call has such a
    shape (`sent_msm`, `siIn_sent`; `honest_output` has the new hypothesis).
  - **New known-answer checks**, which the build guards: `modexpShortHeaderKats_ok` (inputs of 0, 31, 32,
    63, 64 and 95 bytes), `modexpEdgeKats_ok`, and the failure cases `g1AddFailureKats_ok`,
    `g1MsmFailureKats_ok` and `pairingFailureKats_ok`.
  - **Run:** the library builds, with `hypotheses_hold`; three trusted definitions changed and three were
    added to the list. No generated text depends on the change.
- **What remains:**
  - `P` has no gas in it: it stands for the answer when the call has enough gas.
  - EIP-198 does not say what a zero modulus of non-zero length gives. The model answers zero bytes, as
    the clients do.
  - For an exponent of more than 32 bytes the model uses the high bytes (the file's "divergence 3"). The
    contract sends none.
  - The EIPs were read through a fetch that summarises, not as raw text.
  - No run compares the model with the precompiles of a real chain on these inputs.

### H13. The Yul semantics has no rule for `leave` in the `init` or `post` block of a `for`

- **What:** in the vendored semantics (`vendor/yul-semantics`) a `leave` in the first or the third block of a
  `for` has no rule, so such a program has no run. solc compiles it.
- **Effect:** none on a recorded contract: none of the 2,636 such blocks of the 38 recorded verifiers has a
  `leave`. No theorem says that a generated block never has one.
- **Found by:** the fourth review's audit of the vendored semantics against solc. What gave it away is
  not in the review's notes. Confirmed by a proof in Lean for `init` (no run exists), and by counting the
  blocks of the recorded verifiers.
- **Fixed by (2026-12-23):** the generator refuses such a loop, and this is proved. `Midfall/Ir/LoopHead.lean`
  defines the condition (`noJumpL`, `headsOkL`): no `leave`, `break` or `continue` in the `init` or `post`
  block of any `for`, at any depth, but for the bodies of nested function definitions. It is a part of
  `cstOk` (`Midfall/Gen/Printable.lean`), the test of the printed trees that `assemble` runs, dead code and
  uncalled helpers included.
  - **Theorems:** `Text.gen_loopHeads`: whatever `gen` returns satisfies the condition, in the main block and
    in the guard's. `loopHead_outcome` (`Midfall/Proofs/Yul/LoopHead.lean`): the two blocks of such a loop
    end normally or halt, the two cases for which the semantics has a rule. `leave_init_stuck` states the
    gap itself, on the smallest case. `gen_coverage` holds without a new hypothesis.
  - **Run:** the printed texts are unchanged (25 circuits in two layouts, 0 failures; `midfall-printed-text`
    OK).
  - **Limits:** the vendored semantics still has the gap. The condition is a little stricter than needed:
    it also refuses a `break` of a loop that stands inside an `init` block.

### H14. `MemorySafe` speaks only of the world where no precompile call fails

- **What:** `WindowUntouched` (`Midfall/Statements.lean:233-247`) is about runs in which every call answers
  as `P` says (`ordinaryCalls P`). `SoundDespiteFailures` is about the world in which a call may fail
  (`mayFail P`). So the promise to solc, on which the step to the bytecode rests, is not stated for
  the runs that the security statement speaks of.
- **Effect:** a gap between two statements, in the layout `raised`. For `pin` the window is empty and the
  statement says nothing in either world (F14). No run is known that breaks the promise.
- **Found by:** the fourth review's audit of the semantics and the shell, by reading the two statements.
  What gave it away is not in the review's notes.
- **Fixed by (2026-12-23):** a twin statement, `Statements.MemorySafeDespiteFailures`, over
  `WindowUntouchedDespiteFailures` (`Midfall/Statements.lean`), which is `WindowUntouched` with `mayFail P` for
  `ordinaryCalls P`. Proved for `Midfall.gen` (`gen_memorySafeDespiteFailures`, `Midfall/Proofs/Main.lean`; the
  work is in `Midfall/Proofs/Lowering/Window.lean`), with the standard axioms. `WindowUntouched` is unchanged.
  - **Limit:** the second half says that two states that differ only in the window have the same possible
    ends. It does not say that the same calls fail in the two runs.
  - **Unchanged:** for `pin` the window is empty, and `spillcheck` is still what covers the step to the
    bytecode (F14).

### H15. The reader accepts more kinds of text that solc refuses than its docstring says

- **What:** the docstring of `Midfall/Spec/Text.lean` says that text which solc refuses may be accepted, and
  names two kinds: a number above 256 bits, and two variables of one name. There are more:
  - a constant of 39 to 41 hexadecimal digits, which Solidity takes for an address;
  - a contract with a reserved name or the name of a local variable (`address`, `success`, `scratch`,
    `x`; for the key contract `payload`, `runtime`);
  - constants named `require`, `this`, `super` or `type`.
- **Effect:** none. Such a text gives no contract, and `gen` prints none of them. No text was found that
  the reader accepts and solc compiles to other code.
- **Found by:** the fourth review, which gave 846 texts to the reader and to solc 0.8.30 and 0.8.35 and
  compared the two.
- **Fixed by (2026-12-24):** the docstring of `Midfall/Spec/Text.lean` ("Not covered") lists the five kinds
  known, says where they come from, and says that the list need not be complete. No definition changed: the
  gate on trusted definitions answered "the trusted files changed, no definition did", and the hashes of all
  definitions are the same before and after. The fingerprint of `Midfall/Spec` was accepted a second time
  (`docs/reviews.md`, R7).

### H16. Documents and docstrings that say something else than the tree

- **What:**
  - `design/04-objects.tex` said that no statement says that every run agrees; `EveryRunAgrees` does.
  - `design/07-events.tex` said that removing the events would mean changing the Rust templates (A1).
  - `design/21-boundaries.tex` said that the programs that run the sections' meaning against the typed
    stages are started by hand and that the linearization has none. `tools/gates.py:640-647` runs them, and
    one is for the linearization. It also spoke of sampled group laws for the byte model, which are
    proved (`Midfall/Proofs/Witness/Law.lean`).
  - `design/12-text.tex` gave the comparison with solc's syntax tree without its exception (I8).
  - The design said of `hypotheses_hold` that the setup is "a real one" and did not say that its
    precompile function is the model itself (H12).
  - ADR 0005 says that the semantics is tested against revm "on everything we emit". The comparisons
    with revm run `Meaning.run` and not the vendored semantics. For the shell around the assembly
    the review made that comparison once, outside the repository: 8 builds with solc, a small EVM
    in Python against `Interp.run` on `Shell.runtime`, 7,602 comparisons, no difference.
  - `NIGHTFALL.md` said to compile both contracts via-IR. Nightfall's `foundry.toml` does so for the
    verifiers only.
  - `README.md` said that "skipped" means options outside version 1 (I4).
  - The vendored `lakefile.toml` and `YulSemantics/Dialect/EVMOp.lean:23` cite `formal/docs/design.md`, and the
    first also `Midfall/Yul/Builtins.lean`; neither file exists. The docstring of `litValue` (`EVMOp.lean:87`)
    says that a string is padded on the left; the code pads on the right.
  - The number of statements is "nine" in some places and "ten" in others; it was eleven at the reviewed
    commit.
- **Effect:** a reader is misled; no theorem and no contract is concerned.
- **Found by:** the fourth review, which read the documents beside the code. Each passage was looked up in
  the file it speaks of.
- **Fixed by (2026-12-23), but for the vendored files:** the passages in `design/`, `README.md`, `NIGHTFALL.md` and
  ADR 0005 are rewritten. The number of statements is fourteen everywhere, but where a text speaks of an
  earlier date. The docstrings of `Midfall/Spec/Setting.lean`, `Midfall/Statements.lean` and
  `Midfall/Proofs/Witness/Headline.lean` said that a faithful setting exists for every input "whose points are
  points of the curves"; they now say what `RealPoints` asks, and that the precompiles of the setting found
  are the byte model itself.
- **Fixed by (2026-12-24), the vendored files:** the comments of `vendor/yul-semantics/lakefile.toml` and of
  `YulSemantics/Dialect/EVMOp.lean` no longer name the two files that do not exist; they point to ADR 0005, and
  say that nothing in Midfall uses the two added built-ins today and that Midfall's lemmas about the model are
  in `Midfall/Proofs/Yul/`. The docstring of `litValue` says that the bytes of a string are at the high end of
  the word, with zero bytes after them. Comments only: no definition's hash changed (as for H15), and the
  fingerprints of `vendor/yul-semantics` and of its `lakefile.toml` were accepted a second time (R7).

## I. Gaps in the checks

A theorem is worth nothing to a reader who cannot tell that it is still the theorem, and a test nothing
if it passes without testing. This section lists what the gates, the test programs and the release check
would let through. In none of them is a fault known to have passed: each was found by asking what the check
would say if something were wrong. A check that did give a wrong answer is in section H. All ten
were found by the fourth review (2026-12-23), at the commit `422c0892`.

### I1. No gate checks that the headline theorems have their stated types

- **What:** `tools/gates.py:144-154` reads only the lines "depends on axioms" of the build's log.
  `Midfall/Proofs/Checks.lean` has only `#print axioms`, and `Midfall/Proofs/Main.lean` is not among the trusted
  files (`gates.py:63-65`). `tools/Reach.lean:91-96` recognises the headline theorems by their type and
  prints how many there are; `gates.py:223` does not test the number.
- **What would pass:** `theorem gen_certified (h : Extra) : Statements.CertifiedGenerator gen`, or the
  statement with `∨ True` behind it. So would deleting a theorem together with its `#print` line.
- **Effect:** none today: for each of the eleven statements, `example : Statements.X Midfall.gen := gen_X`
  is accepted by Lean.
- **Found by:** reading the gate and asking which line compares a theorem with its statement. There is
  none. The tree was not changed to try it.
- **Fixed by (2026-12-23):** `Midfall/Proofs/Headline.lean`, a trusted and fingerprinted file that the library
  imports. It has one line `example : Statements.X Midfall.gen := theorem` for each of the fourteen
  statements, and restates the full types of `hypotheses_hold` and `gen_onlyTrees`. `tools/gates.py` has the
  check "a theorem for each statement": it reads the definitions of the namespace `Statements` and
  fails if one has no such line.
  - **Tried:** with a hypothesis `(_h : 2 = 2)` added to `gen_memorySafe` the build stops with
    `Headline.lean: Type mismatch`.

### I2. `release.py` can say MAY BE DEPLOYED for a checkout with `sorry` or changed statements

- **What:** its question about the proofs is the exit code of `lake build Midfall midfall-deployed-key`
  (`tools/release.py:45-52, 121-126`). A `sorry` is a warning, so the build succeeds. The axioms and the
  fingerprints are not looked at. For changed files it prints "WITH UNCOMMITTED CHANGES", and the answer
  stays the same.
- **Said and not said:** the script's docstring says that `gates.py` checks the axioms and the trusted
  files. `README.md` and `design/24-status.tex` said only "if the proofs build".
- **Effect:** the last command before a deployment can say yes where the theorems are not proved. The
  comparison of the texts, the setup and the memory test do not depend on it.
- **Found by:** reading the script and asking of each line of its answer what it rests on. It was not run
  on a tree with a `sorry`.
- **Fixed by (2026-12-23):** the question about the proofs is now the build, the forbidden words, the pinned
  statements (I1), the walk over the axioms, the fingerprints of the files and the hashes of the
  definitions, with the functions of `gates.py`. Uncommitted changes to tracked files give DO NOT DEPLOY;
  with `--allow-dirty` they do not, and the line with the verdict says so.
  - **Tried:** a gap in a proof that the search for words cannot see (the tactic `stop`) gives "the library
    rests on other axioms: [sorryAx]" and "DO NOT DEPLOY: proofs"; a tree with changes gives "DO NOT
    DEPLOY: setup, uncommitted changes". `release_selftest.py` has 16 new controls.
  - **Not seen:** MAY BE DEPLOYED, end to end, since the change. Nightfall's files are not in this repository.

### I3. The axiom gates do not see a declaration added with the kernel's check off

- **What:** Lean has an option, `debug.skipKernelTC`, that adds a declaration without the kernel's check. In
  an experiment outside the tree, `bogus : False := True.intro` was added this way. `#print axioms` says that it
  uses no axiom, and so does a copy of the walk of `tools/AxiomWalk.lean`. The text gate looks for
  `sorry`, `admit`, `native_decide`, `sorryAx` and `axiom` only (`gates.py:105`). No independent checker
  (`lean4checker`) is run.
- **Effect:** none today: the tree uses nothing of the kind.
- **Found by:** the review of the gates, which tried whether a false theorem can pass the axiom
  checks. Confirmed by the experiment.
- **Fixed by (2026-12-23), by two checks:**
  - **The text gate** refuses, in `Midfall/`, `skipKernelTC`, `addDeclWithoutChecking`, `addDeclCore`, options that
    begin with `debug.`, and `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque` and `partial`. The tree uses
    none of them.
  - **A second run of the kernel.** `tools/Recheck.lean`, started by `gates.py --recheck`, gives every
    declaration of `Midfall` and of the vendored Yul model to Lean's kernel again, from the compiled files:
    44,259 declarations of 686 modules, all accepted. It takes about 4.7 minutes and 3.6 GB, so it is
    off by default. That run was on the tree of the agent that wrote the tool, before the other changes came
    in. It was repeated on the tree with all changes on 2026-12-24, as a line of the whole
    `gates.py --recheck`: "44611 declarations of 697 modules accepted by the kernel".
  - **Tried:** `Midfall.bogus : False`, added with the kernel's check off, passes the build and the walk over
    the axioms. The text gate names it, and the second run fails with "declaration type mismatch".
- **Found while fixing it:** the text gate removes comments and strings before it searches, and took the
  code after the character literal `'"'` or after a raw string for a string. A forbidden word could hide
  there. None did. Corrected, with a case in the self-test. **Found by:** adding words to the search and
  asking what the removal does with every kind of literal.
- **Limits:**
  - The second run uses Lean's own kernel. It finds declarations that were not checked, not errors of the
    kernel. It is no independent checker: the toolchain's `leanchecker` ends in a segmentation fault
    on more than one module.
  - The search for words can be evaded by building an option's name from pieces. Only `--recheck` finds that.

### I4. Corpus tests pass on an empty folder and skip what they cannot read

- **What:**
  - `test/corpus/StageCheck.lean:96-97` prints "skipped" for any error while reading a circuit and goes on. With
    a truncated `vk.json` the test said `sha-preimage: skipped, … unexpected end of input` and ended with
    exit code 0. `README.md` said that "skipped" means options outside version 1.
  - `midfall-corpus --supported` leaves out a circuit that it cannot read and says nothing
    (`test/corpus/Cuts.lean:184`). On an empty folder it says "0 disagreements", with exit code 0.
  - `--quotient-values` and `midfall-stages opening-code` end with exit code 0 on an empty folder.
  - No test says how many circuits it expects. A folder with `poseidon` alone passes the default mode
    and `--stage`, `--plan`, `--quotient`, `--quotient-values`, `--interpreter`, `--certificate`,
    `--build` and `--supported`. `gates.py:661` takes the recorded calls from the files that are there, so a
    missing file is not noticed.
- **Effect:** none known: with the recorded folder the last run of `--stage` compared 25 circuits. But a
  damaged or missing file would turn a test into nothing, as in H1.
- **Found by:** running the programs on empty and on damaged folders.
- **Fixed by (2026-12-23):** `notRead` and `missing` in `test/corpus/Corpus.lean`, which all programs over a folder of
  circuits use. "Skipped" is said only of a circuit with an option outside version 1; any other error while
  reading is a failure. The circuits that must be there are listed in `circuits.txt` (`corpus/pin-outputs` 34,
  `corpus/direct-outputs` 27, `corpus/generated/keys` 53), and the files of recorded calls in `calls.txt`
  (`corpus/plain-proofs` 18, `corpus/accumulator-proofs` 3), which `tools/gates.py` reads. `midfall-points`,
  `midfall-accumulator-corpus` and `midfall-steps-corpus` refuse an empty run.
  - **Run** (by the agent that made the change): every mode on an empty folder, on a truncated `vk.json`
    with and without a list, and on a folder where a listed circuit is missing. All fail, with one
    exception that is right: `midfall-printed-text` reads only the `.sol` files, and fails on a truncated one. An
    empty list of calls and a truncated file of calls fail too. The numbers of circuits compared are as before
    (`--stage` 25, the default mode 23, the generated keys 53).
  - **Limits:** `--identities`, and `--direct` on the recorded direct outputs, stopped on these small folders
    because another file was missing, so for them the new tests were not seen at work. A folder without a list
    can still lack a circuit; the output says so.

### I5. Nothing ties the recorded Rust outputs to the pinned generator but a manual list

- **What:** `corpus/pin-outputs/MANIFEST.md` has the SHA-256 of 364 files. No tool reads it. 362 match;
  `helper/src/accumulator_proofs.rs` and `helper/src/calls.rs` do not. Both are sources of the program that wrote
  the folder, not outputs of the generator.
- **Effect:** "the Lean text is Rust's text" is a comparison with these files. If a recorded `.sol` were
  replaced by the Lean generator's output, every gate would pass.
- **Found by:** computing the hashes of the listed files and looking for a tool that does. What led to
  the question is not in the review's notes. Confirmed by a second computation when this entry was written.
- **Fixed by (2026-12-23):** `tools/manifest.py`, run by `tools/gates.py`. It compares every hash, asks that every file be
  listed, and that the circuits be those of `circuits.txt`.
  - **Run,** also on the integrated tree: "367 files of 34 circuits and of the helper listed, 367 there, 0
    wrong". On a copy, a changed file and a removed file were both reported.
  - **The two hashes:** commit `a30c354c` changed the two files, three to four hours after they were added. It
    changed how the helper tells the kinds of a proof's places. No recorded output changed.
  - **Found by the new tool:** two files of the helper, `generated.rs` and `shape_variants.rs`, were not listed.
    They are now.
  - **Limit:** who changes a file can change its line too. That the outputs are the pinned generator's is seen
    only by running it again.

### I6. No call with untruncated challenges, and an accumulator decoder of our own, in the tests against Rust

- **What:**
  - The theorems hold for both settings of the challenges' truncation. The one recorded key without
    truncation, `corpus/pin-outputs/poseidon--no-truncated-challenges`, has a test of its text and no
    calls. Every circuit with recorded calls has `truncated_challenges: true`.
  - Rust has an encoder of the accumulator and no decoder. The verdict called "Rust's" on such calls
    uses a decoder written for the test (`corpus/pin-outputs/helper/src/calls.rs:125-127`).
- **Effect:** the port without truncation is not compared with Rust on any call. For accumulators, a
  misreading of the format that the test's decoder and the port share would not be seen.
- **Checked and in order:** for the keys on which Rust rejects a valid proof and its contract accepts
  (the family of A5), the Lean generator refuses all (`corpus/generated/results.tsv`).
- **Found by:** the audit of the Reference's top level, which compared what the theorem quantifies over
  with what the recorded calls contain.
- **Fixed by (2026-12-23), the first point:** `corpus/plain-proofs/poseidon--no-truncated-challenges.json` has 34 calls for
  the key without truncation, with Rust's verdicts; one is accepted.
  - **Run** (by the agent that made the change): "34 calls: the port, both contracts and Rust differ on 0; 1 are
    accepted". As a control, the same calls on the key `poseidon`, which truncates, differ on the valid proof.
- **The second point is said, not changed:** Rust has no decoder to compare with. `design/21-boundaries.tex` now
  says that the verdict on these calls comes from a decoder of the test, written from Rust's encoder. A misreading
  that this decoder and the port share would still not be seen.

### I7. The conformance bundles cannot be made again, and some known-answer tests are not guards

- **What:**
  - `corpus/conformance/README.md` and the files of `test/conformance` name the program
    `conformance_export.rs` and the document `docs/conformance-schema.md`. Neither is in this tree.
  - The "replay" follows Rust's trace step by step. It does not run the port's `prepare` or `verify`. The
    reason in `test/conformance/Conformance/Replay.lean:18-29`, that the pairing cannot be computed in
    Lean, is out of date: `midfall-accumulator-proofs` runs the port on whole calls, pairing included.
  - `codecKat_endianness` (`Midfall/Reference/Exec/Transcript.lean:342`) is evaluated by nothing.
    `test/conformance/Conformance/Bls12_381.lean:281-363` writes `#eval … -- expect true`, which passes when
    the answer is `false`; `#guard` would fail.
- **Effect:** the two bundles stand as they are and cannot be made again from here. Several tests of
  `gates.py` read them.
- **Found by:** the same audit as I6. What gave it away is not in the review's notes. Confirmed by
  looking for the two files in the tree.
- **Fixed by (2026-12-23):**
  - **The exporter is back:** `corpus/pin-outputs/helper/tests/conformance_export.rs`, from commit `6ad79fc2`, with its
    feature in `Cargo.toml.txt`; the schema is `corpus/conformance/SCHEMA.md`. It asks for an output folder, so
    it cannot overwrite a stored bundle.
  - **The guards:** the nine `#eval` of `Bls12_381.lean` are `#guard`. `codecKat_endianness` is a part of
    `transcriptKats_ok`, which the build guards.
  - **The words:** the README and the comments say that Rust's trace drives the replay. So it tests the values of
    the transcript and not the order in which the port reads, and it does not run `prepare` or `verify`.
  - **Run** (by the agent that made the change): built against the pin, the exporter gives `vk.json`, `cs.json`,
    `params.json` and `instances.json` of `poseidon-testsrs` byte for byte, and the replay accepts a bundle that it
    wrote. With its expected byte changed, the guard on `codecKat_endianness` fails.
- **Not done:** the bundle `ivc` was not exported again: it needs the production setup.
  `extraction/rusttest/src/conformance_json.rs:3` still names the old place of the exporter.

### I8. The comparison with solc's syntax tree skips the constructor's probe

- **What:** `tools/solctokens.py` compares the assembly blocks that solc finds in a text with the tokens of the
  reader. When a text has three blocks it drops the first (`got = asm[1:] if len(asm) == 3 else asm`): the
  constructor's probe, which the reader compares by itself and for which it returns no tokens. The
  documents reported "81 texts, 665,921 tokens agree" without this exception.
- **Effect:** that solc reads the probe as the reader does is not tested by this tool. The reader made a
  mistake about this very block before (H7).
- **Found by:** reading the script to see what the number counts.
- **Fixed by (2026-12-23):** the probe is compared too. `test/corpus/PrintedText.lean` writes its tokens, and
  `tools/solctokens.py` leaves no block out. A second control changes a number in the probe.
  - **Run** (by the agent that made the change), with the deployed pair: 81 texts equal, 682,093 tokens agree,
    16,172 of them in the probes of 41 verifiers. solc refuses 5 texts. Both controls are found.

### I9. What the fingerprints do not cover, and who may renew them

- **What:**
  - The statements mention 438 constants of other packages (`PrimeOrderWith` of ArkLib,
    `BLS12_381.scalarFieldSize` of CompPoly, and others). They are counted and not hashed, and
    `lake-manifest.json`, `lakefile.toml` and `lean-toolchain`, which fix those packages, are not in
    `tools/statements.sha256`.
  - The change that needs `--accept-statements` can run it itself. The repository's `CODEOWNERS` has one
    general rule and none for the trusted files.
  - The approved setup points were never compared with the ceremonies (known, D6).
- **Effect:** none known. A changed definition in a package would change the meaning of a statement
  without changing a fingerprint; a reviewer would have to see it in the manifest.
- **Found by:** the review of the gates, by reading what is hashed and who can write the hashes.
- **Fixed by (2026-12-23), but for who may renew them:** the fingerprinted files now include
  `Midfall/Proofs/Headline.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and
  `vendor/yul-semantics/lakefile.toml`. `tools/TrustedClosure.lean` writes a hash of the type and value of
  each of the constants of other packages that the statements mention (451 with the new
  statements: Init 345, Mathlib 100, ArkLib 3, CompPoly 3) into
  `tools/trusted-definitions.txt`.
  - **Limit:** one step only. What those constants mention in turn is fixed by the manifest and the
    toolchain file.
  - **Not changed:** `--accept-statements` can still be run by the change that needs it. Rules for owners
    are for the repository's owner to decide. The setup points are as they were (D6).

### I10. `ALL OK` does not say what was skipped, and other small gaps of the tools

- **What:**
  - Without `--key` and `--verifier`, solc, the Aeneas library or Nightfall's keys, `gates.py` prints
    "SKIPPED" for some checks and still ends with `ALL OK` and exit code 0.
  - `release_selftest.py` prints "the deployed Nightfall pair: SKIPPED", but `gates.py:702-705` shows a
    program's output only when it fails. So the one case that must pass can be missing while the
    gate says `ok`.
  - The workflow `formal.yml` has never passed in the runs that are listed; they are of older workflows at
    that path. Its header names what it skips, and leaves out the memory test and the self-test of
    the release check.
  - `gates.py` runs `names.py` and not `listings.py`.
  - `contractName` (`test/corpus/DeployedKey.lean:74`) takes any word after `contract ` for the name. A "name"
    that contained a second contract got `ok: text … EQUAL`. The next question, the reader's, refused the
    text, so the answer as a whole was no.
- **Effect:** none known; each lets a reader believe that more was checked than was.
- **Found by:** the review of the gates, by reading the tools and the list of the workflow's runs. The
  made-up name was given to `midfall-deployed-key`.
- **Fixed by (2026-12-23):**
  - `gates.py` lists at the end every check that did not run, with its reason, and then says "ALL OK, but N
    checks did not run". With `--strict` a check that did not run is a failure. When a program passes
    and prints SKIPPED, its output is shown.
  - `gates.py` runs `tools/listings.py` (PLAN §3, decision 160, which reverses this point of decision 111).
  - `contractName` accepts only an identifier; six `#guard`s test it, and the name
    `A{}contract/**/Halo2VerifyingKey` is refused.
  - The header of `formal.yml` lists every check that the workflow does not run.
  - The count of statements in `docs/TRUSTED-DEFINITIONS.md` is taken from the tree.
  - **Not done:** the workflow has not been seen to pass.
