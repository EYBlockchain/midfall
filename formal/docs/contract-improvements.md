# Bug register and improvement notes

Everything the formalisation finds wrong, fragile or needlessly hard in the Solidity verifier
contract and in the Rust generator that emits it. Finding these is a goal of the work, not a side
effect.

- **Target of the references:** `main` at `33281c58`. Template paths are under
  `proofs/solidity-verifier/templates/partials/`.
- **The Rust generator is not changed by this work.** A bug is fixed in the Lean generator, or
  kept as a named exclusion, and recorded here for whoever maintains the Rust side.
- **Nothing here is confirmed by a test or a proof yet.** Every entry is "read in code" until its
  status says otherwise.

## How an entry gets here

1. A block lemma, a stage of the algebra theorem, the coverage proof or the byte-identity gate
   does not close, or an analysis pass reads something suspicious.
2. The cause is classified: verdict difference, generator bug, hardening, assurance gap,
   structure, hygiene.
3. A falsifier is attached when one exists: a Lean `example` with concrete values, or a call
   replayed in revm.
4. The entry gets a severity and a status, and the status is updated when a proof or test settles
   it.

Severity: **high** = a bad proof could be accepted; **medium** = honest proofs rejected, or a
check that does not check what it claims; **low** = latent, unreachable with today's keys;
**info** = design or documentation.

## Register

| ID | Title | Kind | Severity | Status |
| --- | --- | --- | --- | --- |
| A1 | Lookup with a zero denominator | verdict difference | high | read in code; exclusion |
| A2 | Challenge `x` with `x^n = 1` | verdict difference | medium | read in code; exclusion |
| A3 | Batched accumulator pairing | verdict difference | high | read in code; exclusion |
| A4 | Point-pair accumulator rejects identity points | verdict difference | info | read in code; by design; Reference decoder rejects them too |
| B1 | `x = 0`, `x3` on an opening point, zero in `f_eval` | same verdict | info | read in code |
| B2 | Point validation is indirect | hardening | medium | read in code |
| B3 | Accumulator validated before the instance range check | hardening | low | read in code |
| B4 | Pairing result tested by its low bit | hardening | info | read in code |
| B5 | Identity flag makes the coordinate words free | hardening | low | read in code |
| B6 | The verifier does not check the key representation or the decider | by design | info | read in code |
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
| F1 | Lagrange table missing from the memory layout | generator bug | medium | read in code; fixed in the Lean layout |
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
| F14 | The memory layout starts where solc puts spilled stack variables; `memory-safe` is false | compiler hazard | latent: the two share memory in the deployed build but never collide (measured) | shell model; fixed in the Lean generator (decision 33) |
| E1 | Sepolia demo cannot be regenerated | hygiene | info | |
| E2 | Nested CI workflow probably never runs | hygiene | low | not confirmed |
| E3 | Nightfall contracts renamed, inputs not kept | hygiene | info | |
| E4 | Text printed that nothing uses | hygiene | info | read in code |
| E5 | Two comments in the transcript say the wrong thing | hygiene | info | read in code |
| E6 | Tracked contract dumps are older than the generator | hygiene | info | dates checked; difference reported by the corpus agent |
| E7 | `midnight-aggregation` does not compile with its default features at the pin | hygiene | info | reported by the corpus agent; not re-run |

## A. Places where the contract and the Rust verifier give different verdicts

Each of A1 to A3 is a named exclusion in the headline theorem. Fixing one in the Rust generator
or the Rust verifier removes its exclusion.

### A1. Lookup with a zero denominator

- **Rust:** `proofs/src/plonk/logup.rs:458-461` computes `product * f.invert().unwrap()` and panics
  when `f + beta = 0`, so the verifier rejects.
- **Contract:** the native lookup block builds each partial product as prefix times suffix, with
  no inversion and no zero check (`src/lowering/quotient.rs:1662-1703`; the legacy emitter does
  the same at `src/lowering/quotient_numerator/yul_emit.rs:412`, `496-500`).
- **Direction:** the contract returns a verdict, possibly accept, where Rust rejects.
- **Suggested change:** revert when the denominator product of a chunk is zero (one `iszero` per
  chunk, on a value already computed).

### A2. Challenge `x` with `x^n = 1`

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

- **Contract:** `verifier/FinalPairing.yul:14-59` derives `alpha` from Keccak over a domain tag and
  four points and makes one pairing call.
- **Rust:** two separate checks (`proofs/src/poly/kzg/msm.rs:284` and
  `circuits/src/verifier/accumulator.rs:139`).
- **Direction:** the contract may accept where Rust rejects, when both equations fail and the
  `alpha` combination cancels. It never rejects when both hold.
- **Suggested change:** two pairing calls. Costs roughly one extra two-pair pairing call in gas
  (estimate from EIP-2537 pricing).

### A4. Point-pair accumulator rejects identity points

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

## B. Same verdict, but worth making explicit

### B1. `x = 0`, `x3` equal to an opening point, zero in `f_eval`

- Both sides reject: the contract through `scalar_inv` reverting on zero, Rust through
  `DuplicatedQuery` (`proofs/src/poly/kzg/utils.rs:57-59`) or an `unwrap` panic
  (`proofs/src/poly/kzg/mod.rs:479`).
- In `f_eval` the contract inverts one product per point set and Rust inverts each factor; both
  fail exactly when some factor is zero.
- **Suggested change:** an explicit early revert on `x = 0`.
- **Open:** Rust compares `Linear` commitments by value (`proofs/src/poly/query.rs:129`). Whether
  two can coincide at run time and merge point sets in Rust only is not analysed.

### B2. Point validation is indirect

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

- `validate_public_accumulator` runs (`verifier/VkLoading.yul:116-132`) before instances are
  checked to be below `r` (`verifier/TranscriptProofParser.yul:63`, `68`), so accumulator scalar
  words reach G1MSM unchecked. Every such input still reverts later.
- **Suggested change:** range-check first, so the agreement does not depend on a deferred revert.

### B4. Pairing result tested by its low bit

- `ec_pairing` ends with `ret := and(ret, mload(scratch))` (`verifier/AssemblyHelpers.yul:227-231`).
  With `ret` equal to 1 this keeps bit 0 of the precompile's output word, so any odd word counts
  as "pairing holds", not only the word 1.
- No effect with a conforming precompile, which returns exactly 0 or 1.
- **Effect on the proof:** the meaning of this block says "bit 0 of the output is 1". That it
  means "the pairing product is one" comes from the precompile hypothesis.
- **Suggested change:** `eq(mload(scratch), 1)`.

### B5. Identity flag makes the coordinate words free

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

- Rust's `verify_final` checks that the instance's key representation is the verifying key's and
  that the application's decider accepts the state (`aggregation/src/ivc/verifier.rs:119-125`).
  The contract checks neither.
- By design: the contract's own comment says application contracts must bind the meaning of the
  instances, "expected IVC outputs" included.
- **Effect on the proof:** none. The Reference verdict is the proof check and the accumulator
  check, not `verify_final`. Listed so that nobody reads the theorem as covering `verify_final`.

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

- Completeness then depends on the gas remaining at each call. A literal gas argument per call
  site would turn "enough gas" into a fixed inequality, and would allow verified Yul compilers
  that reject `gas()`.

### C2. Memory regions reused across phases

- The transcript buffer, the PCS pairing scratch and both return frames start at `0x80`; the
  accumulator batch frame is at `0x100` and the final pairing frame at `0x300`, inside the
  transcript buffer; batch-inversion scratch shares bytes with the selector buckets; the final MSM
  frame shares bytes with the quotient state (`src/lowering/layout/memory.rs:581-939`).
- **Effect on the proof:** no global "all regions are disjoint" invariant exists. The design
  tracks which slots are live (SPEC.md §5.2).
- **Suggested change:** disjoint regions, paid for in memory-expansion gas.

### C3. Two layout fixpoints with iteration caps

- `src/lowering/vk.rs:363-379` iterates on `VK_MPTR` at most three times, then panics.
- `src/lowering/vk.rs:182-222` iterates on the quotient payload reservation at most eight times,
  then panics. Bytecode operand widths depend on addresses, which depend on the payload length.
- Neither has a termination argument in the code.
- **Effect on the proof:** the coverage theorem must show convergence for every supported input.

### C4. Fixed-size windows

- At most 28 distinct rotations, 65 commitments in a point set, 56 evaluations over all sets
  (`src/lowering/layout/mod.rs:564-568`; checked at `layout/memory.rs:998-1021`). These are bounds
  in the supported class.

### C5. On-chain quotient certificate hash

- `verifier/VkLoading.yul:82-89` compares a header word with a constant. The verifying key is
  already pinned by code hash, so the check detects drift between generator runs and adds no
  protection against a proof. See also F7.

### C6. Interpreter stack checked offline only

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

- `fold_main` does `mstore(N, mulmod(mload(N), y, r))` and then
  `mstore(N, addmod(mload(N), q_eval, r))`
  (`quotient_numerator/QuotientNumeratorBlock.yul:1130-1140`). One store of
  `addmod(mulmod(mload(N), y, r), q_eval, r)` gives the same word and saves a store and a
  load per identity. `fold_selector` has the first store alone, so the split is not needed
  there either. Not changed: the output must match the pin.

### C8. The transcript tests `success` twice

- `TranscriptProofParser.yul:68` reverts when `success` is zero, right after the instance
  loop. Line `:420` tests it again at the end of proof parsing, with a comment saying that it
  carries failures from the instance reads.
- Nothing between the two assigns `success`: its only assignment in the partial is `:63`,
  inside the instance loop. In the deployed Nightfall verifier these are lines 966 and 1232,
  with no assignment in between.
- The second test can go. Kept by the Lean generator, for byte identity.

### C9. Seventeen multiplications by one in the deployed quotient program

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

- Permutation, lookup and trash identities are emitted as strings and re-parsed into the quotient
  expression tree (`src/lowering/quotient.rs:911-919`). Building the tree first and printing it
  once would remove a parser from the generator.

### D2. G1 generator assumed, not checked

- `src/lowering/vk.rs:69-72` hard-codes `G1Affine::generator()` and assumes it equals
  `params.g[0]`. A check at generation time would turn the assumption into a failure.

### D3. Native-gate choice made by counting substrings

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

Found by reproducing pieces of the deployed Nightfall verifier byte for byte from a syntax tree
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

- The multiplicity section is printed when `num_lookups != 0`
  (`TranscriptProofParser.yul:142`); the helper and accumulator section when
  `lookup_h_plus_acc != 0` (`:195`), which is the sum of the per-lookup chunk counts plus
  `num_lookups` (`src/lowering/artifacts.rs:134`).
- The two are equivalent because `num_lookups` is the length of the chunk list
  (`src/lowering/protocol/mod.rs:346`). The render model stores both as separate public
  fields, and its test fixtures set them separately (`render/models.rs:1035`, `:1076`).
- The Lean plan record has one list and derives the count from it.

## F. Generator bugs and hazards

### F1. Lagrange denominator table is not in the memory layout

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
- **Decided (2026-12-21):** the Rust generator is not changed. The Lean layout registers the
  table. While it fits, the Lean output is byte-identical to the Rust output. When it does not,
  the Lean generator moves the later slots up; its output then differs from the Rust output in
  those addresses and in what is derived from them (bytecode operand widths, key contract length
  and code hash).
- **Consequence:** the Rust generator keeps emitting broken contracts from 168 instances upward.
- **Further evidence (2026-12-21):** the scratch area for the batch inversion of this same table
  is sized from the table's length (`src/lowering/layout/memory.rs:1041-1059`), so the length was
  known to the layout code; only the table itself was left unregistered.

### F2. `selector_accumulators` has the wrong lifetime label

- Labelled `Phase(PcsFinalMsm)` (`src/lowering/layout/memory.rs:767-773`) but written in the
  quotient phase and read through to the final MSM. Latent today because nothing else is placed on
  those bytes.
- More generally, a lifetime is one phase label with no order: nothing ties it to where the
  templates read and write, and the validator cannot see a write that was never registered.

### F3. Linearization trace scratch is not in the layout

- `verifier/QuotientAndLinearization.yul:102-121` writes `(nq + nsel) * 0xa0` bytes after the
  selector buckets with no region reserving them. Trace builds only.

### F4. A drift check that compares a value with itself

- `src/lowering/plan.rs:253-259` compares `kzg::memory_requirements` with the same function called
  again on the same inputs.

### F5. Lagrange code assumes two negative rotations

- `verifier/Lagrange.yul:49-69` assumes `num_neg_lagranges >= 2`. With one, the instance loop
  would start at the wrong slot. Midnight's `rotation_last` makes this unreachable today, and no
  generation-time check states it.

### F6. Pairing-batch domain tag is 29 bytes

- `PAIRING_BATCH_DOMAIN_TAG_HEX` (`src/lowering/layout/mod.rs:149-150`) has 58 hex digits. The
  stored word is three zero bytes, the tag, then eight zero bytes, which contradicts the
  "right-padded" comment. Harmless, since the tag is local to the verifier.

### F7. Executed quotient code and certified expression are built separately

- For inline and native gates, the Yul that runs comes from the evaluator's text lines, while the
  expression that enters the certificate hash is built by `quotient_expr_from_expression`
  (`src/lowering/quotient.rs:754-760`).
- For permutation, lookup and trash, the certified expression is re-parsed from evaluator text
  (`quotient.rs:815`, `832`, `858`), while the code that runs is a separate structured block.
- Nothing cross-checks either pair. The on-chain certificate hash therefore commits to a
  description of the identities, not to the code that evaluates them.
- **What the formalisation does about it:** the block lemmas are about the code that runs.

### F8. Accumulator fixed bases sorted by name string

- `src/lowering/artifacts.rs:187` sorts the fixed bases by their names, so
  `self_vk_fixed_com_10` comes before `self_vk_fixed_com_2`. This is right only if the circuit
  side orders its fixed-base scalars the same way. Not checked against the circuit code.

### F9. Dead lookup branch that would be wrong if reached

- The `k == 0` branch of the native lookup block emits 0 where the Rust verifier would produce
  the helper value (`src/lowering/quotient.rs:1598-1608`). Unreachable, because chunks are never
  empty (`proofs/src/plonk/logup.rs:328-329`).

### F10. No code-size check at generation

- Nothing checks the EIP-170 limit on the emitted verifier. Only a test helper lifts the limit
  (`src/evm.rs:521`). A key with a large inline quotient can produce a contract that cannot be
  deployed.

### F11. Precompile smoke test omits modexp

- The constructor's smoke test covers MCOPY, G1ADD, G1MSM and the pairing
  (`verifier/PrecompileSmoke.sol:3-54`), not `0x05`.

### F12. Challenge truncation is a build switch that the contract does not record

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

- `RenderDiagnostics::default()` takes `trace` and `gas_checkpoints` from the cargo features
  the crate was built with (`src/api.rs:469-478`). A caller that uses the default in a build
  with tracing enabled prints trace code into the contract.
- Same class as F12: the build decides what the contract is, and the contract does not record
  it. **Lean generator:** both are explicit fields of the input, fixed to off in v1.

### F17. Two low frames are placed by a size and a literal, and share one word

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

- `permutation_chunk_len = cs_degree - 2`, then `div_ceil(permutation_chunk_len)`
  (`src/lowering/protocol/mod.rs:334-338`). For a degree of 2 this divides by zero; below 2 the
  subtraction underflows.
- Probably unreachable: the constraint system's degree is at least 3 when it has a permutation.
  The Reference states it as `3 ≤ csDegree` in the key's well-formedness.
- **Lean generator:** refuses the input with an error.

### F14. The memory layout starts where solc puts spilled stack variables

**It concerns the compiled bytecode, which the theorems do not reach. Measured 2026-12-21: the
deployed Nightfall verifier shares memory with solc's variables, and the two never collide.**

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

Both with via-IR, optimizer on, 200 runs, EVM version cancun. Binaries from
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
- **Limits.**
  - It is a test of executed paths, not a proof.
  - It is run on the optimized IR, the last Yul before code generation, not on bytecode.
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

- `deployments/sepolia/moonlight-wrap` records no generator commit and no input digest, its circuit
  lives in another repository, and three later commits changed what the generator emits.
- **Suggested change:** record the generator commit, the input digests and the flags in
  `deployment.json`, and add a test that regenerates the files and compares them.

### E2. Nested CI workflow

- `proofs/solidity-verifier/.github/workflows/ci.yml` is not in the repository's root workflow
  directory, so it probably never runs. Not confirmed.

### E3. The Nightfall contracts are renamed after generation, and their inputs are not kept

- `nightfall_4_PV` generates `fee_12345/block_size_{8,64}` with this generator at `33281c58`, then
  rewrites the two `contract` names. The verifying key, the SRS and the generation manifest are not
  committed, and no test regenerates the files.
- **Suggested change:** commit the raw render's hash, the input digests and the rename rule.

### E4. Text printed that nothing uses

- The accumulator decode helpers are printed when no accumulator is configured:
  `AccumulatorHelpers.yul` is included unconditionally (`contracts/Halo2Verifier.sol:106`) and
  its lines 1 to 212 are outside the `expected_has_accumulator` condition at `:214`.
- `QUOTIENT_RETURN_MPTR` and `TRACE_U256_MPTR` are printed in every build
  (`Constants.sol:142`, `:144`).
- No effect on the verdict. Byte identity makes the Lean generator print them too.

### E5. Two comments in the transcript say the wrong thing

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

- `proofs/solidity-verifier/target/*-dump` holds generated contracts under version control. They
  were last changed on 2026-05-22, before the on-chain certificate hash was added
  (`46d28d29`, 2026-11-03). They are not what the pin prints. Do not use them as references;
  `corpus/pin-outputs` replaces them for this project.

### E7. `midnight-aggregation` does not compile with its default features at the pin

- Reported by the corpus agent, not re-run: error E0277 at
  `aggregation/src/light_aggregator/mod.rs:452`, a missing `TranscriptInputBytes` bound. It
  compiles with `truncated-challenges`, which removes that module.

### F19. A constant slot is checked, then more constants are added, then the slot is assumed to fit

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

- `quotient_numerator/vm/mod.rs:1143-1151` narrows the bucket index to one byte and the gap to
  two with `expect`. A circuit with 257 simple selectors and a bytecode gate on the last one
  panics instead of returning a typed error (compiler inventory, finding 5; not run).
- **In the Lean port:** an error value.

### F22. The configured number of public inputs is not compared with the circuit

- `try_new` validates the instance columns and the accumulator encoding
  (`builder/api.rs:36-78`) and stores `config.num_instances` unchecked. The verifying key does not
  carry the count, so the generator cannot check it alone; it could take it from the circuit
  or say so in its documentation.
- Seen: a circuit with 16 public inputs was rendered with 19 without an error
  (`corpus/pin-outputs/ivc-decider--acc-point-pair`). That output is a sample of text only.
- **Effect:** an honest proof is rejected. In the theorems the count is part of the input `I`,
  and `Reference.Accepts` uses the same count, so they speak about the configured number.

### F23. The API documentation of the bytecode hash omits the domain string and length

- `api.rs:289` says "Keccak256 over the quotient VM bytecode bytes". The code hashes a domain
  string, the length as eight bytes, then the bytes (`lowering/diagnostics.rs:174`, `:408-416`);
  the hash of the constants likewise. A port must follow the code.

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

