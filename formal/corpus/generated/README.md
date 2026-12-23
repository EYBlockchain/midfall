# Generated circuits, with Rust's outputs and verdicts

The theorems compare the generated contract with the Lean *port* of the Rust verifier (`Midfall/Reference/`).
That the port does what Rust does is tested, not proved. The 22 recorded circuits of `../pin-outputs` test it, and
the Lean generator's text, on real shapes, but each shape is there once. The keys here are made by a program, so
that many small shapes are tried: random circuits from seeds, the seven shapes of `shapes.rs` with one parameter
changed, and a few keys made by hand for the findings below. For each key there are the outputs of the Rust
generator in both quotient modes, a valid proof, copies of it with one place changed, and Rust's verdicts on them.

## The circuits

**Seeds** (`gen-SSS-…`). A seed gives a design, and the design a circuit with a valid witness. A design has:

- 2 to 13 advice columns and 0 to 10 fixed columns. The advice columns are in one, two or three phases (50, 40
  and 10 percent of the seeds). Challenges are drawn after a phase and read by the gates of a later one.
- 1 to 4 gates of 1 to 3 polynomials each, of a degree up to 8 (9 with the selector), over advice, fixed and
  instance cells at the rotations -2 to 2. A gate is switched on by a simple selector, a complex selector, a fixed
  column as a factor, or an additive selector (a trash argument). Every polynomial has the form `P - out`: the
  witness is drawn first, and the cell `out` is given the value of `P`.
- 0 to 3 lookups into fixed tables, 1 to 3 columns wide, with 1, 2, 3 or 5 parallel inputs, with or without a
  selector. The tables hold the values that are looked up.
- In 55 percent of the seeds, a permutation over some advice, fixed and instance columns, with copies.
- 0 to 17 public inputs, and `k` from 5 to 8. (`k = 4` never fits: the blinding factors and the rows that a design
  needs are more than 16.)
- In 5 percent of the seeds, a fixed column read at two rotations, to probe finding A5.

The name gives the seed, `k`, the degree of the constraint system, and the numbers of phases, gates, lookups, trash
arguments and permutation columns. `design/<name>.txt` gives the design in words.

**Changed shapes** (`variant-…`). Each of the seven shapes of `shapes.rs` with one of its seven switches turned
over, with `k` one larger, or with another tag and seed. 13 of the 63 are left out because they give the key of a
recorded shape or of another variant. (Turning over `complex-selector` never changes the key.)

**Made by hand.** `reduced-065` is the smallest key found on which solc fails as on seed 65 (finding 1);
`reduced-065-proved` is the same shape without public inputs, with a proof of the zero witness.
`probe-zero-product` is the smallest case of finding 2, and `probe-unused-fixed` of finding 3.

## Files

- `keys/<name>/`: as in `../pin-outputs`: the inputs `vk.json`, `cs.json`, `params.json`, `generator_config.json`,
  and the Rust generator's outputs with the interpreter (`Halo2Verifier.sol`, `Halo2VerifyingKey.sol`,
  `quotient_*`, `proof_evaluation_counts.json`).
- `direct/<name>/`: as in `../direct-outputs`: the outputs of the direct quotient mode.
- `calls/<name>.json`: as in `../plain-proofs`: the valid call and its changed copies, with the verdicts of the
  pinned Rust verifier and of the Rust contract (compiled with solc 0.8.30, run in revm). When solc cannot compile
  the interpreter's verifier (seed 65), the contract is the direct quotient's. `gen-276` and `probe-zero-product`
  have no calls: the Rust generator cannot put their proofs in the contract's form (finding 2).
- `design/<name>.txt`: the design.
- `status.tsv`: one line for each key that was made with a proof (seeds 0 to 319, the changed shapes, the keys
  made by hand but `reduced-065`): the number of calls, Rust's verdicts on the valid proof, whether the calls give
  the same verdicts on both Rust contracts, and a check with Rust's mock prover. The mock prover is given one cell
  of the committed instance column, so on 10 keys it complains about a gate that reads that column on another
  row. The verifier accepts their proofs.
- `results.tsv`: what each Lean check says on each key, and whether the key is kept here.
- The program: `../pin-outputs/helper/src/circuits/generated.rs` (the designs, the runs, the reduction, the
  probes) and `shape_variants.rs` (the changed shapes), and `main.patch`, which adds their commands to the helper of
  `../direct-outputs`. `make.sh` makes the keys again. `run-lean.py` runs the Lean side on them.

**Kept here: 53 keys, 15.1 MB.** Seeds 0 to 119 and the changed shapes are 170 keys, 48 MB; seeds 120 to 319 are
200 keys, 59 MB. Kept are the keys of the findings, the generated keys that a greedy cover of their features
chooses (`k`, degree, phases, gates, lookups, trash arguments, permutation, challenges, kinds of selector, lookups
without a selector, parallel inputs, rotation 2, instance cells in gates, copies), every fourth seed after that,
and two changed copies of each shape. `make.sh` makes all of them.

The setup is the PUBLIC TEST SETUP of the other folders: whoever has it can forge proofs.

## To run the test

In `formal/`:

    lake build midfall-accumulator-proofs midfall-corpus
    python3 corpus/generated/run-lean.py corpus/generated <results folder>

`run-lean.py` runs `midfall-corpus` on `keys/` four ways: the recorded facts, `--supported`, `--stage` (the
text of both layouts, byte for byte) and `--direct` (the text of the direct mode). Then it runs
`midfall-accumulator-proofs` on each key with calls, with `--refused` for the keys that the generator refuses.
Each call is run on the port and on both Lean contracts, and compared with Rust's verdicts. A key that the
generator refuses in one mode only (finding 5) has the contract of the other mode. `LEAN_NUM_THREADS` limits the
threads of each run; a third argument sets the number of runs at a time (default 2).

What it should say on this folder: the facts hold on all 53 keys; `--supported` finds 43 inside the class and 10
outside, and no disagreement with the generator; `--stage` fails on the 10 keys that the generator refuses, each
with its reason, and `--direct` on the 2 of finding 2, which the generator refuses in both modes. The full check
(`tools/gates.py`) runs the facts and `--supported` on this folder; the calls are run by hand.

To make all the keys, in a work folder outside the repository (Rust 1.90.0 with the crates in Cargo's cache, and
solc 0.8.30 named `solc` in `PATH`):

    corpus/generated/make.sh <work>                  # seeds 0 to 119; 20 minutes on a busy machine
    corpus/generated/make.sh <work> 120 200          # seeds 120 to 319
    python3 corpus/generated/run-lean.py <work>/out <results folder> 3

Two runs of `make.sh` give the same keys, texts, designs and verdicts (checked). The proofs differ: the pinned
prover takes a random number from the operating system.

## Results, 2026-12-23

`results.tsv` has every key. In short, for the 370 generated keys (seeds 0 to 319 and the 50 changed shapes):

- **Rust.** 12,372 calls. On 360 keys the pinned verifier and the Rust contract accept the valid proof, and the
  calls give the same verdicts on the contracts of both modes. On 9 the verifier panics on the valid proof and the
  contract accepts it (finding A5). Seed 65's interpreter verifier does not compile (finding 1); seed 276 has no
  calls (finding 2).
- **Recorded facts** (`midfall-corpus`): they held on 369 keys, not on seed 276 (finding 2), with the reader of
  that day. The reader now builds the key's own domain (finding 2), and they hold on all 53 kept keys.
- **The class** (`--supported`): no disagreement between the class and the generator on that day's class. 348
  keys were inside, 22 outside (finding 5). With the reader corrected, seed 276 and `probe-zero-product` are
  outside, by `counts`. The class as restated in PLAN §3, decision 123, disagreed on three keys (finding 6);
  as corrected (decision 130), on none of the 53 kept keys.
- **Text** (`--stage`): on all 348 keys inside the class, both contracts in the pin layout are byte for byte the
  Rust generator's, and the raised layout is accepted. The 22 others are refused with their reason.
- **Direct mode** (`--direct`): the text equals Rust's on all 370 keys.
- **Calls** (`midfall-accumulator-proofs`), on seeds 0 to 119, the changed shapes, the 19 keys of seeds 120 to 319
  that are refused or were made again (below), and the 4 keys made by hand with calls: 193 keys, 6,095 calls. The
  port gives Rust's verdict on every call. Both Lean contracts give the Rust contract's verdict on the 5,431 calls
  of the 170 keys that the generator accepts, the direct contract on the 225 calls of the 7 keys that it accepts in
  that mode only. 439 calls are of keys that it refuses: they test the port only. The other 181 keys of seeds 120
  to 319 had only the four checks above.

**Time.** `make.sh` took 21 minutes (800 s of processor time, with the build) for seeds 0 to 119, the changed
shapes and the keys made by hand. A Rust key takes 1 to 10 s. The four `midfall-corpus` checks take 10 to 60 s
each for 200 keys. `midfall-accumulator-proofs` took 21 to 495 s per key (median 113 s), 6.7 hours in all for
the 170 keys of seeds 0 to 119 and the changed shapes: 2.7 hours with three runs at a time on 10 cores that other
work kept busy (load average 30 to 135). On a quiet machine a key of 40 calls took about 100 s.

**Made again.** In seeds 202, 231, 290 and 301 the program first drew a copy from a cell that a gate's output
then overwrote, so the witness was not valid (the verifier and the contract rejected it, and both Lean contracts
agreed). The program is corrected; the corrected run changed no other seed of 0 to 119 (all their files compared).

## Findings

Numbered for this folder. In `../../docs/contract-improvements.md`: finding 1 is F40, finding 2 is A6 (and H9 for
the reader), finding 3 is part of A5, finding 4 is H10, finding 6 is H11.

1. **solc cannot compile the interpreter's verifier of a small key inside the class.** For seed 65 (`k = 6`, eight
   advice columns, three gates, two lookups without a selector) solc 0.8.30 with Rust's own options
   (`--via-ir --optimize --optimize-runs 200 --evm-version cancun`) stops in the verifier's assembly block:
   "Cannot swap Variable usr$f with Slot TMP[mload, 0]: too deep in the stack by 1 slots". The direct mode compiles.
   The key is inside the class, and the Lean generator writes the same text byte for byte, so its contract does not
   compile either. Nothing accepts a wrong proof: the key cannot be deployed with the interpreter. The calls, run on
   the direct contract, agree everywhere. `reduced-065` is the smallest key found: one gate
   `s0 * (a6 + f0 + a2 + a5 - a7)`, a lookup without a selector of `(a4 * a1, -(a7 * a3) + 11 * a0)` into
   `(f2, f3)`, and one of `f1 * (a1 + 8 * a0)` into `f4`. Every smaller shape that the reducer tries compiles, and so
   does a shape with the same lookups over other columns: the failure depends on how solc places the whole block on
   the stack. With `--optimize-runs 1`, or without the optimizer, it compiles; with 200, 10,000 or 1,000,000 runs it
   does not; the legacy pipeline also fails ("Stack too deep"). The theorems speak of the text and its Yul meaning,
   so they cannot see it. 1 of the 370 generated keys.
   *Found by:* the helper compiles each key's verifier with Rust's `compile_solidity` to judge its calls; seed 65
   panicked. Reduced with `pin-corpus reduce OUT 65`, then `pin-corpus probes OUT`.

2. **A key's domain can be larger than its degree, and the Lean reader does not see it.** Rust's key generation
   makes the domain from the degree of the constraint system as configured (`keygen.rs:247`), then replaces the
   selectors by fixed columns (`circuit.rs:2204-2259`). The replacement rebuilds every gate with the operators `*`
   and `+`, and `*` turns a product with the constant zero into the constant zero (`circuit.rs:1416`). A gate
   built as a tree with such a product then loses degree: the key's `cs_degree` is lower than the domain's. The
   pinned verifier and prover take the number of quotient pieces from the domain; the Rust generator takes
   `cs_degree - 1`. So its contract expects one piece less than every proof has, and `repack_proof` fails
   (`LengthMismatch`, 48 bytes). The pinned verifier accepts the proof. `probe-zero-product` is the smallest case:
   one gate `s0 * (0 * a0 * a0 * a0 + a0 - a1)`, `k = 5`: the domain is made for degree 4, the key says
   `cs_degree` 3, so the verifier wants 3 pieces and the generator plans 2. On the Lean side the
   reader built the domain again from `cs_degree` (`test/corpus/Corpus.lean`, `readKey`; corrected since: it now
   builds it from the recorded `quotient_poly_degree`), so the key that Lean read was not Rust's: `--supported` puts it inside the class and `--stage` finds the same text as Rust's. The
   recorded facts `extended_k` and `quotient_poly_degree` fail, and `midfall-generate` refuses the key for that
   reason. That check was the only guard: the third clause of `CountsAgree` (now `Midfall/Spec/Schedule.lean`) compared
   the domain that the reader made with `cs_degree`, so it could not fail, and its docstring's sentence "Rust's
   constructor of the domain makes the two equal" is not true of such keys. With the corrected reader the clause
   refuses both keys, and the docstring names the case. A circuit written with the operators
   never has the product: it is gone when the gate is made. 1 of the 370 generated keys (seed 276).
   *Found by:* seed 276: the helper panicked in `repack_proof`, and the recorded facts failed in `midfall-corpus`.
   Reduced by hand (`probes`).

3. **A fixed column that nothing reads makes the pinned verifier reject every honest proof** (another case of
   finding A5). The verifier reads one evaluation for each fixed column that is not a simple selector
   (`verifier.rs:398-401`), the prover writes one for each query. `probe-unused-fixed` (a gate `s0 * (a0 - a1)` and
   one fixed column more) is rejected by the verifier at `prepare` and accepted by the Rust contract. The Lean
   generator refuses it (`countsAgree`, whose condition is that every such column is opened once), and the port
   rejects like Rust. The title of finding A5 and the docstring of `PlanError.countsAgree` name only a column
   opened at two rotations, where the verifier panics; here it reads a value too many and rejects.
   *Found by:* the first reduction of seed 65 left a fixed column unread, and the Lean planner refused it; a probe
   gave Rust's verdict.

4. **The corpus reader did not know challenges and scaled terms in gates.** `readExpr` in
   `test/corpus/Corpus.lean` stopped with "unknown expression scaled": no circuit of `../pin-outputs` has either in a
   gate. Two arms are added (test code). 50 generated keys read a challenge in a gate and 257 have a scaled term;
   the recorded facts, which compare every node's degree, hold on all of them, and the port agrees with Rust on the
   calls of the 21 keys with a challenge that were run, valid proofs included.
   *Found by:* the first run of `midfall-corpus` on generated keys.

5. **Refusals of keys that Rust handles**, all documented. They are 22 of the 370 generated keys:
   - 9 keys read a fixed column at two rotations (finding A5; the 5 percent of seeds made for it): the pinned
     verifier panics on the valid proof, the Rust contract accepts it; the generator refuses (`countsAgree`), and
     the port gives Rust's verdict on every call, a panic on the valid one.
   - 7 keys need the instruction `fold_main` (a gate in the program without a simple selector), which version 1
     does not prove (`compilable`, condition 6, in `Gen/Plan/Quotient/Compilable.lean`). Rust accepts their proofs.
     The direct mode does not need it: the generator accepts these keys in that mode, and the calls agree on its
     contract.
   - 6 keys have opening points that would merge at `x = 0` (`pointSetsFixed`, PLAN decision 76): no permutation, no
     lookup, and a column read only at another rotation. They are the first such keys; decision 76 expected none
     among the recorded circuits.
   *Found by:* `midfall-corpus --supported`, then reading each key's design and the planner's error.

6. **The restated class was too small on three keys.** After the class was written without the planner (PLAN §3,
   decision 123), `--supported` found `gen-044`, `gen-064` and `gen-065` outside it while the generator accepted
   them. The class asked a simple selector, and proved instructions, of every gate after the fourth; the
   generator evaluates some of those gates in generated Yul (native gates), which need neither. The class now
   tests the gates of the program (decision 130).
   *Found by:* `midfall-corpus --supported` on this folder, then the planner's forms on each key.
