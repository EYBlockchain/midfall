# spillcheck

Deployment gate for register entry F14 (`formal/docs/contract-improvements.md`).

**Question.** In a compiled verifier, does solc keep stack variables in memory that the
verifier's own assembly also uses, and do the two ever read each other's bytes?

**When it is needed.** For a verifier generated with the pinned layout (low regions from
`0x80`). The raised layout does not need it (`formal/docs/SPEC.md` §12.1).

## Use

```bash
python3 -I spillcheck.py SOLC VERIFIER.sol KEY.sol [--runs 200] [--seeds 0,1,2] [--words 8=0,14=0]... [--keep DIR]
python3 -I selftest.py SOLC ../../corpus/pin-outputs [KEY.sol VERIFIER.sol]
```

- `SOLC`: the solc binary the deployment uses.
- `VERIFIER.sol`, `KEY.sol`: the generated verifier and its key contract.
- `--keep DIR`: keep the two IR files there.
- `--words i=v,j=w`: public input `i` is `v`, `j` is `w`; the others are random. May be repeated, one
  set of runs for each. An accumulator made of points and scalars has two words that must be 0 or 1
  ("this point is the identity"): for `ivc-decider` give `--words 8=0,14=0 --words 8=1,14=1`.
- Exit code 0: nothing reserved, or no interference. 1: interference. 2: not checked. The last line,
  the verdict, says why: a run with a well-formed proof did not end in `return true`, the accesses
  could not be split, solc moved variables in the creation code, or **statements that no run executed
  may touch solc's memory, and some call may reach them**. `tools/release.py` takes only code 0 with a
  clean verdict as a yes.
- The clean verdict has two forms: `no interference on the executed paths.`, and the same with `; N
  other statements that may touch solc's memory cannot run with this key`. The second is about this key
  only: with another key the same verifier text must be checked again.
- `selftest.py` runs the tool where the answer is known: recorded contracts, copies with one line added
  that must be reported, or must be set aside (its docstring lists the places), a key changed so that its
  program uses the arm that the recorded programs do not use, and one contract whose runs stop early. It
  also runs `reach.py` on small programs and on 500 random ones. `tools/gates.py` runs it, with the
  deployed pair if it has the paths.

## Method

1. Compile to optimized IR twice: as deployed, and with the optimizer's `stackAllocation` step
   off. The second has no variable moved to memory.
2. Read the reservation from `mstore(64, memoryguard(N))`. `N = 0x80`: nothing to check.
3. Run both on the same random well-formed proofs (`yulrun.py`); each must end in `return true`.
   Then on one rejected input, with each precompile call failing in turn, and the getter.
4. Split the deployed run's accesses to `[0x80, N)` into solc's and the verifier's. Check the
   split: the verifier's part must equal, in order, all accesses of the unmoved run.
5. Report every read by one party of a byte the other wrote last, and compare what is visible
   from outside: hash inputs, precompile inputs, the result.
6. List the statements that no run executed and that may read or write `[0x80, N)` (`unrun.py`). One is
   left out only if the text shows that it cannot: an access of length 0 (`revert(0, 0)`), or an
   address whose interval, by interval arithmetic, lies outside. A name has an interval only if it is
   defined once and never assigned.
7. Of these, set aside those that cannot run in any call with this key (`reach.py`, below). If one is
   left, the verdict is NOT CHECKED, and its line in the output says which decision leads to it.
8. Before all this, run the creation code, i.e. the constructor (below).

## Which statements can run with this key

The quotient's interpreter has arms for instructions that a given program does not use. No run executes
them, and their addresses come from the program, so their text does not bound them. But the program is in the
key contract, and the verifier checks that contract's code hash on each call. So which arms run is fixed by the
key. `reach.py` makes this precise: it runs the code once more, with everything that depends on the call
**unknown** (calldata, gas, the value sent, the success and the answer of every call, ...) and everything
that the key fixes known.

- A decision on a known value goes one way. A decision on an unknown value goes **both** ways, and what
  differs between the two afterwards becomes unknown: variables and bytes of memory. So a value that depends
  on the call only through a decision is unknown too. A side that always stops the call adds nothing.
- A store at an unknown address makes unknown all bytes that it can reach; without a bound in the text,
  the whole memory, the program included.
- A loop whose end is not known is repeated until nothing changes any more.

**The argument.** By induction along any call: until it stops, each statement it comes to has been reached
by this run, with known values that are the values of the call. So a statement that was not reached cannot
run, whatever the data. A statement that was reached and not executed by the tests keeps the test of
step 6: for instance a store before a `revert`, behind a test of the calldata.

*Why not simply ask that every decision on a value of the call stops on its other side?* That argument is
right too, but it decides nothing here: these verifiers have such decisions that go on, as `if success { ... }`
around each precompile call of the end, or the early `leave` of the batch inversion.

**What it assumes.**
- The key contract is the one examined: its code, not its address, which is left open. This is the
  hypothesis `Linked` of the theorems; the constructor and each call check the code hash.
- This reading of Yul is right. `reach.py` uses the arithmetic of `yulrun.py` and has its own control flow.
  The two are compared: each statement that a test run executed must have been reached, or the answer is NOT
  CHECKED; and the same on random programs (`reachfuzz.py`).
- The two immutable slots of the contract hold one value, the key's address. With more than one immutable,
  or a builtin that it does not know, `reach.py` gives up and every unexecuted statement counts.

**What it does not say.** Nothing about the statements that do run: these are tested, on the values tried.
Nothing about the creation code, where every unexecuted statement counts. And no theorem was proved: it is
an argument about a Python program.

## The creation code

The constructor runs once, when the contract is deployed. Its probe writes from `0x80` in the pinned
layout, where solc's own creation code keeps the immutable; solc's argument is at `0xa0`, and the runtime
code that it returns is copied over all this. The tool runs solc's optimized creation IR in the same
interpreter, with the real creation bytecode, a key address as the argument, and each byte marked with who wrote it
last. Here the owner of an access is told by the source range that solc prints with it: inside an
`assembly` block it is the verifier's, elsewhere solc's.

- Runs: the right key contract; one with a changed byte; each of the three precompile calls failing.
- Asked: no party reads a byte of the other; the first run returns solc's runtime bytecode with the
  key's address in its immutables, byte for byte, and the others revert; hash and call inputs and the
  result are those of the compile without moved variables; no statement left unexecuted may touch
  memory at `0x40` or above.
- Not covered: a creation code in which solc moved variables to memory (the verdict is then NOT CHECKED;
  no recorded verifier has one), a constructor with other arguments than one key address (embedded
  key, external quotient), and what this tool never covers: other compiler settings, the bytecode. In
  the runs the curve precompiles answer the probe's points at infinity with infinity.

## What it is not

- Not a proof: it covers the executed paths, and the values that were tried on them. It prints the
  statements it did not execute, and those among them that may touch solc's memory.
- Not bytecode: it runs solc's optimized IR, the last Yul before code generation. It compiles the
  source again with fixed settings (via-IR, cancun, the standard optimizer steps, `--runs`); a
  deployment with other settings is not covered.
- Not a verifier: the curve precompiles are stubs and the pairing check answers 1, so that the
  whole accepting path runs without a valid proof. MODEXP and Keccak-256 are exact; the key
  contract's code hash check is the real one.

## Files

| File | Content |
| --- | --- |
| `spillcheck.py` | the gate: compile, run, split, report |
| `selftest.py` | the tool on contracts with a known answer; a gate |
| `unrun.py` | which statements that no run executed may touch solc's memory |
| `reach.py` | which statements can run at all with this key |
| `reachfuzz.py` | random programs: `reach.py` against `yulrun.py` |
| `yulrun.py` | Yul interpreter for solc's optimized IR, with memory ownership tracking |

## Results (2026-12-23)

solc 0.8.30 and 0.8.35, `runs = 200`; the same with both. The creation code is clean in all.

| Verifier | Reserved | Verdict | Set aside (IR lines) |
| --- | --- | --- | --- |
| `poseidon` | `[0x80, 0x3c0)` | clean | none |
| `ivc-decider` | `[0x80, 0x8e0)` | clean | 7: 662, 717, 728, 729, 731, 734, 737 |
| `ivc-decider--acc-point-pair` | `[0x80, 0x8e0)` | clean | 7: 623, 678, 689, 690, 692, 695, 698 |
| `moonlight-wrap`, the Sepolia deployment | `[0x80, 0x8e0)` | clean | 7: 692, 747, 758, 759, 761, 764, 767 |
| Nightfall, block size 8 | `[0x80, 0x8e0)` | clean | 7: 623, 678, 689, 690, 692, 695, 698 |

**The 7 statements** are in the interpreter's arm for opcode `0x21` (`modarith7`):

- `mstore(q_sp, q_top)` under `if q_has_top`, which saves the top of the stack before the arm starts; in
  these programs the stack is empty there;
- the six of the loop `q_pair_block`, for products of two 7-limb numbers, of which these programs have
  none. Three of them are solc's own accesses, for a loop counter that it keeps at `0x80`.

In none of these verifiers is there a store at an address that depends on the call.

**With a key that uses the loop** (`selftest.py`, `arm_used`: one instruction of the program of
`ivc-decider--acc-point-pair` written anew) the six statements run, without interference; only the first of
the 7 is set aside. This is one changed program, not a statement about every key.

## Earlier results: the executed paths

The verdicts below were given before the tool looked at unexecuted statements. What they say of the executed paths
stands.

### Result on the Nightfall verifiers (block size 8: 2026-12-21; block size 64: 2026-12-22)

solc 0.8.35 and 0.8.30, via-IR, optimizer setting `runs = 200`: `[0x80, 0x8e0)` reserved, 66 of 67 slots
used, no interference, outside view equal to the unmoved code on every run. The inputs are the default ones:
three random proofs, one malformed proof, and each of the 18 precompile calls failing in turn. For block size 64
also 200 more random proofs, and 15 with an accumulator coordinate 0 (register entry F14).

`--runs` is the optimizer's setting. The number of proofs is the number of `--seeds`.

### Result on the Sepolia deployment in the repository (2026-12-21)

`proofs/solidity-verifier/deployments/sepolia/moonlight-wrap`, solc 0.8.30, via-IR, optimizer
setting `runs = 200`, no metadata: the compiled runtime equals the recorded on-chain bytes outside the immutable.
`[0x80, 0x8e0)` reserved, 66 of 67 slots used, no interference, outside view equal to the
unmoved code on every run.
