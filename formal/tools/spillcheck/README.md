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
- Exit code 0: nothing reserved, or no interference. 1: interference. 2: not checked, because a run
  with a well-formed proof did not end in `return true`, or the accesses could not be split.
- `selftest.py` runs the tool where the answer is known: two contracts, two with a planted overlap,
  one whose runs stop early. `tools/gates.py` runs it, with the deployed pair if it has the paths.

## Method

1. Compile to optimized IR twice: as deployed, and with the optimizer's `stackAllocation` step
   off. The second has no variable moved to memory.
2. Read the reservation from `mstore(64, memoryguard(N))`. `N = 0x80`: nothing to check.
3. Run both on the same random well-formed proofs (`yulrun.py`); each must end in `return true`.
   Then on one rejected input, and with each precompile call failing in turn.
4. Split the deployed run's accesses to `[0x80, N)` into solc's and the verifier's. Check the
   split: the verifier's part must equal, in order, all accesses of the unmoved run.
5. Report every read by one party of a byte the other wrote last, and compare what is visible
   from outside: hash inputs, precompile inputs, the result.

## What it is not

- Not a proof: it covers the executed paths. It prints the statements it did not execute.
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
| `yulrun.py` | Yul interpreter for solc's optimized IR, with memory ownership tracking |

## Result on the Nightfall verifiers (block size 8: 2026-12-21; block size 64: 2026-12-22)

solc 0.8.35 and 0.8.30, via-IR, optimizer setting `runs = 200`: `[0x80, 0x8e0)` reserved, 66 of 67 slots
used, no interference, outside view equal to the unmoved code on every run. The inputs are the default ones:
three random proofs, one malformed proof, and each of the 18 precompile calls failing in turn. For block size 64
also 200 more random proofs, and 15 with an accumulator coordinate 0 (register entry F14).

`--runs` is the optimizer's setting. The number of proofs is the number of `--seeds`.

## Result on the Sepolia deployment in the repository (2026-12-21)

`proofs/solidity-verifier/deployments/sepolia/moonlight-wrap`, solc 0.8.30, via-IR, optimizer
setting `runs = 200`, no metadata: the compiled runtime equals the recorded on-chain bytes outside the immutable.
`[0x80, 0x8e0)` reserved, 66 of 67 slots used, no interference, outside view equal to the
unmoved code on every run.
