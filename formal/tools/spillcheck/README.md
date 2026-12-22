# spillcheck

Deployment gate for register entry F14 (`formal/docs/contract-improvements.md`).

**Question.** In a compiled verifier, does solc keep stack variables in memory that the
verifier's own assembly also uses, and do the two ever read each other's bytes?

**When it is needed.** For a verifier generated with the pinned layout (low regions from
`0x80`). The raised layout does not need it (`formal/docs/SPEC.md` §12.1).

## Use

```bash
python3 -I spillcheck.py SOLC VERIFIER.sol KEY.sol [--runs 200] [--seeds 0,1,2] [--keep DIR]
```

- `SOLC`: the solc binary the deployment uses.
- `VERIFIER.sol`, `KEY.sol`: the generated verifier and its key contract.
- `--keep DIR`: keep the two IR files there.
- Exit code 0: nothing reserved, or no interference. 1: interference. 2: could not decide.

## Method

1. Compile to optimized IR twice: as deployed, and with the optimizer's `stackAllocation` step
   off. The second has no variable moved to memory.
2. Read the reservation from `mstore(64, memoryguard(N))`. `N = 0x80`: nothing to check.
3. Run both on the same random well-formed proofs and on one rejected input (`yulrun.py`).
4. Split the deployed run's accesses to `[0x80, N)` into solc's and the verifier's. Check the
   split: the verifier's part must equal, in order, all accesses of the unmoved run.
5. Report every read by one party of a byte the other wrote last, and compare what is visible
   from outside: hash inputs, precompile inputs, the result.

## What it is not

- Not a proof: it covers the executed paths. It prints the statements it did not execute.
- Not bytecode: it runs solc's optimized IR, the last Yul before code generation.
- Not a verifier: the curve precompiles are stubs and the pairing check answers 1, so that the
  whole accepting path runs without a valid proof. MODEXP and Keccak-256 are exact; the key
  contract's code hash check is the real one.

## Files

| File | Content |
| --- | --- |
| `spillcheck.py` | the gate: compile, run, split, report |
| `yulrun.py` | Yul interpreter for solc's optimized IR, with memory ownership tracking |

## Result on the Nightfall verifier (2026-12-21)

solc 0.8.35 and 0.8.30, via-IR, 200 runs: `[0x80, 0x8e0)` reserved, 66 of 67 slots used, no
interference, outside view equal to the unmoved code on every run.

## Result on the Sepolia deployment in the repository (2026-12-21)

`proofs/solidity-verifier/deployments/sepolia/moonlight-wrap`, solc 0.8.30, via-IR, 200 runs, no
metadata: the compiled runtime equals the recorded on-chain bytes outside the immutable.
`[0x80, 0x8e0)` reserved, 66 of 67 slots used, no interference, outside view equal to the
unmoved code on every run.
