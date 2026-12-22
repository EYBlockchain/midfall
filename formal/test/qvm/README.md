# `test/qvm`: the deployed quotient program, run through the check

The quotient interpreter's theorems (`Midfall/Examples/Qvm.lean`) hold for every program and every
native body that meet their hypotheses. This test evaluates those hypotheses on a deployed
contract: the program stored in its verifying-key contract, and the bodies of the native arms
printed in its verifier. It is compiled code, not a proof. The two files are read at run time;
nothing of them is stored here.

```
lake build midfall-qvm-deployed
lake exe midfall-qvm-deployed <path>/Halo2VerifyingKeyFee12345B8.sol <path>/Halo2VerifierFee12345B8.sol
```

Not a default target. Exit code: 0 when the last line is `OK`, 1 when a verdict is not as expected
or a file cannot be read as described below, 2 when the arguments are wrong.

| File | Contents |
| --- | --- |
| `NativeBody.lean` | A parser for the Yul the native bodies use, and the annotator: the slot of every memory access and the length of every loop, from the known values of the variables |
| `QvmDeployed.lean` | The deployed memory map, the program's decoder, the comparisons and the verdicts |

Neither the decoder, the parser nor the annotator is trusted: the decoded program is encoded again
and compared with the stored bytes; the annotated bodies are erased and compared with the parsed
syntax trees; and the check verifies every annotation. The parser is trusted to read the text as
solc does.

## What it prints

1. The program's size and instructions; that its encoding is the stored bytes; that the model's
   payload is the key's; that the model's addresses are the deployed ones (table below).
2. (a) `Qvm.wf`, and the facts `QPre` about the start state. The start state is the main block's
   entry: every slot is meaningful but those that touch the bytes from `0x80` to the payload's end.
3. (b) For each native body: the comparison with the text, the number of precompile calls (`hnbs`),
   the check from the bound `NB`, and whether the bound is kept (`hnb`); then the meaning, run at
   one store with `q_pc` at two places: it ends normally, keeps every register, and writes the same
   words (`hnat` asks this of every store; one store is evidence, not a proof). `natAccB` is the
   function whose value `true` implies the acceptance hypothesis (`natAcc_of_check`).
4. (c) The check on the whole block, with the deployed bodies and with empty ones, with the least
   time of five runs.
5. (d) The control: the same check with one byte of the program changed must reject.

## The deployed memory map

The model lays its six regions one after the other (`qLayout`); on this contract that gives

| Region | Start | Words | Named in the text |
| --- | --- | --- | --- |
| `vk` | `0x2700` | 533 | `VK_MPTR`; constants at `0x2b00`, program at `0x4140` (4,559 bytes) |
| `data` | `0x69a0` | 450 | from `CHALLENGE_MPTR`; `Y_MPTR` is `0x6a20` |
| `sel` | `0xa1e0` | 10 | `SELECTOR_ACC_MPTR` |
| `numer` | `0xa320` | 1 | the running accumulator; one unused word follows |
| `spow` | `0xa360` | 49 | the selector `y`-powers |
| `stack` | `0xa980` | 339 | `q_sp` at the start; up to `TRACE_U256_MPTR` |

## Results (22 December 2026, Apple silicon)

Program: 101 instructions (16 `modarith7` with 491 blocks, 21 `fold_selector`, the six native
arms). Everything above holds: `OK`. The deployed bodies use the stack region as scratch
(permutation 54 words, lookup 12, each identity 1), which the bound allows: nothing is spilled when
a native arm runs, and the bound says nothing about the stack's words. Outside the stack they write
the accumulator, and each identity its selector bucket. The check of the block takes about 0.18 s
(0.16 s with empty bodies); `natAccB` 19 ms.
