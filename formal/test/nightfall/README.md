# The deployed Nightfall verifier, printed and checked

`midfall-nightfall` prints the deployed verifier and its key contract from the Lean builders, piece
by piece, compares every piece with the deployed text byte for byte, and runs the check
(`Midfall.Ir.checkL`) on every segment of the main block.

    lake build midfall-nightfall
    .lake/build/bin/midfall-nightfall <Halo2VerifyingKeyFee12345B8.sol> <Halo2VerifierFee12345B8.sol> [part]

The deployed files are arguments and are read only; no part of them is stored here. Values that are
circuit data (addresses, counts, constants) are in the test files, each with the line it is read
from. Generated identities are read from the text when the test runs.

These tests take the plan from the deployed text. The generator run on Nightfall's own key, with no
part of the text as input, is `midfall-deployed-key` (`test/corpus/DeployedKey.lean`).

| part | file | lines of the verifier |
|---|---|---|
| `shell` | `ShellPieces.lean` | 1–312, 3493–3495; the key contract |
| `accumulator` | `AccumulatorPieces.lean` | 527–809, 3413–3487 |
| `lagrange` | `LagrangePieces.lean` | 434–525, 1233–1313 |
| `quotient` | `QuotientPieces.lean` | 1314–1564, 1861–1955, 1976–2147, 2487–2784 |
| `steps` | `StepsPieces.lean` | 1465–1564, 2169–2442, and the trash terms after 2487 |
| `pcs` | `PcsPieces.lean` | 2785–3018, 3187–3411 |
| `feval` | `FEvalPieces.lean` | 3019–3186 |
| `assembly` | `AssemblyPieces.lean` | 1–3495, the whole file from one value; the main block checked in one run |

The transcript, the key section, the interpreter and the small helpers are compared piece by piece by
`midfall-text-test` (`test/text`). The part `assembly` contains every line, so it alone shows that the
whole text is equal; the other parts say where a difference comes from, and run the controls.

`midfall-pcs-corpus` (`PcsCorpus.lean`) runs the reader, the builder and the checks of the part `pcs`
on other verifiers, which its arguments name:

    lake build midfall-pcs-corpus
    .lake/build/bin/midfall-pcs-corpus corpus/pin-outputs/*/Halo2Verifier.sol

The other corpus programs do the same for their part of the contract, and take the same arguments or
the directory `corpus/pin-outputs`: `midfall-steps-corpus` (`StepsCorpus.lean`, the generated
identities), `midfall-accumulator-corpus` (`AccumulatorCorpus.lean`, the accumulator and the final
pairing), `midfall-shell-corpus` (`ShellCorpus.lean`, the contract around the main block and the key
contract). `tools/gates.py` runs them all.

`midfall-stage` (`StageMain.lean`) gives the deployed contract's records to the generator's last
stage, `Midfall.Gen.assemble`, which runs every check the lowering theorems rely on, compares the
two texts that come out with the files, and tries changed records that the stage must refuse:

    lake build midfall-stage
    .lake/build/bin/midfall-stage <Halo2VerifyingKeyFee12345B8.sol> <Halo2VerifierFee12345B8.sol>
