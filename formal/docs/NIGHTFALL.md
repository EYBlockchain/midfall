# The Nightfall contracts, checked against the certified generator

The Solidity files of Nightfall's two verifiers are, byte for byte, what the certified Lean generator
prints for their keys. The only difference is the name of each contract, which Nightfall changes after
the generation. So the theorems about the generator's output hold of these files. This page says what
was compared, how to do it again, and what it does not show.

## Result (2026-12-22)

The files are those of `nightfall_4_PV` at `d894c0f6`, in
`blockchain_assets/contracts/proof_verification/generated/fee_12345/`.

| File | Bytes | SHA-256 of Nightfall's file | Lean generator |
| --- | --- | --- | --- |
| `block_size_8/Halo2VerifierFee12345B8.sol` | 202,201 | `900dc9a62998c25ef7662111a9ab2011db2031bb61c41ae56da6b7e0e60f4e28` | identical |
| `block_size_8/Halo2VerifyingKeyFee12345B8.sol` | 78,585 | `a547d9f16599afa6c1ac2f8a4329ec7f452724f50f254cac32ed8d1a940b61dd` | identical |
| `block_size_64/Halo2VerifierFee12345B64.sol` | 202,202 | `690314d980008e45f01306f06d851e63b18d64803e545b4ad8b98cbbc88ab83c` | identical |
| `block_size_64/Halo2VerifyingKeyFee12345B64.sol` | 78,586 | `9ee7119483bbb2f3b81a6663307626f562b7d5f595d4eaf0ab2c6995a664d6c0` | identical |

"Identical" is after one replacement in each file: `contract Halo2Verifier` becomes
`contract Halo2VerifierFee12345B8`, and so on. Comments and spaces are compared too. For block size 8
the pinned Rust generator (`33281c58`) was run on the same key: its two files are identical as well,
without any replacement.

## Do it again

All commands start in `formal/`. `NF` is a checkout of `nightfall_4_PV`; it is only read.

```sh
export PATH="$PWD/.toolchain/lean-4.36.0-darwin_aarch64/bin:$PATH"
NF=~/nightfall_4_PV
G=$NF/blockchain_assets/contracts/proof_verification/generated/fee_12345
```

**1. Get the two keys.** Nightfall does not keep them. A small Rust program puts a key together again
from the key contract and Moonlight's circuit, and stops unless the key's digest is the one in the
contract. How to build it is in `corpus/nightfall-key/README.md`. Then:

```sh
nightfall-key $G/block_size_8/Halo2VerifyingKeyFee12345B8.sol .toolchain/nightfall-key
nightfall-key $G/block_size_64/Halo2VerifyingKeyFee12345B64.sol .toolchain/nightfall-key-b64
```

**2. Generate the contracts in Lean.** The program reads four data files (`vk.json`, `cs.json`,
`params.json`, `generator_config.json`) and no Solidity file. It takes about ten seconds for each key.

```sh
lake build midfall-generate
.lake/build/bin/midfall-generate .toolchain/nightfall-key .toolchain/generated/fee_12345/block_size_8
.lake/build/bin/midfall-generate .toolchain/nightfall-key-b64 .toolchain/generated/fee_12345/block_size_64
```

**3. Compare**, with the system's own tools:

```sh
for B in 8 64; do for C in Verifier VerifyingKey; do
  sed "s/^contract Halo2$C /contract Halo2${C}Fee12345B$B /" \
    .toolchain/generated/fee_12345/block_size_$B/Halo2$C.sol |
    cmp - $G/block_size_$B/Halo2${C}Fee12345B$B.sol && echo "$C, block size $B: identical"
done; done
```

Four lines must say `identical`. `cmp` names the first byte that differs, if there is one. Without
the `sed`, `diff` shows one line for each file: the contract's name.

**4. Check the proofs and everything else.** This builds the library, checks the axioms and the trusted
files, and repeats the comparison for block size 8 with a control: with two commitments exchanged in
the key, both files must differ.

```sh
tools/gates.py --key $G/block_size_8/Halo2VerifyingKeyFee12345B8.sol \
  --verifier $G/block_size_8/Halo2VerifierFee12345B8.sol
```

The last line must be `ALL OK`, or `ALL OK, but N checks did not run`. Then the lines above it name these
checks with the reasons, and the comparison with Nightfall's files must not be among them.

## What follows

For a contract that `Midfall.gen` returns, these are proved (`Midfall/Statements.lean`,
`Midfall/Proofs/Main.lean`), and so they hold of the files above:

* `CertifiedGenerator`: the contract accepts a call exactly when the Rust verifier, as ported to Lean,
  accepts the proof in it. This is under the assumptions of `docs/ARCHITECTURE.md` §8 and outside three
  named events (A1 to A3).
* `SoundDespiteFailures`: if the contract returns `true`, the Rust verifier accepts the proof, even when
  precompile calls may fail, for lack of gas for example. Same assumptions; the events are A1 and A3.
* `SoundDespiteFailuresZeroSafe`: the same without A1, which any prover can bring about. In place of the
  Rust verifier it has that verifier with one line changed, which multiplies where Rust divides and
  panics on zero.
* `gen_printedText` and `gen_onlyTrees`: the text can be read as the verified code and as no other.

## What it does not show

* **The bytecode on a chain.** The files are source code. Nobody has compared them with the code at an
  address. To do that: compile them with the settings of Nightfall's `foundry.toml` (solc 0.8.35, 200
  runs, EVM version cancun; via-IR for the two verifiers only, not for the key contracts), and compare
  with the chain's code, in which the address of the key contract is filled in. (Reported by the review
  of 2026-12-23 and checked in `foundry.toml` at `d894c0f6`: `via_ir` is `false` by default, and
  `true` in the entries for the two verifier files. This page said via-IR for both contracts before.)
* **Other fee tokens.** Nightfall's `foundry.toml` calls 12345 the default and test fee token id. A
  deployment with another id has contracts of its own. They have to go through the same steps.
* **solc.** That it compiles the text correctly is trusted.
* **solc's memory (finding F14).** The deployed layout starts at `0x80`, where solc may put variables of
  its own. For block sizes 8 and 64 it was tested that the two never collide (`docs/contract-improvements.md`,
  F14). This is a test of the paths that ran, not a proof. For block size 8 it was run again on
  2026-12-23 in its new form, which also runs the constructor and looks at the statements that no run
  executed: 7 of these might touch solc's memory, and none of them can run with this key. Another key,
  another version or other settings of solc need a new test. The Lean generator also has a layout that starts higher and tests for it (`raised`).
* **Where the key comes from.** The commitments and the setup's points were read from the key contract, so
  their equality in the key contract says nothing new. What binds them is the digest, a BLAKE2b hash of
  the whole key and the circuit's constraint system, which was computed again. Everything else in the
  four files was generated.
* **The run of the generator.** The theorems are about the function `Midfall.gen`. That the compiled
  program returned what this function returns rests on Lean's compiler.
* **The Rust verifier itself.** That the Lean port is the same function as Rust's verifier is not proved. It
  was audited, and run on 78 calls made from the four proofs in Nightfall's tests: the port, the meaning
  of our contract, Rust and the compiled contract gave the same answer each time
  (`corpus/nightfall-key/README.md`). That is a sample.

## Where the generated contracts are

In `.toolchain/generated/fee_12345/`, after step 2. Git ignores that folder: Nightfall's contracts are
read in place, and no copy of them is stored in this repository. The outputs of the Rust generator for
the recorded circuits are in `corpus/pin-outputs/`, and the Lean generator prints the same files for
those within version 1 (`README.md`, "A new circuit").
