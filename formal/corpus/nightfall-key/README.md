# Nightfall's verifying key, rebuilt from the deployed key contract

A small Rust program that writes the verifying key of the deployed Nightfall verifier
(`fee_12345/block_size_8` in `nightfall_4_PV`) in the format of `../pin-outputs`, so that the Lean
generator can be run on it. It changes no Rust source.

**Why it is needed.** The key is in neither repository. To generate it again takes the setup file of
402 MB and, by Nightfall's guide, a server with 750 GB of memory.

**Why it works.** The deployed key contract has everything but the constraint system: the
commitments, the domain, the setup points and the digest.
* `WrapCircuit::configure` in Moonlight makes the constraint system from no parameter.
  `VerifyingKey::read` runs it. The step that turns selectors into fixed columns gives the same
  constraint system for all values of the selectors (`proofs/src/plonk/circuit.rs:2160`).
* The digest is a hash of `k`, all commitments, the domain and the constraint system
  (`proofs/src/plonk/mod.rs:229-280`). The program computes it again. If it is not word 0 of the
  deployed contract, the program stops and writes nothing. If it is, this is the deployed key,
  unless two keys have the same BLAKE2b hash.

**To run it:** make a folder with
* `Cargo.toml`: `Cargo.toml.txt`, with `PIN_TREE` replaced by a checkout of the pin `33281c58`;
* `Cargo.lock`: `../pin-outputs/helper/Cargo.lock.txt`;
* `aggregation/`: the folder of that name in Moonlight at `a7fc1be`, the commit that Nightfall pins,
  without the `[dev-dependencies]` of its `Cargo.toml`;
* `export/Cargo.toml`: `export-Cargo.toml.txt`, with `PIN_TREE` replaced; `export/src/`: `main.rs`,
  `nightfall_calls.rs`, and `conformance_json.rs` and `calls.rs` from `../pin-outputs/helper/src/`.

Then

    cargo build --release --offline -p nightfall-key
    target/release/nightfall-key <Halo2VerifyingKeyFee12345B8.sol> formal/.toolchain/nightfall-key

and, in `formal/`,

    lake build midfall-deployed-key
    .lake/build/bin/midfall-deployed-key .toolchain/nightfall-key <key .sol> <verifier .sol>

**Nightfall's own proofs.** With two more arguments, the deployed verifier and Nightfall's Foundry test
of it, the program also writes `calls.json`: the two proofs in that test (a full block and a padded
one), 37 changed copies of them, and what the pinned Rust verifier and the deployed contract (in `revm`)
say of each. The environment variable `SOLC` names the compiler. For the block size 64, use the files of
that size and the folder `formal/.toolchain/nightfall-key-b64`.

    target/release/nightfall-key <key .sol> formal/.toolchain/nightfall-key \
      <Halo2VerifierFee12345B8.sol> <MoonlightStatefulWrapVerifierB8.t.sol>

    lake build midfall-accumulator-proofs
    .lake/build/bin/midfall-accumulator-proofs .toolchain/nightfall-key .toolchain/nightfall-key/calls.json

To check the pair as before a deployment, which also looks at the setup and at solc's use of memory,
use `tools/release.py .toolchain/nightfall-key <key .sol> <verifier .sol> --solc <solc>`.

`tools/gates.py` runs `midfall-deployed-key` when it is given the two contracts and finds that folder, and
`midfall-accumulator-proofs` when it finds a `calls.json`. Git ignores the folders. Neither the key nor
the proofs are stored in the repository.

**Result (2026-12-22, Rust 1.90.0):** 27 fixed and 18 permutation commitments; the digest is the
deployed one, `0x0ef49337…7044ed1f`. The program also runs the pinned Rust generator on the key, and
writes its two texts beside it.

| Compared with the two deployed files, after Nightfall's renaming of the contracts | verifier, 202,201 bytes | key contract, 78,585 bytes |
|---|---|---|
| the pinned Rust generator | equal | equal |
| the Lean generator `Midfall.gen` | equal | equal |

The program works for the key of `block_size_64` too: the digest is the deployed one, `0x48a1c47e…6a65d45c`,
and the Lean generator prints the two deployed files. `docs/NIGHTFALL.md` has all commands.

**Result on Nightfall's proofs (2026-12-22, `nightfall_4_PV` at `d894c0f6`).** Each public input of these
calls is Nightfall's, the accumulator included, and the setup is the one in the deployed contract.

| Block size | Calls | Accepted by the port, by the meaning of our contract, by Rust and by the deployed contract | Differences |
|---|---|---|---|
| 8 | 39 | the 2 proofs of Nightfall | 0 |
| 64 | 39 | the 2 proofs of Nightfall | 0 |
