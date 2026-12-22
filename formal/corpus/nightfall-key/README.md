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
  and `conformance_json.rs` from `../pin-outputs/helper/src/`.

Then

    cargo build --release --offline -p nightfall-key
    target/release/nightfall-key <Halo2VerifyingKeyFee12345B8.sol> formal/.toolchain/nightfall-key

and, in `formal/`,

    lake build midfall-deployed-key
    .lake/build/bin/midfall-deployed-key .toolchain/nightfall-key <key .sol> <verifier .sol>

`tools/gates.py` runs the last command when it is given the two contracts and finds that folder,
which git ignores. The key is not stored in the repository.

**Result (2026-12-22, Rust 1.90.0):** 27 fixed and 18 permutation commitments; the digest is the
deployed one, `0x0ef49337…7044ed1f`. The program also runs the pinned Rust generator on the key, and
writes its two texts beside it.

| Compared with the two deployed files, after Nightfall's renaming of the contracts | verifier, 202,201 bytes | key contract, 78,585 bytes |
|---|---|---|
| the pinned Rust generator | equal | equal |
| the Lean generator `Midfall.gen` | equal | equal |

The program works for the key of `block_size_64` too: the digest is the deployed one, `0x48a1c47e…6a65d45c`,
and the Lean generator prints the two deployed files. `docs/NIGHTFALL.md` has all commands.
