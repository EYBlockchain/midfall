# conformance bundles

Written by the Rust exporter, read by the Lean runner. **Not hand-edited.**

There are two poseidon bundles because there are two SRSs (REF.11, D-P63); `ivc/` holds only the inputs and
outputs of the generator for the IVC decider, no proof:

| bundle | directory | SRS | trapdoor |
|---|---|---|---|
| **F0** | `poseidon/` | Filecoin ceremony, loaded from `$SRS_DIR` | unknown |
| **F1** | `poseidon-testsrs/` | `ParamsKZG::unsafe_setup(6, ChaCha8Rng::seed_from_u64(0x5eed))` | exported in `params.json` |

F1 is the bundle the M1-M4 gates read: with a public trapdoor, acceptance, the
`-s*G2` pin and the generator's own SRS check become computations. **Its trapdoor
is public, so no soundness of the proof system is claimed for it** (D-P63). F0 is
kept unchanged as a second instance of the reference gate.

## Files in a bundle

`vk.json` `cs.json` `params.json` `instances.json` `proof.bin` `trace.json`
`calldata.bin` `evm.json` `mutations.json` `manifest.sha256`

Schema and every key: [`SCHEMA.md`](SCHEMA.md).

## What the replay is

`midfall-conformance` computes the transcript in Lean from `vk.json`, `instances.json` and `proof.bin`:
the absorbed prefix, each value read from the proof, each challenge. It compares them with `trace.json`.
**The order of the reads and squeezes is taken from Rust's trace.** It does not run the Lean port's
`prepare` or `verify`, so it says nothing of their order or of the checks after the transcript. Runs of the
whole port on real proofs, with a pairing written in Lean, are `midfall-accumulator-proofs` on
`../plain-proofs` and `../accumulator-proofs`.

## Regenerate

The exporter is `../pin-outputs/helper/tests/conformance_export.rs`, a test of the helper crate. It was
written on a branch that the pin does not contain, and was lost from this tree until 2026-12-23. Set up
the helper crate as `../pin-outputs/MANIFEST.md` says (`tests/` beside `src/`, a checkout of the pin for
`PIN_TREE`), then for F1, with solc 0.8.30:

    MIDFALL_CONFORMANCE_SRS=unsafe:0x5eed MIDFALL_CONFORMANCE_OUT=<new folder> SOLC=<solc> \
      cargo test --release --locked --features rust-verifier-trace,evm \
      --test conformance_export -- --nocapture

- For F0 leave out the first variable and set `SRS_DIR` to the folder of the Filecoin SRS, or `PIN_TREE`
  to the checkout. The SRS is not in the repository.
- Without the feature `evm`, `evm.json` records `evm_executed: false`; the rest is the same.
- `PIN_TREE=<checkout> MIDFALL_CONFORMANCE_FIXTURE=committed` exports the pin's own fixture proof
  instead. With the trace hooks the verifier rejected that proof when this was tried, and then nothing is
  written.
- A build with `rust-verifier-trace` panics when the challenge satisfies `x^n = 1`, where the production
  build goes on (`docs/SPEC.md` §2.3); no recorded run is near that.

Checked on 2026-12-23 against the pin: `vk.json`, `cs.json`, `params.json` and `instances.json` of F1 come
out equal byte for byte, and the replay accepts the new bundle. The exporter of `ivc/` (a test of the
same branch, `tests/ivc_keccak_solidity.rs`) needs the production SRS and was not restored.

### Reproducibility - read this before trusting a hash

`proof.bin` is **not** reproducible across runs: the prover blinds the quotient
limbs with `F::random(OsRng)` (`proofs/src/plonk/prover.rs:121-131`), which the
seeded prover RNG does not reach. `trace.json`, `calldata.bin`, `evm.json` and
`mutations.json` inherit that. What does reproduce byte for byte is the
circuit-and-SRS half - `vk.json`, `cs.json`, `params.json`, `instances.json`,
including the exported trapdoor and SRS digest.

So `manifest.sha256` **pins one run**; it is not a regeneration check. Seeding the
blinding is a `proofs/src` change and out of scope (D-P58). Details:
[`SCHEMA.md`](SCHEMA.md), "Reproducibility".

## Verify a bundle

    cd formal/corpus/conformance/<bundle> && sha256sum -c manifest.sha256

## Replay

    cd formal
    lake build midfall-conformance
    lake exe midfall-conformance corpus/conformance/poseidon

Exit codes: 0 every compared value agreed and at least one value was compared;
1 any mismatch (each one printed with both sides); 2 the bundle could not be read
or did not parse. Schema: `SCHEMA.md`.
