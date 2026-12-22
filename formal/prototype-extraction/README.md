# formal/prototype-extraction

A trial of the plan in `docs/AENEAS-PLAN.md`: functions of the Rust verifier are translated to Lean by two
programs, Charon and Aeneas, and compared with the port in `Midfall/Reference/`. The track was dropped afterwards
(PLAN §3 decision 109). This folder is a record, not a part of the project's build. Nothing in `Midfall/` imports it, and the certified generator does not depend on it.

## What it shows

| File in `lean/Proto/` | Rust function | Result |
|---|---|---|
| `InnerProduct.lean` | `compute_inner_product`, unchanged | proved equal to the port |
| `RotateOmega.lean` | `rotate_omega`, unchanged, with `pow_vartime` of the crate `ff` | proved equal to the port |
| `ReadN.lean` | `read_n`, its closure rewritten as a loop | proved equal to the port, if one read agrees |
| `InsertOnes.lean` | the loop that inserts ones, `verifier.rs:408-412`, over a list of flags | run: at the end of the list it fails, where Rust appends. An error in Aeneas's library |
| `Grouping.lean` | a rewritten copy of `construct_intermediate_sets` | run on 5,000 random inputs: 0 differences from the port. No proof |

The proofs use Lean's three usual axioms only. The other functions that were tried, and what the tools said, are
in the plan, §1.0.

## The files

- `rust/extract.rs`, `rust/ex2.rs`: wrappers of one line that call the real functions, and the rewritten copies.
  `rust/changes.patch`: what a scratch copy of the workspace needs so that they compile. The real crates are
  not changed.
- `rust/compare/`: runs the real `construct_intermediate_sets` and the copy on 200,000 random inputs.
- `lean/Proto/Types.lean`, `Funs.lean`: written by Aeneas. Do not edit.
- `lean/Proto/TypesExternal.lean`, `FunsExternal.lean`: our definitions of the library items that are not
  translated. `batch_invert_in_place` is **not** a true model, and no result above uses it.
- `lean/Proto/Rel.lean`: the field given to the translated code, the relation "the same result", the loop rules.

## Repeat it

`run.sh` goes from the Rust sources to the checked theorems in about 40 s and compares the generated files with
the stored ones. It needs the Aeneas release `nightly-2026.11.09-5a392f4`, unpacked; Rust
`nightly-2026-09-17` with `rustc-dev`, `llvm-tools`, `rust-src` and `miri`; and the sources of the crates. Its header
shows the call. Afterwards, in `<work folder>/rust` and with Rust 1.90.0, this compares the copy with the real
function:

```
cargo run --offline --release -p cmp
```
