# Runs of single functions of the Rust verifier on random inputs

The theorems compare the generated contract with the Lean *port* of the Rust verifier
(`Midfall/Reference/`). That the port does what Rust does is tested, not proved. The recorded proofs in
`../plain-proofs` and `../accumulator-proofs` test it on whole calls. A call follows one path, with the shapes of a
real circuit and with data of the right form. The files here test 19 parts of the verifier one by one, on random
inputs, broken ones among them.

The inputs and results come from the real Rust functions at the pin `33281c58`, built in release mode with Nightfall's
features (`truncated-challenges`, `keccak-transcript`). The port gets the same inputs, and must give the same value, or
the same error, or a panic at the same line.

## Files

- `runs.txt`: 200 runs of each part, one line each: name, input, `=>`, result. Numbers are hexadecimal.
- `wrong.txt`: 76 lines whose result is wrong. Each comes from a copy of Rust with one planted error, which the comment
  above the line gives. The comparison must notice all of them.
- `runs.args`: the seed and the number of runs of `runs.txt`.
- `rust/function_runs.rs`: draws the inputs, calls the functions, and writes the lines. It is a new file in a copy of
  the crate `proofs`. `rust/visible.patch` makes some private names visible to it and changes nothing else.
- `make.sh`: makes the copy and the runs. `plant.py`: plants the errors, one at a time, and writes `wrong.txt`.

## What is run

| Name | Rust |
|---|---|
| `lagrange_interpolate`, `compute_inner_product`, `evals_inner_product`, `inner_product`, `eval_polynomial` | the functions of these names in `utils/arithmetic.rs` |
| `truncated_powers` | `powers`, `truncated_powers`, `truncate` in the same file |
| `batch_invert` | of the crate `ff`, as the verifier uses it |
| `rotate_omega`, `l_i_range` | `poly/domain.rs` |
| `expression` | `Expression::degree`, `contains_simple_selector`, `evaluate` |
| `lookup_chunks` | `nb_parallel_lookups_per_chunk`, `degree_batched_argument`, `num_chunks`, `chunk_by_degree` in `plonk/logup.rs` |
| `constraint_system` | the required degrees of the arguments, `num_simple_selectors`, `has_simple_selector_col`, `phases`, `degree`, `blinding_factors` |
| `query_index` | `get_any_query_index` |
| `permutation_expressions`, `lookup_expressions`, `trash_expressions` | `expressions` of the three arguments |
| `partially_evaluate_identities` | `plonk/mod.rs`: the gates and the three arguments together, for one proof or two |
| `compute_linearization_commitment` | `plonk/linearization/verifier.rs` |
| `construct_intermediate_sets` | `poly/kzg/utils.rs`: the grouping of the openings, by the place of a commitment in memory |

Field elements are often small, so that equal values and zeros are frequent. Some inputs are broken on purpose: a wrong
length, an index outside its list, a virtual selector. About one run in eight ends in an error or a panic.

**Not run here:** the transcript, the decoding of points and scalars, the final combination of the openings with its
pairing, and `prepare`, which joins the parts. The recorded proofs test those. **Not drawn:** a degree of the constraint
system below 1 for the lookups and below 2 for the permutation argument. `ConstraintSystem::degree` is never below 3. Under
those limits Rust's subtraction wraps around and the port's stops at 0.

## To run the test

In `formal/`:

    lake build midfall-function-runs
    .lake/build/bin/midfall-function-runs corpus/function-runs/runs.txt
    .lake/build/bin/midfall-function-runs --wrong corpus/function-runs/wrong.txt

`tools/gates.py` runs both. For other inputs, with a work folder outside the repository and another seed:

    corpus/function-runs/make.sh <work> 7 2500                   # 2,500 runs of each part
    .lake/build/bin/midfall-function-runs <work>/runs-7.txt
    corpus/function-runs/plant.py <work> .lake/build/bin/midfall-function-runs   # about 70 s

`make.sh` needs Rust 1.90.0 and the sources of the crates in Cargo's cache. The same seed gives the same file on a
machine with the same number of processors: `eval_polynomial` splits its work by that number, which is in the line.

## Results, 2026-12-22

- **190,000 runs** (10,000 of each part, seeds 101 to 104): the port gives Rust's value, error or panic in every one.
- **One small finding, corrected** (`docs/port-audit.md`, H1): in 3 of the first 10,000 runs of the permutation identities
  both sides panicked, but the port named another line of the same function. No verdict depends on the name of the line.
- **76 of 76 planted errors are noticed** with the 200 runs of `runs.txt`. The first attempt noticed 71 of 77. Of the
  other six, four could not be planted as written, and one had no effect: for a rotation by the smallest `i32` it gives the
  same point, because the order of omega divides 2^31. The last needed lookups with inputs of a high degree. These are now
  drawn, and so are more numbers close to the limit of `blinding_factors`, which a second attempt had missed.
