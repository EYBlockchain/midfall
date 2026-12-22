# `Midfall/Proofs/Algebra`: the meaning for every count

Imports `Midfall/Ir` only (and, in `Meaning/Quotient/`, the shared facts of
`Midfall/Proofs/Quotient.lean`; in `Word/Modexp.lean` alone, `Midfall.Spec` and the byte lemmas of
`Midfall/Proofs/Yul/Bytes.lean`); never the lowering, coverage or Yul-run proofs.

| File | Contents |
| --- | --- |
| `Rules.lean` | `forIter_inv`, `forIter_exact`, variable lists in normal form, scope exits of the meaning; sequencing (`semL_append_next`, …), unrolled blocks (`semL_rangeMap`, `semL_rangeFlat`), the cursor-loop meaning rule `forCursor_sem` |
| `Word/ModR.lean` | Words as numbers modulo `r`: `mulmod_r`, `addmod_r`, the running product `powW` and its truncation `powE` |
| `Word/Modexp.lean` | `scalar_inv` computes the field inverse with honest precompiles (`si_inv_link`); the printed modulus is the specification's (`frMod_eq_r`) |
| `Meaning/Transcript.lean` | The transcript family's meanings: the advice loop for every count (`advLoopP_sem`), the squeeze call site (`sq_sem`) |
| `Meaning/Opening.lean` | The opening family's meanings: the `x4` block (`x4_sem`, as numbers `vFin_toNat`), the `scalar_inv` call site (`si_sem`) |
| `Meaning/Quotient/Ma7Sem.lean` | The meaning of a counted loop (`cloop_sem`); `modarith7` computes the reference sum `ma7Val` (`ma7_sem`) |
| `Meaning/Quotient/Run.lean` | The reference interpreter `Qvm.run`; the interpreter's loop and block mean its run, for every well-formed program (`loop_sem`, `block_sem`) |

Reading order: `Rules`, `Word/ModR`, `Meaning/`, `Word/Modexp`.
