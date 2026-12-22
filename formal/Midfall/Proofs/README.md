# `Midfall/Proofs`: proofs about the annotated code type

| Directory / file | Contents |
| --- | --- |
| `Yul/` | Facts about the vendored Yul semantics: words and bytes, big-step run rules, the two worlds of precompile calls, memory and the invariant on meaningful slots |
| `Lowering/` | Soundness of the check: the printed Yul does what the meaning says (`sound`), in the ordinary and the may-fail world, and failure monotonicity |
| `Coverage/` | Acceptance for every parameter value: the check is monotone (`check_mono`), lower-bound triples and the loop rules, sequencing, the frame lemmas (names; `clean`), larger helper tables; the block families' triples (`Blocks/`) |
| `Algebra/` | Rules for the meaning of loops and unrolled blocks for every count; words as numbers modulo `r`; the block families' meanings (`Meaning/`); the link of `scalar_inv` to the specification's modexp (`Word/Modexp.lean`, the only file here that imports `Midfall.Spec`) |
| `Text/` | The printed tree erases to the code's Yul (`toAstL_toCstL`), for helper definitions (`PFn.toAst_toCst`) and for a whole main block (`isBlockOf_of_trees`) |
| `Quotient.lean` | Facts about the quotient interpreter that both `Coverage` and `Algebra` use: arithmetic on small numbers in words, the payload's length, where the parts of a `modarith7` stand in its bytes |
| `Checks.lean` | `#print axioms` of the named theorems |

Reading order: `Yul`, `Lowering`, `Coverage`, `Algebra`, `Text`. `Coverage` and `Algebra` do not
import each other; they meet in `Midfall/Examples`.
