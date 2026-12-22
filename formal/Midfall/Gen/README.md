# `Midfall/Gen`: the generator (runs, no proofs)

The generator turns a decorated code value into text. Nothing here is proved and nothing here
imports `Midfall.Proofs`; what is proved about it is in `Midfall/Proofs/Text`, and byte identity
with the deployed contract is tested by `test/text`. Design: `docs/SPEC.md` §9 ("Text"),
`docs/PLAN.md` §3 decision 42.

| File | Contents |
| --- | --- |
| `ToCst.lean` | From decorated code to the decorated Yul tree: `PExpr.toCExpr`, `PCode.toCst`, `toCstL`, `PFn.toCst`, `postLast` |
| `Print.lean` | The one printer, on the tree: `Cst.lines`, `linesL`, `printL`, with `NumFmt.show`, `CExpr.show` (one line), `CExpr.lines` (with the line breaks of `brk`), `Trivia.line` |

Declarations whose name extends an `Ir` type (`PCode.toCst`, `Cst.lines`, …) live in that
type's namespace (`Midfall.Ir`) so that dot notation works; the others are in `Midfall.Gen`.

Reading order: `ToCst`, then `Print`.
