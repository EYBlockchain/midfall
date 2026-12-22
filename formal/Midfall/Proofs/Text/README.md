# `Midfall/Proofs/Text`: the printed tree erases to the code's Yul

| File | Contents |
| --- | --- |
| `Link.lean` | `toAstL_toCstL` (a decorated value's tree erases to its code's Yul); `PFn.toAst_toCst` (the same for a helper definition); `isBlockOf_of_trees` (code, helper definitions, code, printed as trees, form a main block) |

The text itself is not reasoned about: that it parses to the tree is solc's parser, trusted
(`docs/SPEC.md` §9, "Text to tree"), and byte identity with the deployed contract is a test
(`test/text`).
