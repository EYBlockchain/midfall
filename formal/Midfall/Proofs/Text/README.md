# `Midfall/Proofs/Text`: the printed text is the code's Yul

Two steps: a decorated value's tree erases to its code's Yul (`Link`, `Main`), and the text the
printer writes for a tree has the tokens of the tree's Yul (the others).

| File | Contents |
| --- | --- |
| `Link.lean` | `toAstL_toCstL` (a decorated value's tree erases to its code's Yul); `PFn.toAst_toCst` (the same for a helper definition); `isBlockOf_of_trees` (code, helper definitions, code, printed as trees, form a main block) |
| `Main.lean` | The same for the main block of a plan |
| `Lex.lean` | The tokens of a line put together from pieces (`lex_append`); names and numbers are one token |
| `Lines.lean` | Lines and comments; `glue` and `cat` keep the tokens (`Code.glue`, `Code.cat`) |
| `Exprs.lean`, `Stmts.lean` | The induction on trees: `code_expr`, `lines_csts` |
| `Code.lean` | The lines of a contract, read group by group (`readBody_asm`, `readConsts_decls`) |
| `Verifier.lean`, `Key.lean` | The two contracts: `readVerifier_shell`, `readKey_key` |
| `Printed.lean` | `printed_of_textOk`: two texts printed with these functions, which passed `textOk`, are read back |
| `Stage.lean` | `gen_printedText`: `PrintedText` for the certified generator `Midfall.gen` |
| `LoopHeads.lean` | `gen_loopHeads`: no loop of a generated contract is left from its init or post block, a case for which the Yul semantics has no rule |
| `Grammar.lean` | A parser for the tokens of a tree (a device of the proof, nobody has to believe it); expressions and names are read back |
| `Unique.lean` | `tokensOf_inj`: different trees have different tokens; `gen_onlyTrees`: the text of a generated verifier can be read as the verified trees only |

That solc reads the text as the reader of `Midfall/Spec/Text.lean` does is trusted (`docs/SPEC.md`
§9, "Text to tree"); byte identity with the deployed contract is a test (`test/text`,
`test/nightfall`).
