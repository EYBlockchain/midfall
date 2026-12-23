# `Midfall/Ir`: the annotated code type

Definitions and small lemmas only: no soundness or coverage proof lives here (those are in
`Midfall/Proofs`). Nothing here imports Mathlib, ArkLib, `Midfall.Reference` or `Midfall.Spec`.
Design: `docs/SPEC.md` §5; the printing side (`Deco`, `Cst`, `PCode`, `Helpers`, `Blocks/`):
`docs/SPEC.md` §9 ("Text") and `docs/PLAN.md` §3 decision 42. Nothing here imports `Midfall.Gen`
or `Midfall.Proofs`.

| File | Contents |
| --- | --- |
| `Names.lean` | Indexed names (`idxName base k`, printed as `base` then `k` in decimal) and the name kit: `idxName_inj` (distinct indices, distinct names), `idxFree`/`idxName_ne` (a name that is not `base` followed by digits is no indexed name) |
| `Layout.lean` | Regions, slots, the layout, the store, the read-only region and its payload (`Rom`, `RomNamed`), a layout from a table (`Layout.ofRegions`), variable lists (`look`, `vset`), known values (`kset`), the set of meaningful slots `DSet` and its interface (`has`, `write`, `join`, `kill`, `all`), with its closed forms as propositions and the tactic `slots` that closes slot-set goals |
| `Entry.lean` | `Layout.entryD`: the slots meaningful when an assembly block starts |
| `Expr.lean` | Expressions with annotated reads (`AExpr`), including reads of the read-only region (`rom`), of the chain state (`ext`) and of the calldata's size (`cdsize`): erasure `toYul`, meaning `eval`, static value `stat` |
| `Code.lean` | Statements (`ACode`), helper signatures, call frames (`CallIO`), the context (`Ctx`), erasure `emit`, the shape of a main block (`emitFns`, `IsBlockOf`), the site pass, `noFlag`, `assigns` |
| `Sem.lean` | The meaning `sem`/`semL` on variables and store, with precompile answers by site (the oracle) |
| `World.lean` | The call relations of the two worlds (`ordinaryCalls`, `mayFail`), named by the statements and the proofs |
| `Check.lean` | The static state `SState` (scope, known values, meaningful slots, `clean`, flags) and the check `check`/`checkL` |
| `LoopHead.lean` | The test that no `leave`, `break` or `continue` ends the init or post block of a loop (`headsOk`), a case for which the Yul semantics has no rule |
| `Lint.lean` | The reads-before-writes lint (diagnostics only, unproved) |
| `Deco.lean` | What the printed bytes depend on beyond the Yul: number formats (`NumFmt`), trivia lines (`Trivia`), the five `for` layouts (`ForLayout`), how a `switch` case is written (`CaseFmt`) |
| `Cst.lean` | The decorated Yul tree the printer prints (`CExpr`, `Cst`) and its erasure to the vendored Yul syntax (`Cst.toAst`, `toAstL`) |
| `PCode.lean` | The code type with decorations, the type builders write (`PExpr`, `PCallIO`, `PCode`, `PFn`); dropping the decorations (`PCode.toACode`, `toACodeL`, with its list lemmas `toACodeL_append`, `toACodeL_map`, `toACodeL_flatMap`); a helper's table entry (`PFn.sig`); builder shorthands |
| `Helpers.lean` | The Yul helpers from `scalar_inv` to `squeeze_to` as decorated definitions (`scalarInvPF`, …) next to their call instances (`siI`, `tiI`, `cwI`, `g1I`, `squeezeI`), with `rfl` links; the helper-table entries the block triples use (`siSig`, `g1Sig`, `sqSig`); the annotated-code shorthands (`av`, `al`, `aadd`, `cio`) and the contract's constants (`frMod`, `bPHi`, `bPLo`, `mask128`) |
| `Blocks/Transcript.lean` | Transcript family, gathering the four modules of `Blocks/Transcript/` |
| `Blocks/Transcript/Reads.lean` | The G1 read loop (`g1LoopPC`, erased `g1LoopP`; the advice loop `advLoopPC` is an instance), the single G1 read (`g1ReadPC`), the scalar loop (`frLoopPC`), the squeeze call site (`sqCallPC`), the `x3` mask (`x3MaskPC`) |
| `Blocks/Transcript/Absorb.lean` | Banner and digest (`headPC`), identity absorb (`idAbsorbPC`), instance block (`instBlockPC`, erased `instBlockP`), preamble of the proof reads (`proofCursorPC`), closing checks (`closePC`) |
| `Blocks/Transcript/Plan.lean` | The plan record of the transcript segment (`TranscriptPlan`, `UserPhase`), with the quantities the Rust layout derives from it |
| `Blocks/Transcript/Segment.lean` | The transcript segment `transcriptPC`, a fold over the record's phases and lookups |
| `Blocks/Opening.lean` | Opening family: the `x4` powers and `v` (`x4BlockPC`, erased in pieces `x4Pows`, `vTerm`, …), `let x4 := mload(X4_MPTR)` (`x4GluePC`), the `scalar_inv` call site (`siCallPC`) |
| `Blocks/VkLoad.lean` | The key section: the key check and load (`vkKeyPC`), the header checks (`vkHeaderPC`), the calldata length checks (`vkAbiPC`), the block of the three (`vkLoadPC`), the accumulator's early check (`accPrecheckPC`), from the record `VkLoadPlan` |
| `Blocks/AbiShape.lean` | When the generated calldata checks cover solc's: `ACode.straight`, `VkLoadPlan.AbiOk` |
| `Qvm/Instr.lean` | The quotient interpreter's instructions (`QInstr`), their bytes (`encodeProg`), its memory map and payload (`QCfg`), the abstract run of a program (`QAbs`, `absAt`) and the well-formedness its theorems assume (`Qvm.wf`), all decided |
| `Blocks/Quotient/Layout.lean` | The interpreter block's layout (`qLayout`), its read-only region (`qRom`), the slot of each pointer (`dIdx`), the value of each read (`cAt`, `wAt`) |
| `Blocks/Quotient/Arms.lean` | The small arms, `fold_selector` (`foldSelectorPC`), the frames of the three native arms (`nativePermPC`, …) |
| `Blocks/Quotient/Modarith7.lean` | The arm `modarith7` (`modarith7PC`): header, five groups of loops, tail; where each group starts in the bytecode (`MA7.kLin`, …) |
| `Blocks/Quotient/Records.lean` | The arms made of records: a product added to the top (`addConstMemPC`, `addProdPC`), a run of them (`runPC`), the sum of seven terms (`lin7PC`) |
| `Blocks/Quotient/Dispatch.lean` | The arms in the printed order (`qOpsAll`), those a program uses (`qOps`), one iteration (`iterPC`), the loop over a program (`qLoopPC`) |
| `Blocks/Quotient/Block.lean` | The registers before the loop, the guards after it, and the block the theorems are about (`qBlockPC`, as code `qBlock`) |
| `Blocks/Shell.lean` | The two small assembly blocks outside the main one: the argument guard of `verifyProof` (`abiGuardPC`) and the constructor's probe (`probePC`, from the record `ProbePlan`) |
| `Blocks/Final.lean` | The return block: `mstore(RETURN_MPTR, 1)` and `return` (`finalPC`) |

A builder lives under `Blocks/` only if the text test prints it and compares it with the deployed
contract; each sits next to its erasure and the `rfl` lemma linking the two, so that the coverage
and algebra layers, which do not import each other, share them.

Reading order: `Names`, `Layout`, `Expr`, `Code`, `Sem`, `World`, `Check`, then `Lint`; for printing,
`Deco`, `Cst`, `PCode`, `Helpers`, then `Blocks/`; for the interpreter, `Qvm/Instr`, then
`Blocks/Quotient/` in the order of the table.
