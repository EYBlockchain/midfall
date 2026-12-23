# `Midfall/Gen`: the generator (runs, no proofs)

**Start with `Generator.lean`: `Midfall.gen` is the certified generator**, the planner
(`Plan/Build.lean`) followed by the last stage (`Assemble.lean`). The rest of the directory is what
these two use. Nothing here imports `Midfall.Proofs`; what is proved about `gen` is in
`Midfall/Proofs/Main.lean`, and byte identity with the Rust generator is tested by `test/corpus`
(`--stage`), with the deployed contract by `test/text` and `test/nightfall`. Design: `docs/SPEC.md` §9 ("Text"),
`docs/PLAN.md` §3 decision 42.

| File | Contents |
| --- | --- |
| `Generator.lean` | **`Midfall.gen`**, the certified generator: `Plan.build`, then `assemble` |
| `ToCst.lean` | From decorated code to the decorated Yul tree: `PExpr.toCExpr`, `PCode.toCst`, `toCstL`, `PFn.toCst`, `postLast` |
| `Print.lean` | The one printer, on the tree: `Cst.lines`, `linesL`, `printL`, with `NumFmt.show`, `CExpr.show` (one line), `CExpr.lines` (with the line breaks of `brk`), `Trivia.line` |
| `Quotient.lean` | The quotient's text outside a statement list: the helpers with the line glued to them, `printFlat` for generated lines |
| `SolText.lean` | A contract as a list of lines (`SolLine`): fixed text, the header, a constant, an assembly body (a tree); their text (`solLines`, `solText`), the declared constants (`constTable`), and the template engine's treatment of partials and conditional sections (`includeAt`, `whenL`) |
| `MemoryMap.lean` | The circuit's sizes (`LayoutPlan`) and every address of the verifier's memory and calldata computed from them (`vkMptr`, `slot`, `window`, `traceMptr`, …) |
| `Constants.lean` | The verifier's constants section (`constLines`), from the sizes and the hashes it pins (`Pins`) |
| `Shell.lean` | The verifier contract around its main block (`ShellPlan`, `shellHead`, `shellTail`, `shellLines`) |
| `KeyContract.lean` | The verifying-key contract (`KeyPlan`, `keyLines`) |
| `Main.lean` | The main assembly block put together from the sections' plans (`MainPlan`, `MainPlan.parts`): its tree, its code and its helper table (`partsCst`, `partsCode`, `partsFns`) |
| `Names.lean` | Which constants named in the assembly have another value than the declared one (`badNames`): for error messages and tests |
| `Printable.lean` | The generator's own test that its two texts read back as their trees (`textOk`, `printable`); `gen` refuses a contract that fails it. It also tests that no loop is left from its init or post block (`Midfall/Ir/LoopHead.lean`) |
| `Assemble.lean` | The last stage: from the planner's three records to `Artifacts`, or an error (`assemble`), with every check the lowering theorems rely on; the memory map from the sizes (`LayoutPlan.mainMap`). Its theorem is `Midfall.Proofs.Lowering.genFacts_of_assemble` |

Declarations whose name extends an `Ir` type (`PCode.toCst`, `Cst.lines`, …) live in that
type's namespace (`Midfall.Ir`) so that dot notation works; the others are in `Midfall.Gen`.

`Plan/Quotient/` is the quotient compiler: from the key's gates to the bytecode of the interpreter
and its constant table (SPEC §7.4, `docs/quotient-compiler-inventory.md`). `Midfall.lean` has the
files in reading order; `test/corpus` compares the result with Rust's on every circuit of the
corpus. Its proofs are in `Midfall/Proofs/Quotient/`.

| File | Contents |
| --- | --- |
| `Plan/Quotient/Expr.lean`, `Consts.lean` | The lowered expression, the constant table |
| `Plan/Quotient/Instr.lean` | `CInstr`: every instruction of the compiler, its bytes and stack effect; `CError` |
| `Plan/Quotient/Affine.lean`, `Shapes.lean`, `Modarith.lean` | An expression as scaled terms; blocks of seven limbs; one `modarith7` |
| `Plan/Quotient/Fuse.lean`, `Compact.lean` | The code with fused instructions; runs |
| `Plan/Quotient/Fold.lean`, `Program.lean` | Buckets, gaps, tails; the program |
| `Plan/Quotient/Compilable.lean` | `compilable`: the test on a key under which the compiler succeeds, a part of the supported class |
| `Plan/Quotient/Gate.lean`, `Choice.lean` | A gate as lines of Yul; which gates are native |
| `Plan/Quotient/Plans.lean`, `Parts.lean` | The permutation, lookups and trash; all inputs of the quotient block |
| `Plan/Quotient/Certificate.lean` | The hash of Rust's description of the quotient, a word of the key |

`Plan/Direct/` is the other way to evaluate the identities, the render option
`quotientLowering := .direct` (`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`): one Yul
function for each gate identity, and only a table of constants in the key. It takes the lowered
expressions of `Plan/Quotient/`, and its permutation, lookups and trash. `midfall-direct` compares
its program and both contracts with Rust's (`corpus/direct-outputs`). In reading order:

| File | Contents |
| --- | --- |
| `Plan/Direct/Program.lean` | The program: gate expressions whose nodes may be whole sums (`DExpr`), the vectors, tables and constants (`DProgram`) |
| `Plan/Direct/Recognize.lean` | The pass that finds the sums `Σ cᵢ xᵢ` and `Σ cᵢ₊ⱼ xᵢ yⱼ` over neighbouring columns |
| `Plan/Direct/Place.lean` | The address of each word (`Placed`) |
| `Plan/Direct/Comment.lean` | Comments that contain names from outside (`note`) |
| `Plan/Direct/Constants.lean` | The named constants of the verifier and the table in the key |
| `Plan/Direct/Tree.lean` | From an expression to the lines of a function |
| `Plan/Direct/Functions.lean`, `Section.lean` | The functions, their helpers, and the section that calls them |
| `Plan/Direct/Parts.lean`, `Block.lean` | The families' functions; the whole block for both contracts |
| `Plan/Direct/Condition.lean` | `DirectOk`: the test on a key, a part of the supported class; `QuotientSupported` for both options |

`Plan/` without `Quotient/` and `Direct/` is the rest of the planner: from the verifying key to the records that
the block builders, the memory map and the two contracts take. `midfall-corpus --plan` prints both
contracts from it and compares them with Rust's (`test/corpus/PlanCheck.lean`), without the quotient
block; `--stage` runs `gen`, in both layouts, and compares both contracts
as a whole (`test/corpus/StageCheck.lean`).

| File | Contents |
| --- | --- |
| `Plan/Schedule.lean` | What the Reference verifier reads, message by message (`schedule`, `scheduleCut`); `CountsAgree`, `PointSetsFixed` |
| `Plan/Protocol.lean` | The names of the messages: `ProtocolPlan` (commitments, evaluations, queries); `PlanError`, every reason for a refusal; the checks of the key |
| `Plan/Opening.lean` | The point sets (`openingSets`) and the checks on them |
| `Plan/ProofLayout.lean` | Where a section of the proof, a commitment, an evaluation is |
| `Plan/Blocks.lean` | `Plan`, and from it `LayoutPlan`, the plan of each block, `ShellPlan`, `MainPlan` |
| `Plan/Key.lean` | The key contract's words and hash |
| `Plan/Build.lean` | `Plan.build`: from the input to the records of both contracts |

Reading order: `ToCst`, then `Print`; for the contracts, `SolText`, `MemoryMap`, `Constants`,
`Shell`, `KeyContract`; last, `Assemble`.
