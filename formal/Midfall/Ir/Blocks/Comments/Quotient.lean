import Midfall.Ir.Blocks.Comments.Helpers

/-!
# Midfall.Ir.Blocks.Comments.Quotient: the comments printed in the quotient block

## Purpose
The comment lines that the builders of the quotient block (`Midfall.Ir.Blocks.Quotient.*`) print,
kept as data so that the builders read as code. Each definition is the list of lines printed before
one statement (or one helper function); its docstring says which and where it is in the deployed
contract, or in the template when the deployed contract does not have it. None depends on the
circuit. They are `abbrev`s, so that `simp` sees through them in the proofs about the printed
text, as it did when the lines were written in the builders; `opcode`, a function by cases on the
opcode, is a `def`. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `helpers`, `banner`, `buckets`, `powers`, `inline` and the lines inside them: the prologue.
* `compact`, `vmRegs`, `loop`, `epilogue` and the lines between them: the registers and the loop.
* `limbCases`, `opcode`, `fetch`: before the cases of the switch, and before the fetch.
* `add`, `mul`, `pushMem`, `foldSelector`, `permReset`, `identCases`, `lin7`, `ma7`, …: inside the
  cases.
* `helperPow5`, `helperPow5Direct`, `helperLimb7`, `helperLimb7Wide`: before the helpers.
* `suffix`, `expected`, `tails`: after the loop.
* `directFunctions`: before the functions of the direct quotient.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Templates `QuotientNumeratorBlock.yul` and `QuotientHelpers.yul`, in
`proofs/solidity-verifier/templates/partials/quotient_numerator/`. The line numbers are those of
the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 1314–2738).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Quotient

/-! ### The prologue (`Midfall.Ir.Blocks.Quotient.Prologue`) -/

/-- Before the quotient's optional helper functions, printed whether or not there are any. The
    first line is the first line of an included partial, hence four spaces further in
    (`QuotientHelpers.yul:1-5`; deployed lines 1314–1319). -/
abbrev helpers : List Trivia :=
  [.blank,
   .shifted 4 "Optional quotient helper functions. Each one is rendered only",
   c' "when the Rust lowering pass recognized the corresponding",
   c' "expression shape in this generated verifier. They are pure Fr",
   c' "helpers and share the same FR_MODULUS as the surrounding",
   c' "numerator block."]

/-- The banner of the quotient block, after its first line: that line, the rule `bar`, continues
    the last line of the helpers before it (`Midfall.Gen.quotientHelpersC`). Template lines 2–76;
    deployed lines 1336–1410. -/
abbrev banner : List Trivia :=
  [c' "Batched identity numerator / linearization target.",
   c' "",
   c' "This block does not evaluate the quotient polynomial h(x), and",
   c' "the proof does not provide an h(x) scalar to trust. Instead it:",
   c' "",
   c' "  1. Reconstructs the y-batched constraint numerator nu_y(x)",
   c' "     from the alleged polynomial evaluations read after the",
   c' "     transcript sampled x.",
   c' "  2. Stores -nu_y(x) as the expected opening scalar for the",
   c' "     linearized commitment.",
   c' "",
   c' "The commitment side is built in the next block from the quotient",
   c' "limb commitments as (1 - x^n) * Σ_i x_split^i * Q_i, plus any",
   c' "simple-selector commitments. The PCS check later binds that",
   c' "linearized commitment to this expected scalar at x.",
   c' "",
   c' "Rust source-of-truth:",
   c' "  - verifier.rs reads quotient commitments, samples x, then",
   c' "    reads/computes all evaluations used below.",
   c' "  - mod.rs::partially_evaluate_identities returns identities in",
   c' "    gate, permutation, lookup, trash order.",
   c' "  - linearization/verifier.rs::compute_linearization_commitment",
   c' "    reverse-folds those identities by powers of y, sends",
   c' "    simple-selector identities to selector commitment scalars,",
   c' "    and subtracts fully-evaluated identities into expected_eval.",
   c' "",
   c' "This template is shared by the monolithic and external quotient",
   c' "paths. In the external path, Halo2QuotientEvaluator first copies",
   c' "the verifier memory frame into the same generated addresses.",
   c' "",
   c' "Runtime inputs expected to exist before this block starts:",
   c' "  - `r` is the BLS12-381 scalar-field modulus.",
   c' "  - Y_MPTR holds the quotient batching challenge y.",
   c' "  - X_MPTR, L_*_MPTR, INSTANCE_EVAL_MPTR, and",
   c' "    REVERSED_EVALS_MPTR hold values parsed or derived by the",
   c' "    main verifier after the transcript sampled x.",
   c' "  - VK_MPTR holds the pinned VK payload; in compact mode that",
   c' "    payload includes the quotient constant table and bytecode.",
   c' "",
   c' "Runtime outputs written by this block:",
   c' "  - QUOTIENT_EVAL_MPTR receives the scalar expected opening for",
   c' "    the linearized commitment, namely -nu_y(x).",
   c' "  - SELECTOR_ACC_MPTR[0..num_simple_selectors) receives one",
   c' "    linearization scalar per generated simple selector.",
   c' "",
   c' "Line-by-line reading conventions used below:",
   c' "",
   c' "  * Every runtime value is one canonical Fr element stored in a",
   c' "    256-bit EVM memory word. The small integer operands decoded",
   c' "    from q_program are never field values; they are pointers,",
   c' "    constant-table slots, selector indexes, offsets, or counts.",
   c' "",
   c' "  * `mload(ptr)` is the only way the VM turns a small pointer",
   c' "    operand into a real 255-bit field element. The value loaded",
   c' "    from memory is then combined with `addmod(..., r)` or",
   c' "    `mulmod(..., r)`, so every arithmetic line is reduced modulo",
   c' "    the BLS12-381 scalar-field order.",
   c' "",
   c' "  * `q_top` is the cached top of the VM operand stack. When an",
   c' "    opcode needs to push while `q_top` is already live, the old",
   c' "    value is written to `q_sp` and `q_sp` is advanced by one",
   c' "    word. Binary `ADD`/`MUL` move `q_sp` back by one word and",
   c' "    combine that spilled value with `q_top`.",
   c' "",
   c' "  * Identity boundaries are explicit. Expression opcodes leave",
   c' "    one value in `q_top`; `FOLD_MAIN` or `FOLD_SELECTOR` consumes",
   c' "    it and advances the global y-batch position. Native callback",
   c' "    opcodes are only emitted at empty-stack boundaries and run",
   c' "    generated Yul that performs the same fold side effects.",
   c' "",
   c' "  * The generated Solidity source intentionally emits comments",
   c' "    before opcode cases. Those comments are documentation only:",
   c' "    they do not affect bytecode, but they make rendered verifier",
   c' "    assembly readable without jumping back to Rust codegen.",
   c' bar]

/-- Before the loop that sets the selector buckets to 0 (deployed lines 1440–1442). -/
abbrev buckets : List Trivia :=
  [c' "Simple selectors are grouped into separate linearization",
   c' "buckets. They start at zero for every proof.",
   c' "q_sel_zero_off walks selector bucket byte offsets."]

/-- Before the store in that loop (deployed line 1444). -/
abbrev bucketZero : List Trivia :=
  [c' "B_s = 0 for each simple selector bucket."]

/-- Before the block that fills the table of the powers of `y` (deployed lines 1447–1450). -/
abbrev powers : List Trivia :=
  [c' "Codegen knows the selector identity positions. Precompute",
   c' "the y^k powers needed for selector gap and tail updates,",
   c' "avoiding a runtime y^-1 modexp and per-identity selector",
   c' "scale maintenance."]

/-- Before `let q_y_power` (deployed line 1452). -/
abbrev powerInit : List Trivia :=
  [c' "q_y_power holds y^i at the current loop index."]

/-- Before the loop over the powers (deployed line 1454). -/
abbrev powerStart : List Trivia :=
  [c' "Start at i=1 because y^0 = 1 is implicit and never read."]

/-- Before the multiplication in that loop (deployed line 1456). -/
abbrev powerStep : List Trivia :=
  [c' "Advance from y^(i-1) to y^i modulo Fr."]

/-- Before the store in that loop (deployed line 1458). -/
abbrev powerStore : List Trivia :=
  [c' "Store y^i at selector_power_mptr + 32*i."]

/-- Before the inline identities, printed even when there are none (deployed lines 1463–1465). -/
abbrev inline : List Trivia :=
  [.blank,
   c' "Direct inline prefix. These identities are generated as Yul",
   c' "before entering the VM. They use the same fold snippets as",
   c' "VM/native identities, so they occupy the same y-batch order."]

/-! ### The registers and the loop (`Midfall.Ir.Blocks.Quotient.Block`) -/

/-- Before `let y`, the first statement (deployed lines 1412–1425). -/
abbrev compact : List Trivia :=
  [c' "Compact quotient-program mode.",
   c' "",
   c' "The largest identity expressions are not all emitted as",
   c' "unrolled Yul. Instead, most arithmetic is encoded as a small",
   c' "q_program bytecode stored in the VK payload. This block",
   c' "interprets that program, while selected heavy identities may",
   c' "still be emitted as native callbacks for gas.",
   c' "",
   c' "Compact mode is a code-size trade: short bytecode operands",
   c' "name already-planned memory slots, and the interpreter turns",
   c' "those names into Fr arithmetic. The opcode stream is fully",
   c' "generated and pinned by the VK/runtime codehash; no proof",
   c' "calldata can alter control flow.",
   c' "Load the quotient batching challenge used by every fold."]

/-- Before `let q_const_mptr` (deployed lines 1428–1430). -/
abbrev constPtr : List Trivia :=
  [.blank,
   c' "q_const_mptr points to Fr constants used by the VM.",
   c' "q_program_mptr points to the bytecode stream.",
   c' "Constants are stored as consecutive 32-byte Fr words."]

/-- Before `let q_program_mptr` (deployed lines 1432–1433). -/
abbrev programPtr : List Trivia :=
  [c' "Program bytes are also stored in the VK payload, packed into",
   c' "32-byte words by PackedProgramCodec."]

/-- Before the store of 0 to the main accumulator (deployed lines 1435–1438). -/
abbrev numerator : List Trivia :=
  [c' "Running Horner accumulator for fully evaluated identities.",
   c' "After all identities, this is nu_y(x) for the `None`",
   c' "identity group.",
   c' "Initialize A = 0 before scanning the identity stream."]

/-- Before `let q_pc` (deployed lines 1566–1578). -/
abbrev vmRegs : List Trivia :=
  [.blank,
   c' "VM registers:",
   c' "  q_pc      current bytecode pointer",
   c' "  q_end     end of bytecode stream",
   c' "  q_sp      memory stack pointer for non-top stack values",
   c' "  q_top     cached top-of-stack value",
   c' "  q_has_top whether q_top currently holds a stack value",
   c' "",
   c' "The cached top reduces memory traffic in the interpreter.",
   c' "q_sp's registered range must cover the interpreted operand",
   c' "stack plus any native callback scratch that reuses this base",
   c' "pointer. In particular, the native permutation callback",
   c' "writes a structured scratch table at program.stack_mptr.",
   c' "q_pc starts at the first encoded instruction."]

/-- Before `let q_end` (deployed line 1580). -/
abbrev qEnd : List Trivia :=
  [c' "q_end is an exclusive byte pointer for the VM loop."]

/-- Before `let q_sp` (deployed line 1582). -/
abbrev qSp : List Trivia :=
  [c' "q_sp starts at the first free stack word."]

/-- Before `let q_top` (deployed line 1584). -/
abbrev qTop : List Trivia :=
  [c' "q_top is meaningless until q_has_top is set."]

/-- Before `let q_has_top` (deployed line 1586). -/
abbrev qHasTop : List Trivia :=
  [c' "q_has_top = 0 means the VM stack is empty."]

/-- Before the interpreter's loop. The line of 16 spaces is what the template's own comment
    (`{# … #}`, template lines 188–340) leaves behind: its indentation (template lines 171–187 and
    341–342; deployed lines 1588–1607). -/
abbrev loop : List Trivia :=
  [.blank,
   c' "q_program opcode summary:",
   c' "  0x01/0x09 push const       0x02/0x05 push memory",
   c' "  0x03/0x04 push token ptr   0x06 add, 0x07 mul, 0x08 neg",
   c' "  0x0a fold main identity    0x0b fold selector identity",
   c' "  0x0c..0x11 add/mul const or memory into top",
   c' "  0x12..0x16 fused add-mul runs",
   c' "  0x17/0x18 reserved",
   c' "  0x19 native permutation    0x1b native heavy identity",
   c' "  0x1c LIN7                 0x1d BILIN7_ROW",
   c' "  0x1e BILIN7_PAIRWISE      0x1f native lookup",
   c' "  0x20 POW5                 0x21 MODARITH7",
   c' "  0x22 AFFINE_SUM",
   c' "",
   c' "The default IVC verifier uses one physical encoding for the",
   c' "logical VM: compact byte-oriented opcodes with variable-width",
   c' "operands, dynamic runs, and limb-aware cases.",
   .spaces 16,
   c' "Byte-oriented encoding: opcodes are one byte followed by",
   c' "variable-width operand bytes."]

/-- Before the first guard after the loop (deployed lines 2481–2484). -/
abbrev epilogue : List Trivia :=
  [c' "The VK-pinned bytecode must end exactly at q_end and every",
   c' "identity must have been consumed by a fold/native callback.",
   c' "This catches malformed generator output whose final opcode",
   c' "over-reads operands or leaves a partial expression live."]

/-! ### The cases (`Midfall.Ir.Blocks.Quotient.Dispatch`) -/

/-- Before the first of the cases `0x1c` and `0x21` that the switch has (deployed lines
    1667–1682). -/
abbrev limbCases : List Trivia :=
  [c' "Limb-aware opcodes are opt-in compact forms for",
   c' "structurally recognized non-SHA foreign-field shapes.",
   c' "Coefficients are indexes into q_const_mptr, which is",
   c' "generated from VK/program data, never from proof",
   c' "calldata.",
   c' "",
   c' "Rust source shape:",
   c' "  proofs/src/plonk/mod.rs::partially_evaluate_identities",
   c' "  circuits/src/field/foreign/util.rs::{sum_exprs,pair_wise_prod}",
   c' "  circuits/src/field/foreign/params.rs::{base_powers,double_base_powers}",
   c' "",
   c' "\"Foreign field\" means the circuit represents elements",
   c' "modulo another modulus m as 7 limbs in base",
   c' "2^LOG2_BASE. The verifier does not switch fields; it",
   c' "evaluates the lowered identity over BLS12-381 Fr, using",
   c' "Fr coefficients equal to base^i mod m or base^(i+j) mod m."]

/-- Before the first statement of the case of opcode `o`, after `limbCases` if that stands there,
    and before the `default` (any other number); deployed lines 1617–2475, one per case. -/
def opcode : Nat → List Trivia
  | 0x05 => [c' "VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer."]
  | 0x06 => [c' "VM 0x06 ADD: pop one spilled stack word and add it to q_top."]
  | 0x07 => [c' "VM 0x07 MUL: pop one spilled stack word and multiply it by q_top."]
  | 0x08 => [c' "VM 0x08 NEG: replace q_top with its Fr negation."]
  | 0x09 => [c' "VM 0x09 PUSH_CONST_U8 (bytes): next byte is a constant-table slot."]
  | 0x0c => [c' "VM 0x0c ADD_CONST_U8: add a small constant-table slot into q_top."]
  | 0x0d => [c' "VM 0x0d MUL_CONST_U8: multiply q_top by a small constant-table slot."]
  | 0x10 => [c' "VM 0x10 ADD_MEM_U16: add a short memory load into q_top."]
  | 0x11 => [c' "VM 0x11 MUL_MEM_U16: multiply q_top by a short memory load."]
  | 0x13 => [c' "VM 0x13 ADD_MUL_CONST_U8_MEM_U16: fused q_top += mem * const."]
  | 0x14 => [c' "VM 0x14 ADD_MUL_MEM_MEM: fused q_top += lhs * rhs."]
  | 0x15 => [c' "VM 0x15 RUN_ADD_MUL_MEM_MEM_CONST_U8: byte-only loop over fused 0x12 payloads."]
  | 0x1c => [c' "VM 0x1c LIN7: byte-only 7-term foreign-field linear form."]
  | 0x21 => [c' <| "VM 0x21 MODARITH7: byte-only fused affine 7-limb " ++
      "foreign-field/ECC identity."]
  | 0x19 => [c' "Native permutation callback. It evaluates the",
      c' "permutation identities from permutation.rs at this exact",
      c' "VM position, preserving the Rust identity order while",
      c' "avoiding a large interpreted product loop.",
      c' "VM 0x19 NATIVE_PERMUTATION: marker for the generated permutation callback."]
  | 0x1f => [c' "Native lookup callback. This whole-family opcode",
      c' "evaluates the LogUp boundary, helper-chunk, and",
      c' "accumulator identities at this VM position, preserving",
      c' "the Rust y-batch order while avoiding many interpreted",
      c' "product-loop opcodes.",
      c' "VM 0x1f NATIVE_LOOKUP: marker for the generated LogUp lookup callback."]
  | 0x1b => [c' "Native callbacks are generated only for the heaviest",
      c' "recognized Midfall gate identities. All other gate and",
      c' "non-native identity arithmetic remains in",
      c' "the compact q_program VM above, preserving the Rust",
      c' "`partially_evaluate_identities` order.",
      c' "VM 0x1b NATIVE_IDENTITY: marker for generated heavy-gate callbacks."]
  | 0x0b => [c' "VM 0x0b FOLD_SELECTOR: consume q_top into one simple-selector bucket."]
  | _ => [c' "Invalid generated bytecode should fail closed. 0x1a intentionally lands here."]

/-- Before the first statement of case `0x06` (`ADD`) (deployed lines 1633–1634). -/
abbrev add : List Trivia :=
  [c' "The safety validator guarantees a spilled operand",
   c' "exists before ADD. q_top is the right operand."]

/-- Before the first statement of case `0x07` (`MUL`) (`QuotientNumeratorBlock.yul:514`; not in
    the deployed contract). -/
abbrev mul : List Trivia :=
  [c' "Same stack contract as ADD, with multiplication",
   c' "reduced directly modulo Fr."]

/-- Before the first statement of case `0x0c` (`ADD_CONST_U8`)
    (`QuotientNumeratorBlock.yul:554`; not in the deployed contract). -/
abbrev addConst : List Trivia :=
  [c' "Accumulator opcode: mutates q_top in place instead",
   c' "of pushing a new stack value."]

/-- Before the first statement of case `0x0d` (`MUL_CONST_U8`) (deployed lines 1646–1647). -/
abbrev mulConst : List Trivia :=
  [c' "One-byte constant-index multiply, used by short",
   c' "affine chains after an initial PUSH."]

/-- Before the first statement of case `0x10` (`ADD_MEM_U16`) (deployed lines 1654–1655). -/
abbrev addMem : List Trivia :=
  [c' "Operand layout: u16 pointer. The pointed word is an",
   c' "already range-checked Fr scalar in verifier memory."]

/-- Before the first statement of case `0x11` (`MUL_MEM_U16`) (deployed line 1662). -/
abbrev mulMem : List Trivia :=
  [c' "In-place multiply by a planned memory word."]

/-- Before `let q_op`, the opcode fetch (deployed lines 1609–1612). -/
abbrev fetch : List Trivia :=
  [c' "The bytecode table is byte-addressed, but EVM memory",
   c' "loads whole words. `byte(0, mload(q_pc))` extracts the",
   c' "opcode at the current byte cursor; each case advances",
   c' "q_pc by exactly its operand width."]

/-! ### The small arms and the native frames (`Midfall.Ir.Blocks.Quotient.Arms`) -/

/-- Before the first statement of case `0x05` (`PUSH_MEM_U16`) (deployed lines 1619–1621). -/
abbrev pushMem : List Trivia :=
  [c' "Operand layout: u16 absolute memory pointer. The",
   c' "memory planner keeps the hot quotient frame below",
   c' "64 KiB when this compact form is emitted."]

/-- Before the statement of case `0x08` (`NEG`) (deployed lines 1640–1641). -/
abbrev neg : List Trivia :=
  [c' "addmod(0, r - x, r) maps zero back to zero and every",
   c' "nonzero scalar to its canonical additive inverse."]

/-- Before the first statement of case `0x09` (`PUSH_CONST_U8`)
    (`QuotientNumeratorBlock.yul:539`; not in the deployed contract). -/
abbrev pushConst : List Trivia :=
  [c' "One-byte variant for the common case where the",
   c' "constant table has fewer than 256 referenced slots."]

/-- Before the first statement of case `0x0b` (`FOLD_SELECTOR`) (deployed lines 2448–2451). -/
abbrev foldSelectorLayout : List Trivia :=
  [c' "Operand layout packed into three bytes:",
   c' "  high byte: selector bucket index;",
   c' "  low u16 : y-power gap since this selector's",
   c' "            previous contribution."]

/-- Before the multiplication of the main accumulator by `y` in case `0x0b` (deployed lines
    2458–2464). -/
abbrev foldSelector : List Trivia :=
  [c' "Simple-selector identity: keep the same y-batch",
   c' "position as main identities, then advance only this",
   c' "selector bucket by its codegen-known gap.",
   c' "",
   c' "The global fully-evaluated accumulator is still",
   c' "multiplied by y so later main identities land at the",
   c' "same y powers as Rust's reverse fold."]

/-- Before the multiplication of the bucket by its power in case `0x0b` (deployed lines
    2469–2471). -/
abbrev foldSelectorGap : List Trivia :=
  [c' "Selector buckets are sparse in the global",
   c' "identity stream. Precomputed y^gap advances only",
   c' "this selector's local accumulator."]

/-- Before the first statement of case `0x19` (native permutation) (deployed lines 1847–1849). -/
abbrev permReset : List Trivia :=
  [c' "Native callbacks are identity-boundary opcodes. They",
   c' "must not inherit any partially evaluated VM stack",
   c' "state from the previous expression."]

/-- Before `q_sp :=` in case `0x19` (deployed lines 1852–1856). -/
abbrev permScratch : List Trivia :=
  [c' "The generated loop below uses program.stack_mptr as",
   c' "its scratch-table base, not as a conventional VM",
   c' "stack. The Rust memory planner must reserve enough",
   c' "words for structured_permutation_scratch_words(meta)",
   c' "whenever this opcode can appear."]

/-- Before the generated permutation body (deployed lines 1858–1860). -/
abbrev permFold : List Trivia :=
  [c' "The generated lines below call the same fold snippets",
   c' "used by interpreted expressions, so trace IDs and",
   c' "y-batch positions remain contiguous."]

/-- Before the first statement of case `0x1f` (native lookup) (deployed lines 1964–1966). -/
abbrev lookupReset : List Trivia :=
  [c' "Reset VM stack state before entering structured",
   c' "lookup Yul. Lookup callbacks own their scratch",
   c' "layout and perform all needed folds internally."]

/-- Before `q_sp :=` in case `0x1f` (deployed lines 1969–1972). -/
abbrev lookupScratch : List Trivia :=
  [c' "The generated loop below uses program.stack_mptr as",
   c' "f+beta/prefix/suffix scratch rather than as a",
   c' "conventional VM stack. The Rust memory planner must",
   c' "reserve structured_lookup_scratch_words(meta)."]

/-- Before the generated lookup body (deployed lines 1974–1975). -/
abbrev lookupFold : List Trivia :=
  [c' "Generated LogUp code follows the same y-batch order",
   c' "as the Rust identity stream."]

/-- Before the first statement of case `0x1b` (native identity) (deployed lines 2156–2158). -/
abbrev identLayout : List Trivia :=
  [c' "Operand layout: u16 native callback index. The",
   c' "manifest validates that callback indexes appear in",
   c' "generated order and target existing switch cases."]

/-- Before `q_top := 0` in case `0x1b` (deployed lines 2161–2162). -/
abbrev identReset : List Trivia :=
  [c' "Heavy identities are whole expressions, so clear the",
   c' "interpreter stack before dispatching."]

/-- Before the inner switch of case `0x1b` (deployed line 2166). -/
abbrev identCases : List Trivia :=
  [c' <| "Native identity sub-cases are generated from selected heavy gate " ++
     "identities."]

/-! ### The records (`Midfall.Ir.Blocks.Quotient.Records`) -/

/-- Before the first statement of case `0x13` (`ADD_MUL_CONST_U8_MEM_U16`)
    (`QuotientNumeratorBlock.yul:634`; not in the deployed contract). -/
abbrev addConstMem : List Trivia :=
  [c' "Operand layout: u16 ptr, u8 const_idx."]

/-- Before the first statement of case `0x14` (`ADD_MUL_MEM_MEM`)
    (`QuotientNumeratorBlock.yul:649`; not in the deployed contract). -/
abbrev addProd : List Trivia :=
  [c' "Operand layout: u16 lhs_ptr, u16 rhs_ptr. This is",
   c' "the unit-coefficient sibling of opcode 0x12."]

/-- Before the first statement of case `0x15` (`RUN_ADD_MUL_MEM_MEM_CONST_U8`)
    (`QuotientNumeratorBlock.yul:661`; not in the deployed contract). -/
abbrev run : List Trivia :=
  [c' "Operand layout: u16 count followed by `count`",
   c' "packed 0x12-style payloads. The run header saves a",
   c' "dispatch per term in long affine product chains."]

/-- Before the first statement of case `0x1c` (`LIN7`) (`QuotientNumeratorBlock.yul:773`; not
    in the deployed contract). -/
abbrev lin7 : List Trivia :=
  [c' "LIN7: sum_i coeff[i] * value[i] over Fr.",
   c' "Typical Rust origin: foreign/gates/norm.rs",
   c' "normalization and foreign/gates/mul.rs base-power",
   c' "sums for x/y/z limbs.",
   c' "",
   c' "Operand layout: seven repeated {u8 const_idx,",
   c' "u16 ptr} pairs. The result is pushed as a fresh",
   c' "stack value."]

/-- Before the loop of case `0x1c` (`QuotientNumeratorBlock.yul:786`; not in the deployed
    contract). -/
abbrev lin7Loop : List Trivia :=
  [c' "Accumulate exactly seven limbs, matching the",
   c' "generated foreign-field limb width."]

/-! ### `MODARITH7` (`Midfall.Ir.Blocks.Quotient.Modarith7`) -/

/-- Before the first statement of case `0x21` (`MODARITH7`) (deployed lines 1685–1702). -/
abbrev ma7 : List Trivia :=
  [c' "MODARITH7:",
   c' "  maybe_cond * (",
   c' "      c",
   c' "    + sum LIN7 blocks",
   c' "    + sum BILIN7_ROW blocks",
   c' "    + sum BILIN7_PAIRWISE blocks",
   c' "    + sum coeff[k] * mload(ptr[k])",
   c' "    + sum coeff[k] * mload(lhs[k]) * mload(rhs[k])",
   c' "  )",
   c' "It is a dispatch/operand-load optimization only;",
   c' "all coefficients still come from the generated",
   c' "quotient constant table.",
   c' "",
   c' "Flags:",
   c' "  bit 0: multiply the final affine sum by a memory",
   c' "         condition word.",
   c' "  bit 1: seed q_acc from a constant-table word",
   c' "         before reading the counted term blocks."]

/-- Before the read of the condition pointer (deployed lines 1707–1708). -/
abbrev ma7Cond : List Trivia :=
  [c' "Optional condition pointer. When present, the",
   c' "whole identity is gated by mload(q_cond_ptr)."]

/-- Before the read of the seed (deployed lines 1715–1716). -/
abbrev ma7Seed : List Trivia :=
  [c' "Optional constant seed for affine identities",
   c' "with a standalone constant term."]

/-- Before the read of the five counts (deployed lines 1722–1724). -/
abbrev ma7Counts : List Trivia :=
  [.blank,
   c' "Five one-byte counters describe the blocks that",
   c' "follow. Each block has a fixed-width internal layout,",
   c' "so q_pc can advance without per-term tags."]

/-- Before the group of `LIN7` blocks (deployed line 1738). -/
abbrev ma7Lin : List Trivia :=
  [.blank,
   c' "LIN7 blocks: q_acc += sum_i c_i * limb_i."]

/-- Before the group of `BILIN7_ROW` blocks (deployed line 1753). -/
abbrev ma7Row : List Trivia :=
  [.blank,
   c' "BILIN7_ROW blocks: q_acc += lhs * sum_i c_i * rhs_i."]

/-- Before the group of `BILIN7_PAIRWISE` blocks (deployed lines 1775–1776). -/
abbrev ma7Pairwise : List Trivia :=
  [.blank,
   c' "BILIN7_PAIRWISE blocks: q_acc += weighted 7-by-7",
   c' "product convolution."]

/-- Before the group of linear terms (deployed line 1801). -/
abbrev ma7Mem : List Trivia :=
  [.blank,
   c' "Extra linear memory terms outside the 7-limb shapes."]

/-- Before the group of product terms (deployed line 1814). -/
abbrev ma7Prod : List Trivia :=
  [.blank,
   c' "Extra binary product terms outside the 7-limb shapes."]

/-- Before the multiplication by the condition (deployed lines 1833–1834). -/
abbrev ma7Gate : List Trivia :=
  [c' "Apply the optional gate condition last so every",
   c' "subterm shares the same selector/condition."]

/-- Before `q_top := q_acc` (deployed line 1837). -/
abbrev ma7Push : List Trivia :=
  [c' "MODARITH7 pushes its fused identity value."]

/-! ### The helpers (`Midfall.Ir.Blocks.Quotient.Steps`) -/

/-- Before the helper `q_pow5` (deployed lines 1320–1330). -/
abbrev helperPow5 : List Trivia :=
  [c' "VK-specialized identity helper for Poseidon S-box terms.",
   c' "",
   c' "Rust source shape:",
   c' "  circuits/src/hash/poseidon/poseidon_chip.rs::sbox",
   c' "  full_round_gate / partial_round_gate",
   c' "  circuits/src/hash/poseidon/round_skips.rs::RoundId",
   c' "",
   c' "The Rust verifier only sees this as an Expression tree from",
   c' "`vk.cs.gates`; the generator emits q_pow5 after recognizing five",
   c' "equal multiplicative factors. It is a codegen shortcut for x^5,",
   c' "not a separate verifier rule."]

/-- Before the helper `q_pow5` of the direct quotient (Rust
    `quotient_numerator/direct/emit.rs:846-853`, on the branch `quotient-hybrid`; not in the
    deployed contract). -/
abbrev helperPow5Direct : List Trivia :=
  [c' "x^5 (Poseidon S-box) used by the structured family bodies."]

/-- Before the helper `q_limb7` (`QuotientHelpers.yul:26`; not in the deployed contract). -/
abbrev helperLimb7 : List Trivia :=
  [c' "Compact evaluator for a recurring 7-limb foreign-field linear",
   c' "combination.",
   c' "",
   c' "Rust source shape:",
   c' "  circuits/src/field/foreign/params.rs::base_powers",
   c' "  foreign/gates/norm.rs::Foreign-field normalization",
   c' "  foreign/gates/mul.rs::Foreign-field multiplication",
   c' "",
   c' "This evaluates sum_i base_powers[i] * limb_i over Fr for this",
   c' "generated 7-limb basis. It is used for normalization and the",
   c' "sum_x/sum_y/sum_z pieces of multiplication."]

/-- Before the helper `q_limb7_wide` (`QuotientHelpers.yul:50`; not in the deployed contract). -/
abbrev helperLimb7Wide : List Trivia :=
  [c' "Wide helper for the pairwise-product side of foreign-field",
   c' "multiplication.",
   c' "",
   c' "Rust source shape:",
   c' "  foreign/gates/mul.rs::Foreign-field multiplication",
   c' "  xys = pair_wise_prod(xs, ys)",
   c' "  sum_exprs(double_base_powers, xys)",
   c' "",
   c' "Native multiplication callbacks group repeated 7-term slices of",
   c' "the double-base product-convolution basis into q_limb7_wide."]

/-! ### After the loop (`Midfall.Ir.Blocks.Quotient.Tail`) -/

/-- Before the trash identities after the loop (deployed lines 2488–2494). -/
abbrev suffix : List Trivia :=
  [.blank,
   c' "Structured post-VM suffix. The current default uses this for",
   c' "regular trash constraints: it is smaller than fully unrolled",
   c' "Yul and cheaper than interpreting every trash operation.",
   c' "",
   c' "These generated blocks run after q_pc reaches q_end, but",
   c' "they still participate in the same identity order and write",
   c' "into the same numerator / selector accumulators."]

/-- Before the store of `-nu_y(x)` to `QUOTIENT_EVAL_MPTR` (deployed lines 2736–2738). -/
abbrev expected : List Trivia :=
  [.blank,
   c' "Fully evaluated identities are the constant-polynomial side",
   c' "of the linearization query. Rust subtracts that grouped",
   c' "scalar into expected_eval, so Solidity stores -nu_y(x)."]

/-- Before the last powers of the selector buckets (deployed lines 2688–2694). -/
abbrev tails : List Trivia :=
  [c' "Finish selector buckets by applying the codegen-known tail",
   c' "from each selector's last identity to the end of the global",
   c' "y-batch.",
   c' "",
   c' "After this step, every selector bucket is aligned with the",
   c' "final global y position and can be multiplied by its fixed",
   c' "selector commitment in the linearized MSM."]

/-! ### The direct quotient (`Midfall.Gen.Plan.Direct.Block`) -/

/-- Before the functions of the direct quotient, after a blank line and a line of four spaces
    (Rust `quotient_block`, `quotient_numerator/direct/emit.rs`, on the branch `quotient-hybrid`;
    not in the deployed contract). The other comments of the direct quotient depend on the circuit
    and are in `Midfall.Gen.Plan.Direct.Comment`. -/
abbrev directFunctions : List Trivia :=
  [.blank, .spaces 4,
   c' "===============================================================",
   c' "Direct quotient lowering: identity functions, helpers and argument families.",
   c' "Called by the batched identity numerator section below (see its header).",
   c' "==============================================================="]

end Midfall.Ir.Comments.Quotient
