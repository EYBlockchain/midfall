import Midfall.Ir.Blocks.Quotient.Emit
import Midfall.Ir.Blocks.Quotient.Block

/-!
# Midfall.Ir.Blocks.Quotient.Prologue: the quotient block before the interpreter

## Purpose
The quotient block (`{ let y := … … pop(y) }` in the main assembly block) starts with registers,
loops that prepare memory, and identities computed inline; the interpreter follows. This file
writes the comments before the block, the two preparing loops and the comment before the inline
identities; the registers are `qRegsPC` (`Quotient/Block.lean`), the inline identities are
generated elsewhere and are a parameter here. `Quotient/Tail.lean` has the end of the block and the
block itself. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qHelpersTrivia`: the comment before the quotient's helper functions.
* `qBannerTrivia`: the comment before the block, after its first line.
* `qBucketsPC`: the loop that sets the selector buckets to 0.
* `qPowersPC`: the table of the powers of `y`.
* `qInlineTrivia`: the comment before the inline identities.
* `qProloguePC`: **the prologue**, from `let y` to that comment.

## Slots
| Slot | Use |
| --- | --- |
| `data[yIdx]` (`Y_MPTR`) | read into `y` |
| `numer[0]` | set to 0: the main accumulator |
| `sel[0 … nsel-1]` | set to 0: one accumulator per simple selector |
| `spow[1 … npow-1]` | `spow[i] = y^i`; `spow[0]` is neither written nor read |

## Emitted Yul

    for { let q_sel_zero_off := 0 } lt(q_sel_zero_off, 0x0140) { … } {
        mstore(add(SELECTOR_ACC_MPTR, q_sel_zero_off), 0)
    }
    {
        let q_y_power := 1
        for { let q_y_power_i := 1 } lt(q_y_power_i, 49) { … } {
            q_y_power := mulmod(q_y_power, y, r)
            mstore(add(0xa360, shl(5, q_y_power_i)), q_y_power)
        }
    }

## Loop invariants
* Buckets: before iteration `j`, `sel[i] = 0` for `i < j`, and `q_sel_zero_off = 32·j`.
* Powers: before the iteration for index `i`, `q_y_power = y^(i-1)` and `spow[k] = y^k` for
  `1 ≤ k < i`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
`QCfg.nsel` is the number of simple selectors and `QCfg.npow` is Rust's `selector_max_power + 1`, or
at most 1 when no power is needed.

## Not covered
* The trace render (template lines 108–111).
* The direct mode without a program (template lines 1229–1273): no pinned output has it.

## References
Template `QuotientNumeratorBlock.yul` lines 1–147; `QuotientHelpers.yul`. Rust
`src/lowering/render/models.rs:634-657` (`QuotientProgram`). Deployed lines 1314–1319, 1336–1465.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- The comment lines before the quotient's helpers, whether or not one is rendered. The first is
    the first line of an included template partial, hence four spaces further in
    (`QuotientHelpers.yul` lines 1–5; deployed lines 1314–1319). -/
def qHelpersTrivia : List Trivia :=
  [.blank,
   .shifted 4 "Optional quotient helper functions. Each one is rendered only",
   c' "when the Rust lowering pass recognized the corresponding",
   c' "expression shape in this generated verifier. They are pure Fr",
   c' "helpers and share the same FR_MODULUS as the surrounding",
   c' "numerator block."]

/-- **The comment before the quotient block**, without its first line, the rule `bar`: that line
    continues the last line of the helpers before it (`Midfall.Gen.quotientHelpersC`). Template
    lines 2–76; deployed lines 1336–1410. -/
def qBannerTrivia : List Trivia :=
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

/-- **The comment before the inline identities** (template lines 139–142; deployed lines
    1462–1465). It stands there whether or not there are inline identities. -/
def qInlineTrivia : List Trivia :=
  [.blank,
   c' "Direct inline prefix. These identities are generated as Yul",
   c' "before entering the VM. They use the same fold snippets as",
   c' "VM/native identities, so they occupy the same y-batch order."]

section
variable (cfg : QCfg) (len : Nat)

/-- `SELECTOR_ACC_MPTR`, by name. -/
def selPE : PExpr := pn "SELECTOR_ACC_MPTR" (cfg.selAddr len)

/-- **The selector buckets start at 0** (template lines 112–119; deployed lines 1440–1446); nothing
    for a circuit without simple selectors. -/
def qBucketsPC : List PCode :=
  if cfg.nsel = 0 then [] else
  let off := pv "q_sel_zero_off"
  [.pre [c' "Simple selectors are grouped into separate linearization",
         c' "buckets. They start at zero for every proof.",
         c' "q_sel_zero_off walks selector bucket byte offsets."]
    (.forN cfg.nsel [.letE "q_sel_zero_off" (pd 0)] (.op2 .lt off (ph (32 * cfg.nsel)))
      (fun _ => [.assign "q_sel_zero_off" (padd off (ph 0x20))])
      (fun j => [.pre [c' "B_s = 0 for each simple selector bucket."]
        (.store (padd (selPE cfg len) off) "sel" j (pd 0))]) .line)]

/-- **The table of the powers of `y`** (template lines 121–137; deployed lines 1447–1461); nothing
    when the program asks for no power, or there is no simple selector. Iteration `t` treats
    index `t + 1`. -/
def qPowersPC : List PCode :=
  if cfg.nsel = 0 ∨ cfg.npow ≤ 1 then [] else
  let i := pv "q_y_power_i"
  let pw := pv "q_y_power"
  [.pre [c' "Codegen knows the selector identity positions. Precompute",
         c' "the y^k powers needed for selector gap and tail updates,",
         c' "avoiding a runtime y^-1 modexp and per-identity selector",
         c' "scale maintenance."]
    (.block
      [.pre [c' "q_y_power holds y^i at the current loop index."] (.letE "q_y_power" (pd 1)),
       .pre [c' "Start at i=1 because y^0 = 1 is implicit and never read."]
         (.forN (cfg.npow - 1) [.letE "q_y_power_i" (pd 1)] (.op2 .lt i (pd cfg.npow))
           (fun _ => [.assign "q_y_power_i" (padd i (pd 1))])
           (fun t =>
             [.pre [c' "Advance from y^(i-1) to y^i modulo Fr."]
                (.assign "q_y_power" (pmulmod pw (pv "y") (pv "r"))),
              .pre [c' "Store y^i at selector_power_mptr + 32*i."]
                (.store (padd (ph (cfg.spowAddr len)) (.op2 .shl (pd 5) i)) "spow" (t + 1) pw)])
           .line)])]

/-- **The prologue**: the first registers, the buckets, the powers, then the inline identities
    `inline` and the machine's registers, after the comment on the inline identities (template lines
    80–170). -/
def qProloguePC (inline : List PCode) : List PCode :=
  qRegsPC cfg len ++ qBucketsPC cfg len ++ qPowersPC cfg len ++
    prePC qInlineTrivia (inline ++ qVmRegsPC cfg len)

end

end Midfall.Ir.Qvm
