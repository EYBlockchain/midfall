import Midfall.Ir.Helpers
import Midfall.Ir.Blocks.Quotient.Layout

/-!
# Midfall.Ir.Blocks.Quotient.Arms: the interpreter's arms without a loop

## Purpose
The quotient interpreter reads a program stored in the key's payload, one instruction per loop
iteration: it fetches the opcode, advances the cursor and switches on the opcode. This file writes
the arms of the opcodes with at most one operand and `fold_selector`, as decorated code (`PCode`):
one value, printed and proved about (SPEC §9, "Text"); and the frames of the three native arms,
around bodies given as a parameter. `Modarith7.lean` and `Records.lean` have the arms that read
records, `Dispatch.lean` the switch and the loop. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `advPC`, `ptrPC`, `spillPC`, `constReadPX`: the pieces the arms share.
* `pushMemU16PC`, `pushConstU8PC`, `popPC`, `negPC`, `constU8PC`, `memU16PC`: the small arms.
* `foldSelectorPC`: `fold_selector`.
* `natResetPC`, `prePC`: the reset of the native arms; comment lines before a list of statements.
* `nativePermPC`, `nativeLookupPC`, `nativeIdentPC`: the native frames.

One arm prints (each line indented by 20)

```
// VM 0x06 ADD: pop one spilled stack word and add it to q_top.
case 0x06 {
    // (two comment lines)
    q_sp := sub(q_sp, 0x20)
    q_top := addmod(mload(q_sp), q_top, r)
}
```

The stack and the constant table are reached through the variables `q_sp` and `q_const_mptr`,
which the code before the loop binds. The addresses an iteration uses are therefore annotations,
checked at generation against those variables' known values.

| Slot | Use |
| --- | --- |
| `stack[depth]` | written by a push when a value is on top (`spillPC`) |
| `stack[depth - 1]` | read by `add` and `mul` |
| `data[dIdx p]` | the word at the pointer `p`, read by `0x05`, `0x10`, `0x11` |
| `numer[0]`, `sel[idx]`, `spow[gap]` | the accumulators and the power, by `fold_selector` |
| `vk[…]` | opcode, operands, constants |

## Main statements
* `spillPC_toACode`, `pushMemU16PC_toACode`, `pushConstU8PC_toACode`, `popPC_toACode`,
  `negPC_toACode`, `constU8PC_toACode`, `memU16PC_toACode`, `foldSelectorPC_toACode`,
  `natResetPC_toACode`: the pieces, decorations dropped (`rfl`).
* `nativePermPC_toACode`, `nativeLookupPC_toACode`, `nativeIdentPC_toACode`: the native frames
  are the reset, then the body.

## Proof strategy
`rfl`; a list with comment lines before it is split on whether it is empty (`toACodeL_prePC`).

## Assumptions
None.

## References
SPEC §7.1 (the interpreter as checked code), §9 ("Text"); PLAN §3 decision 47; template
`proofs/solidity-verifier/templates/partials/quotient_numerator/QuotientNumeratorBlock.yul` lines
487–500 (`0x05`), 503–509 (`0x06`), 512–518 (`0x07`), 521–526 (`0x08`), 537–549 (`0x09`), 552–559
(`0x0c`), 562–569 (`0x0d`), 591–598 (`0x10`), 601–607
(`0x11`), 1048–1071 (`0x19`), 1074–1096 (`0x1f`), 1099–1126 (`0x1b`), 1147–1180 (`0x0b`). Deployed
contract lines 1617–1666 and 1841–2475.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-! ### Shared pieces -/

/-- `q_pc := add(q_pc, k)`, `k` in decimal. -/
def advPC (k : Nat) : PCode := .assign "q_pc" (padd (pv "q_pc") (pd k))

/-- `let q_ptr := shr(240, mload(q_pc))` and the cursor advanced by two: the two-byte operand,
    of value `p`; `t` are the comment lines before. -/
def ptrPC (t : List Trivia) (p : Nat) : List PCode :=
  [.pre t (.letE "q_ptr" (.rom (.top 2) (pv "q_pc") p)), advPC 2]

/-- `if q_has_top { mstore(q_sp, q_top) q_sp := add(q_sp, 0x20) }`: store the cached top at
    `stack[d]` and move the stack pointer up. -/
def spillPC (d : Nat) : PCode :=
  .ifNZ (pv "q_has_top") [.store (pv "q_sp") "stack" d (pv "q_top"),
    .assign "q_sp" (padd (pv "q_sp") (ph 0x20))] false

/-- `mload(add(q_const_mptr, shl(5, qconst)))`: constant `c` of the table, a read-only read. -/
def constReadPX (cfg : QCfg) (c : Nat) : PExpr :=
  .rom .word (padd (pv "q_const_mptr") (.op2 .shl (pd 5) (pv "qconst"))) (cAt cfg c)

/-! ### The small arms -/

section Arms
variable (cfg : QCfg) (len : Nat)

/-- **Opcode `0x05`** (`push_mem_u16`), `d` words spilled: push the data word at the operand
    `p`. -/
def pushMemU16PC (d p : Nat) : List PCode :=
  ptrPC [c' "Operand layout: u16 absolute memory pointer. The",
    c' "memory planner keeps the hot quotient frame below",
    c' "64 KiB when this compact form is emitted."] p ++
  [spillPC d, .assign "q_top" (.load (pv "q_ptr") "data" (dIdx cfg len p)),
   .assign "q_has_top" (pd 1)]

/-- **Opcodes `0x06` (`add`, `o = addmod`) and `0x07` (`mul`, `o = mulmod`)**, `d` words spilled:
    pop one spilled word and combine it with the top; `t` are the arm's comment lines. -/
def popPC (o : Op3) (t : List Trivia) (d : Nat) : List PCode :=
  [.pre t (.assign "q_sp" (.op2 .sub (pv "q_sp") (ph 0x20))),
   .assign "q_top" (.op3 o (.load (pv "q_sp") "stack" (d - 1)) (pv "q_top") (pv "r"))]

/-- **Opcode `0x08`** (`neg`): negate the top. -/
def negPC : List PCode :=
  [.pre [c' "addmod(0, r - x, r) maps zero back to zero and every",
         c' "nonzero scalar to its canonical additive inverse."]
     (.assign "q_top" (.op3 .addmod (pd 0) (.op2 .sub (pv "r") (pv "q_top")) (pv "r")))]

/-- **Opcode `0x09`** (`push_const_u8`), `d` words spilled: push constant `c` of the table. The
    cursor is advanced last. -/
def pushConstU8PC (d c : Nat) : List PCode :=
  [.pre [c' "One-byte variant for the common case where the",
         c' "constant table has fewer than 256 referenced slots."]
     (.letE "qconst" (.rom .byte0 (pv "q_pc") c)),
   spillPC d, .assign "q_top" (constReadPX cfg c), .assign "q_has_top" (pd 1), advPC 1]

/-- **Opcodes `0x0c` (`add_const_u8`, `o = addmod`) and `0x0d` (`mul_const_u8`, `o = mulmod`)**:
    combine the top with constant `c` of the table, itself a part of the read-only region; `t` are
    the arm's comment lines. -/
def constU8PC (o : Op3) (t : List Trivia) (c : Nat) : List PCode :=
  [.pre t (.letE "qconst" (.rom .byte0 (pv "q_pc") c)), advPC 1,
   .assign "q_top" (.op3 o (pv "q_top") (constReadPX cfg c) (pv "r"))]

/-- **Opcodes `0x10` (`add_mem_u16`, `o = addmod`) and `0x11` (`mul_mem_u16`, `o = mulmod`)**:
    combine the top with the data word at the operand `p`; `t` are the arm's comment lines. -/
def memU16PC (o : Op3) (t : List Trivia) (p : Nat) : List PCode :=
  ptrPC t p ++
  [.assign "q_top" (.op3 o (pv "q_top") (.load (pv "q_ptr") "data" (dIdx cfg len p)) (pv "r"))]

/-- **Opcode `0x0b`** (`fold_selector`), bucket `idx`, power `gap`: one read gives the three
    operand bytes; the main accumulator is multiplied by `y`; the bucket is multiplied by the
    power word `gap` (unless `gap` is 0), then gains the top. -/
def foldSelectorPC (idx gap : Nat) : List PCode :=
  let numer := ph (cfg.numerAddr len)
  [.pre [c' "Operand layout packed into three bytes:",
         c' "  high byte: selector bucket index;",
         c' "  low u16 : y-power gap since this selector's",
         c' "            previous contribution."]
     (.letE "q_selector_payload" (.rom (.top 3) (pv "q_pc") (idx * 65536 + gap))),
   advPC 3,
   .letE "q_sel_idx" (.op2 .shr (pd 16) (pv "q_selector_payload")),
   .letE "q_sel_gap" (.op2 .and (pv "q_selector_payload") (ph 0xffff)),
   .letE "q_eval" (pv "q_top"),
   .assign "q_has_top" (pd 0),
   .pre [c' "Simple-selector identity: keep the same y-batch",
         c' "position as main identities, then advance only this",
         c' "selector bucket by its codegen-known gap.",
         c' "",
         c' "The global fully-evaluated accumulator is still",
         c' "multiplied by y so later main identities land at the",
         c' "same y powers as Rust's reverse fold."]
     (.store numer "numer" 0 (pmulmod (.load numer "numer" 0) (pv "y") (pv "r"))),
   .letE "q_target_ptr" (padd (pn "SELECTOR_ACC_MPTR" (cfg.selAddr len))
     (.op2 .shl (pd 5) (pv "q_sel_idx"))),
   .letE "q_sel_acc" (.load (pv "q_target_ptr") "sel" idx),
   .ifNZ (pv "q_sel_gap") [
     .pre [c' "Selector buckets are sparse in the global",
           c' "identity stream. Precomputed y^gap advances only",
           c' "this selector's local accumulator."]
       (.assign "q_sel_acc" (pmulmod (pv "q_sel_acc")
         (.load (padd (ph (cfg.spowAddr len)) (.op2 .shl (pd 5) (pv "q_sel_gap"))) "spow" gap)
         (pv "r")))] false,
   .store (pv "q_target_ptr") "sel" idx (.op3 .addmod (pv "q_sel_acc") (pv "q_eval") (pv "r"))]

/-! ### The native frames -/

/-- Comment lines before the first statement of a list (nothing is printed before an empty
    list). -/
def prePC (t : List Trivia) : List PCode → List PCode
  | [] => []
  | c :: cs => .pre t c :: cs

/-- **The reset of the native arms**: no live top, nothing spilled. `t1`, `t2` are the comment lines
    before the first and the third statement. -/
def natResetPC (t1 t2 : List Trivia) : List PCode :=
  [.pre t1 (.assign "q_top" (pd 0)), .assign "q_has_top" (pd 0),
   .pre t2 (.assign "q_sp" (ph (cfg.stackAddr len)))]

/-- **Opcode `0x19`** (`native_permutation`): the reset, then the generated body `b`. -/
def nativePermPC (b : List PCode) : List PCode :=
  natResetPC cfg len
    [c' "Native callbacks are identity-boundary opcodes. They",
     c' "must not inherit any partially evaluated VM stack",
     c' "state from the previous expression."]
    [c' "The generated loop below uses program.stack_mptr as",
     c' "its scratch-table base, not as a conventional VM",
     c' "stack. The Rust memory planner must reserve enough",
     c' "words for structured_permutation_scratch_words(meta)",
     c' "whenever this opcode can appear."] ++
  prePC [c' "The generated lines below call the same fold snippets",
         c' "used by interpreted expressions, so trace IDs and",
         c' "y-batch positions remain contiguous."] b

/-- **Opcode `0x1f`** (`native_lookup`): the reset, then the generated body `b`. -/
def nativeLookupPC (b : List PCode) : List PCode :=
  natResetPC cfg len
    [c' "Reset VM stack state before entering structured",
     c' "lookup Yul. Lookup callbacks own their scratch",
     c' "layout and perform all needed folds internally."]
    [c' "The generated loop below uses program.stack_mptr as",
     c' "f+beta/prefix/suffix scratch rather than as a",
     c' "conventional VM stack. The Rust memory planner must",
     c' "reserve structured_lookup_scratch_words(meta)."] ++
  prePC [c' "Generated LogUp code follows the same y-batch order",
         c' "as the Rust identity stream."] b

/-- **Opcode `0x1b`** (`native_identity`), identity `k`: read the index, reset, and dispatch on the
    index to the generated body `nb (.ident j)`; the inner `default` reverts, on one line. -/
def nativeIdentPC (nb : NK → List PCode) (k : Nat) : List PCode :=
  [.pre [c' "Operand layout: u16 native callback index. The",
         c' "manifest validates that callback indexes appear in",
         c' "generated order and target existing switch cases."]
     (.letE "q_native_idx" (.rom (.top 2) (pv "q_pc") k)), advPC 2] ++
  natResetPC cfg len
    [c' "Heavy identities are whole expressions, so clear the",
     c' "interpreter stack before dispatching."] [] ++
  [.pre [c' <| "Native identity sub-cases are generated from selected heavy gate " ++
      "identities."]
     (.switch (pv "q_native_idx") cfg.nident (fun j => j)
       (fun j => if j < cfg.nident then nb (.ident j) else [.revert0])
       (fun j => if j < cfg.nident then { key := .dec } else { flat := true }))]

/-! ### The erasures -/

/-- Comment lines before a list do not change its code. -/
theorem toACodeL_prePC (t : List Trivia) (b : List PCode) : toACodeL (prePC t b) = toACodeL b := by
  cases b <;> rfl

/-- The spill, decorations dropped. -/
theorem spillPC_toACode (d : Nat) : (spillPC d).toACode =
    .ifNZ (av "q_has_top") [.store (av "q_sp") "stack" d (av "q_top"),
      .assign "q_sp" (aadd (av "q_sp") (al 0x20))] := rfl

/-- The constant's read, formats dropped. -/
theorem constReadPX_toAExpr (c : Nat) : (constReadPX cfg c).toAExpr =
    .rom .word (aadd (av "q_const_mptr") (.op2 .shl (al 5) (av "qconst"))) (cAt cfg c) := rfl

/-- Opcode `0x05`, decorations dropped. -/
theorem pushMemU16PC_toACode (d p : Nat) : toACodeL (pushMemU16PC cfg len d p) =
    [.letE "q_ptr" (.rom (.top 2) (av "q_pc") p), .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .ifNZ (av "q_has_top") [.store (av "q_sp") "stack" d (av "q_top"),
       .assign "q_sp" (aadd (av "q_sp") (al 0x20))],
     .assign "q_top" (.load (av "q_ptr") "data" (dIdx cfg len p)),
     .assign "q_has_top" (al 1)] := rfl

/-- Opcodes `0x06` and `0x07`, decorations dropped. -/
theorem popPC_toACode (o : Op3) (t : List Trivia) (d : Nat) : toACodeL (popPC o t d) =
    [.assign "q_sp" (.op2 .sub (av "q_sp") (al 0x20)),
     .assign "q_top" (.op3 o (.load (av "q_sp") "stack" (d - 1)) (av "q_top") (av "r"))] := rfl

/-- Opcode `0x08`, decorations dropped. -/
theorem negPC_toACode : toACodeL negPC =
    [.assign "q_top" (.op3 .addmod (al 0) (.op2 .sub (av "r") (av "q_top")) (av "r"))] := rfl

/-- Opcode `0x09`, decorations dropped. -/
theorem pushConstU8PC_toACode (d c : Nat) : toACodeL (pushConstU8PC cfg d c) =
    [.letE "qconst" (.rom .byte0 (av "q_pc") c),
     .ifNZ (av "q_has_top") [.store (av "q_sp") "stack" d (av "q_top"),
       .assign "q_sp" (aadd (av "q_sp") (al 0x20))],
     .assign "q_top" (.rom .word (aadd (av "q_const_mptr") (.op2 .shl (al 5) (av "qconst")))
       (cAt cfg c)),
     .assign "q_has_top" (al 1), .assign "q_pc" (aadd (av "q_pc") (al 1))] := rfl

/-- Opcodes `0x0c` and `0x0d`, decorations dropped. -/
theorem constU8PC_toACode (o : Op3) (t : List Trivia) (c : Nat) :
    toACodeL (constU8PC cfg o t c) =
    [.letE "qconst" (.rom .byte0 (av "q_pc") c), .assign "q_pc" (aadd (av "q_pc") (al 1)),
     .assign "q_top" (.op3 o (av "q_top")
       (.rom .word (aadd (av "q_const_mptr") (.op2 .shl (al 5) (av "qconst"))) (cAt cfg c))
       (av "r"))] := rfl

/-- Opcodes `0x10` and `0x11`, decorations dropped. -/
theorem memU16PC_toACode (o : Op3) (t : List Trivia) (p : Nat) :
    toACodeL (memU16PC cfg len o t p) =
    [.letE "q_ptr" (.rom (.top 2) (av "q_pc") p), .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .assign "q_top" (.op3 o (av "q_top") (.load (av "q_ptr") "data" (dIdx cfg len p))
       (av "r"))] := rfl

/-- Opcode `0x0b`, decorations dropped. -/
theorem foldSelectorPC_toACode (idx gap : Nat) : toACodeL (foldSelectorPC cfg len idx gap) =
    [.letE "q_selector_payload" (.rom (.top 3) (av "q_pc") (idx * 65536 + gap)),
     .assign "q_pc" (aadd (av "q_pc") (al 3)),
     .letE "q_sel_idx" (.op2 .shr (al 16) (av "q_selector_payload")),
     .letE "q_sel_gap" (.op2 .and (av "q_selector_payload") (al 0xffff)),
     .letE "q_eval" (av "q_top"), .assign "q_has_top" (al 0),
     .store (al (cfg.numerAddr len)) "numer" 0
       (.op3 .mulmod (.load (al (cfg.numerAddr len)) "numer" 0) (av "y") (av "r")),
     .letE "q_target_ptr" (aadd (al (cfg.selAddr len)) (.op2 .shl (al 5) (av "q_sel_idx"))),
     .letE "q_sel_acc" (.load (av "q_target_ptr") "sel" idx),
     .ifNZ (av "q_sel_gap") [.assign "q_sel_acc" (.op3 .mulmod (av "q_sel_acc")
       (.load (aadd (al (cfg.spowAddr len)) (.op2 .shl (al 5) (av "q_sel_gap"))) "spow" gap)
       (av "r"))],
     .store (av "q_target_ptr") "sel" idx (.op3 .addmod (av "q_sel_acc") (av "q_eval")
       (av "r"))] := rfl

/-- The reset of the native arms, decorations dropped. -/
theorem natResetPC_toACode (t1 t2 : List Trivia) : toACodeL (natResetPC cfg len t1 t2) =
    [.assign "q_top" (al 0), .assign "q_has_top" (al 0),
     .assign "q_sp" (al (cfg.stackAddr len))] := rfl

/-- **Opcode `0x19`, decorations dropped**: the reset, then the body. -/
theorem nativePermPC_toACode (b : List PCode) : toACodeL (nativePermPC cfg len b) =
    [.assign "q_top" (al 0), .assign "q_has_top" (al 0),
     .assign "q_sp" (al (cfg.stackAddr len))] ++ toACodeL b := by
  rw [nativePermPC, toACodeL_append, toACodeL_prePC, natResetPC_toACode]

/-- **Opcode `0x1f`, decorations dropped**: the reset, then the body. -/
theorem nativeLookupPC_toACode (b : List PCode) : toACodeL (nativeLookupPC cfg len b) =
    [.assign "q_top" (al 0), .assign "q_has_top" (al 0),
     .assign "q_sp" (al (cfg.stackAddr len))] ++ toACodeL b := by
  rw [nativeLookupPC, toACodeL_append, toACodeL_prePC, natResetPC_toACode]

/-- **Opcode `0x1b`, decorations dropped**: the index's read, the reset, the inner switch over the
    bodies. -/
theorem nativeIdentPC_toACode (nb : NK → List PCode) (k : Nat) :
    toACodeL (nativeIdentPC cfg len nb k) =
    [.letE "q_native_idx" (.rom (.top 2) (av "q_pc") k),
     .assign "q_pc" (aadd (av "q_pc") (al 2)),
     .assign "q_top" (al 0), .assign "q_has_top" (al 0), .assign "q_sp" (al (cfg.stackAddr len)),
     .switch (av "q_native_idx") cfg.nident (fun j => j)
       (fun j => toACodeL (if j < cfg.nident then nb (.ident j) else [.revert0]))] := rfl

end Arms

end Midfall.Ir.Qvm
