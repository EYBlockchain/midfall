import Midfall.Ir.Helpers
import Midfall.Ir.Blocks.Comments.Final

/-!
# Midfall.Ir.Blocks.Final: the final family (the return block)

## Purpose
The last block of `verifyProof`'s second `assembly` block: store the word 1 and return it. Every
input that reaches it has passed every check, so the Solidity ABI observes `true`. Written once
as a decorated code value (`PCode`), printed and proved about (SPEC §9, "Text"; PLAN §3 decision
42), and compared with the deployed contract by the text test (`test/text`). Layer 2 (`Ir`) of
SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Final`; the code
refers to them by name.

## Main definitions
* `finalPC rA`: the comment, `mstore(RETURN_MPTR, 1)` and `return(RETURN_MPTR, 0x20)`, where the
  constant `RETURN_MPTR` has the value `rA` and is the address of the slot `out[0]`.

At indentation 12 it prints

```
// Success path is terminal. Invalid inputs have already reverted,
// so the Solidity ABI observes `true`.
mstore(RETURN_MPTR, 1)
return(RETURN_MPTR, 0x20)
```

| Slot | Use | Meaning |
| --- | --- | --- |
| `out[0]` (`RETURN_MPTR`) | written, then returned | the word 1 |

The check accepts `return` only on a clean path (no failure untested), so the block can only
follow code whose triples end clean (`Midfall.Proofs.Coverage.Acc.clean`).

## Main statements
* `finalPC_toACode`: the block, decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §6 (block inventory, row 34); `docs/generator-inventory.md` §4 (block 29, `TraceReturn.yul`,
end); deployed contract lines 3489–3492.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- The return block: `mstore(RETURN_MPTR, 1)`, `return(RETURN_MPTR, 0x20)`, with the template's
    comment; `rA` is `RETURN_MPTR`'s value, the address of `out[0]`. No Rust parameter. -/
def finalPC (rA : Nat) : List PCode :=
  [.pre Comments.Final.success (.store (pn "RETURN_MPTR" rA) .out 0 (pd 1)),
   .ret (pn "RETURN_MPTR" rA) .out 0]

/-- **The return block, decorations dropped.** -/
theorem finalPC_toACode (rA : Nat) :
    toACodeL (finalPC rA) = [.store (al rA) .out 0 (al 1), .ret (al rA) .out 0] := rfl

end Midfall.Ir
