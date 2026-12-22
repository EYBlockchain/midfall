import Midfall.Gen.Plan.Quotient.Expr
import Midfall.Ir.Layout

/-!
# Midfall.Gen.Plan.Quotient.Consts: the constant table of the quotient program

## Purpose
Instructions name constants by their number in a table that the key contract carries (SPEC §7.4;
`docs/quotient-compiler-inventory.md` §10.2, file 5). The compiler builds the table while it emits:
a constant gets a slot the first time it is used, and keeps it. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `slot`: the slot of a constant, and the table with the constant in it.

## Main statements
None here; `Midfall.Proofs.Quotient.slot_correct`: the slot holds the constant, and the old table is
a prefix of the new one, so every slot handed out before keeps its value.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`,
1786-1796 (`const_slot`). `peek_u8_const_slots` (1809-1827), which predicts slots for the
recognisers of fused forms, has no counterpart: see `Midfall/Gen/Plan/Quotient/Fuse.lean`. SPEC
§7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open YulSemantics.EVM (U256)

/-- **The slot of the constant `w`**: the position of `w` in the table `T` when it is there;
    otherwise `w` is appended and its position is the table's old length. An error when the table
    already has 65,536 constants (Rust `const_slot`, `vm/mod.rs:1786-1796`). -/
def slot (T : List U256) (w : U256) : Except QError (Nat × List U256) :=
  match T.idxOf? w with
  | some i => .ok (i, T)
  | none => if T.length ≤ 65535 then .ok (T.length, T ++ [w]) else .error .tooManyConstants

end Midfall.Gen.Quotient
