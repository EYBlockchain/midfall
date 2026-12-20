import Midfall.Compiler.Segment

/-!
The four arithmetic segments in the test-SRS Poseidon key, at byte offsets
0, 17, 37 and 57 of the 88-byte program (lengths 13, 16, 16 and 16).
These small proofs exercise the checker inside the kernel. They do not
identify the enclosing key, the Yul interpreter or the other identities.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

namespace Examples

def alloc : Slots
  | .advice 0 0 => .literal 0x5680
  | .advice 1 0 => .literal 0x56a0
  | .advice 2 0 => .literal 0x56c0
  | .advice 3 0 => .literal 0x56e0
  | .advice 4 0 => .literal 0x5700
  | .advice 5 0 => .literal 0x5780
  | .advice 2 1 => .literal 0x5760
  | .fixed 6 0 => .literal 0x5840
  | _ => .literal 0

def row4 : Expr FrR :=
  .product (.simpleSelector 15)
    (.sum (.sum (.slot (.advice 2 0)) (.slot (.fixed 6 0))) (.negated (.slot (.advice 2 1))))

def cube (i : Nat) : Expr FrR :=
  let x := Expr.slot (F := FrR) (.advice i 0)
  .product (.simpleSelector 17)
    (.sum (.product x (.product x x)) (.negated (.slot (.advice (i+3) 0))))

def segment4 : List Nat :=
  [5, 0x56, 0xc0, 0x10, 0x58, 0x40, 5, 0x57, 0x60, 8, 6, 0x0d, 0]

def segment5 : List Nat :=
  [5, 0x56, 0x80, 0x11, 0x56, 0x80, 0x11, 0x56, 0x80, 5, 0x56, 0xe0, 8, 6, 0x0d, 0]

def segment6 : List Nat :=
  [5, 0x56, 0xa0, 0x11, 0x56, 0xa0, 0x11, 0x56, 0xa0, 5, 0x57, 0, 8, 6, 0x0d, 0]

def segment7 : List Nat :=
  [5, 0x56, 0xc0, 0x11, 0x56, 0xc0, 0x11, 0x56, 0xc0, 5, 0x57, 0x80, 8, 6, 0x0d, 0]

def accepts (e : Expr FrR) (bs : List Nat) : Bool :=
  check alloc (leafKeys (toExpr alloc e)) e bs [1]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem checked :
    accepts row4 segment4 = true ∧ accepts (cube 0) segment5 = true ∧
    accepts (cube 1) segment6 = true ∧ accepts (cube 2) segment7 = true := by
  decide +kernel

theorem refused :
    accepts row4 segment5 = false ∧
    accepts row4 (segment4.dropLast) = false ∧
    accepts row4 (segment4 ++ [6]) = false ∧
    accepts row4 (segment4.set 3 0x11) = false ∧
    accepts row4 (segment4.set 1 256) = false ∧
    accepts row4 (segment4.set 12 1) = false ∧
    check alloc [] row4 segment4 [1] = false ∧
    check alloc (leafKeys (toExpr alloc row4)) row4 segment4 [2] = false := by
  decide +kernel

end Examples

#assert_axioms Examples.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Examples.refused [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
