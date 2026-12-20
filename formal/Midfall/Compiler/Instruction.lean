import Midfall.Compiler.Symbol

/-!
Checked witnesses for the arithmetic instructions of a quotient identity.
A hint may be produced by any decoder. Its opcode, immediates, table reads and
memory footprint are checked against the original inputs before it can be used.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

inductive Op where
  | pushConst (slot : Nat) (v : FrR)
  | pushConstU8 (slot : Nat) (v : FrR)
  | pushMemLiteral (p : Nat)
  | pushMemU16 (p : Nat)
  | pushMemToken (t : Nat)
  | pushMemTokenOffset (t p : Nat)
  | add
  | mul
  | neg
  | pow5
  | addConstU8 (slot : Nat) (v : FrR)
  | mulConstU8 (slot : Nat) (v : FrR)
  | addConst (slot : Nat) (v : FrR)
  | mulConst (slot : Nat) (v : FrR)
  | addMemU16 (p : Nat)
  | mulMemU16 (p : Nat)

def Op.code : Op → Nat
  | .pushConst _ _ => qOpPushConst
  | .pushConstU8 _ _ => qOpPushConstU8
  | .pushMemLiteral _ => qOpPushMemLiteral
  | .pushMemU16 _ => qOpPushMemU16
  | .pushMemToken _ => qOpPushMemToken
  | .pushMemTokenOffset _ _ => qOpPushMemTokenOffset
  | .add => qOpAdd
  | .mul => qOpMul
  | .neg => qOpNeg
  | .pow5 => qOpPow5
  | .addConstU8 _ _ => qOpAddConstU8
  | .mulConstU8 _ _ => qOpMulConstU8
  | .addConst _ _ => qOpAddConst
  | .mulConst _ _ => qOpMulConst
  | .addMemU16 _ => qOpAddMemU16
  | .mulMemU16 _ => qOpMulMemU16

def Op.width : Op → Nat
  | .pushConst _ _ => 3
  | .pushConstU8 _ _ => 2
  | .pushMemLiteral _ => 5
  | .pushMemU16 _ => 3
  | .pushMemToken _ => 2
  | .pushMemTokenOffset _ _ => 6
  | .add => 1
  | .mul => 1
  | .neg => 1
  | .pow5 => 1
  | .addConstU8 _ _ => 2
  | .mulConstU8 _ _ => 2
  | .addConst _ _ => 3
  | .mulConst _ _ => 3
  | .addMemU16 _ => 3
  | .mulMemU16 _ => 3

theorem Op.width_pos (o : Op) : 0 < o.width := by
  cases o <;> simp [Op.width]

def Op.run : Op → List Term → Option (List Term)
  | .pushConst _ v, xs => some (.lit v :: xs)
  | .pushConstU8 _ v, xs => some (.lit v :: xs)
  | .pushMemLiteral p, xs => some (.load (memKey (.literal p)) :: xs)
  | .pushMemU16 p, xs => some (.load (memKey (.literal p)) :: xs)
  | .pushMemToken t, xs => some (.load (memKey (.tokenOffset t 0)) :: xs)
  | .pushMemTokenOffset t p, xs => some (.load (memKey (.tokenOffset t p)) :: xs)
  | .add, y :: x :: xs => some (.add x y :: xs)
  | .mul, y :: x :: xs => some (.mul x y :: xs)
  | .neg, x :: xs => some (.neg x :: xs)
  | .pow5, x :: xs => some (.mul (.mul x (.mul x x)) (.mul x x) :: xs)
  | .addConstU8 _ v, x :: xs => some (.add x (.lit v) :: xs)
  | .mulConstU8 _ v, x :: xs => some (.mul x (.lit v) :: xs)
  | .addConst _ v, x :: xs => some (.add x (.lit v) :: xs)
  | .mulConst _ v, x :: xs => some (.mul x (.lit v) :: xs)
  | .addMemU16 p, x :: xs => some (.add x (.load (memKey (.literal p))) :: xs)
  | .mulMemU16 p, x :: xs => some (.mul x (.load (memKey (.literal p))) :: xs)
  | _, _ => none

def Op.operands (bs : List Nat) (cs : List Word256) (pc : Nat)
    (keys : List (Nat × Nat)) : Op → Prop
  | .pushConst slot v => (readU16 bs (pc + 1)).toOption = some slot ∧
      (constAt cs slot pc).toOption = some v.val
  | .pushConstU8 slot v => (byteAt bs (pc + 1)).toOption = some slot ∧
      (constAt cs slot pc).toOption = some v.val
  | .pushMemLiteral p => (readU32 bs (pc + 1)).toOption = some p ∧
      memKey (.literal p) ∈ keys
  | .pushMemU16 p => (readU16 bs (pc + 1)).toOption = some p ∧
      memKey (.literal p) ∈ keys
  | .pushMemToken t => (byteAt bs (pc + 1)).toOption = some t ∧
      memKey (.tokenOffset t 0) ∈ keys
  | .pushMemTokenOffset t p => (byteAt bs (pc + 1)).toOption = some t ∧
      (readU32 bs (pc + 2)).toOption = some p ∧
      memKey (.tokenOffset t p) ∈ keys
  | .add => True
  | .mul => True
  | .neg => True
  | .pow5 => True
  | .addConstU8 slot v => (byteAt bs (pc + 1)).toOption = some slot ∧
      (constAt cs slot pc).toOption = some v.val
  | .mulConstU8 slot v => (byteAt bs (pc + 1)).toOption = some slot ∧
      (constAt cs slot pc).toOption = some v.val
  | .addConst slot v => (readU16 bs (pc + 1)).toOption = some slot ∧
      (constAt cs slot pc).toOption = some v.val
  | .mulConst slot v => (readU16 bs (pc + 1)).toOption = some slot ∧
      (constAt cs slot pc).toOption = some v.val
  | .addMemU16 p => (readU16 bs (pc + 1)).toOption = some p ∧
      memKey (.literal p) ∈ keys
  | .mulMemU16 p => (readU16 bs (pc + 1)).toOption = some p ∧
      memKey (.literal p) ∈ keys

instance (bs : List Nat) (cs : List Word256) (pc : Nat)
    (keys : List (Nat × Nat)) (op : Op) : Decidable (op.operands bs cs pc keys) := by
  cases op <;> unfold Op.operands <;> infer_instance

end Midfall.CheckedGenerator.Vm
