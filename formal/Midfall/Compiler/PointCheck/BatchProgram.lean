import Midfall.Compiler.PointCheck.Certificate

/-! A candidate for the fixed 34-point IVC preflight. This is separate
from the default generator. Both blocks below have the same size check.
The batch writes the raw points, each followed by a zero scalar, into
the first 5440 bytes of the key window before the key is copied. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck.IVCBatch

open Midfall Midfall.Lowering
open Midfall.CheckedGenerator.Direct (num)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

def positions : List Nat := consecutive 32 100 ++ [7460, 7748]

def pack (dst : Nat) : List Nat → Block
  | [] => []
  | p :: ps => copy dst (num p) :: zero dst :: pack (dst + 160) ps

def invoke : Expr :=
  .builtin .staticcall [num (Yul.g1MsmGasPairs 34), num 0x0c, num 13952,
    num 5440, num 0, num 0]

def guardCall : Stmt := .cond (.builtin .iszero [invoke]) reject

def batched : Block :=
  longEnough 7876 :: (pack 13952 positions ++ [guardCall])

def original : Block :=
  [longEnough 7876, loop 13952 100 4196] ++
    point 13952 (num 7460) ++ point 13952 (num 7748)

def code (b : Block) : Block := [.block b]

/-- These conditions identify the exact instantiation of the old generator
and reserve the larger scratch region required by the new block. -/
structure Matches (pv : PlanView) : Prop where
  ok : check pv = true
  dst : scratch pv = 13952
  size : 5440 ≤ pv.vk.len
  first : start pv = 100
  count : (plan pv).prefixG1Count = 32
  f : fPos pv = 7460
  pi : piPos pv = 7748

theorem matches_original {pv : PlanView} (h : Matches pv) : body pv = code original := by
  simp only [body, inner, limit, stop, h.pi, h.f, h.dst, h.first, h.count]
  rfl

theorem matches_offsets {pv : PlanView} (h : Matches pv) : offsets pv = positions := by
  rw [offsets_eq, h.first, h.count, h.f, h.pi]; rfl

#assert_axioms matches_original [propext] native []
#assert_axioms matches_offsets [propext, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.IVCBatch
