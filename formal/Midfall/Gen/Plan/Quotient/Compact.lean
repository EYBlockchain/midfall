import Midfall.Gen.Plan.Quotient.Instr

/-!
# Midfall.Gen.Plan.Quotient.Compact: runs of added products as one instruction

## Purpose
After the code of all identities is there, Rust replaces four or more neighbouring instructions
`addConstMem` and `addProdConst` by one counted instruction. This file is that pass. Layer 3 (`Gen`)
of SPEC §5.3.

## Main definitions
* `asLin`, `asProd`: the operands of the two instructions.
* `runs`: the code cut into runs. `compactRun`: one run. `compact`: the pass.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here; the proof is in `Midfall/Proofs/Quotient/Compact.lean`. The runs together are
the code. Every instruction of a run changes the top only, by adding something that does not depend
on the top, so the order in a run does not matter.

## Assumptions
None.

## Not covered
Rust cuts a run after 65,535 instructions of one kind; here such a run is an error
(`CError.longRun`).

## References
`src/lowering/quotient_numerator/vm/mod.rs` of `proofs/solidity-verifier` at the pin `33281c58`:
1831-1914 (`compact_quotient_runs`, `is_affine_add_op`); `run_compaction_min_len = 4`. SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient

/-- The operands of a scaled word that is added. -/
def asLin : CInstr → Option (Nat × Nat)
  | .base (.addConstMem q c) => some (q, c)
  | _ => none

/-- The operands of a scaled product of two words that is added. -/
def asProd : CInstr → Option (Nat × Nat × Nat)
  | .addProdConst l r c => some (l, r, c)
  | _ => none

/-- An instruction that can be part of a run (Rust `is_affine_add_op`, `vm/mod.rs:1909-1914`). -/
def inRun (i : CInstr) : Bool := (asLin i).isSome || (asProd i).isSome

/-- **The code cut into pieces**: neighbouring instructions that can be part of a run are together,
    every other instruction is alone. -/
def runs : List CInstr → List (List CInstr)
  | [] => []
  | i :: is =>
    match inRun i, runs is with
    | true, (j :: g) :: gs => if inRun j then (i :: j :: g) :: gs else [i] :: (j :: g) :: gs
    | _, gs => [i] :: gs

/-- **One piece**: from four instructions on, one counted instruction: of both kinds if both occur,
    with the scaled words first, else of the one kind (Rust `vm/mod.rs:1858-1899`). -/
def compactRun (g : List CInstr) : Except CError (List CInstr) :=
  let ls := g.filterMap asLin
  let ps := g.filterMap asProd
  if ls.length + ps.length < 4 then .ok g
  else if 65535 ≤ ls.length ∨ 65535 ≤ ps.length then .error .longRun
  else if ps.isEmpty then .ok [.runConstMem ls]
  else if ls.isEmpty then .ok [.base (.runProdConst ps)]
  else .ok [.affineSum ls ps]

/-- **The pass** (Rust `compact_quotient_runs`, `vm/mod.rs:1831-1906`). -/
def compact (code : List CInstr) : Except CError (List CInstr) := do
  let gs ← (runs code).mapM compactRun
  .ok gs.flatten

end Midfall.Gen.Quotient
