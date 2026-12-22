import Midfall.Gen.Plan.Quotient.Instr
import Midfall.Reference.Exec.Circuit

/-!
# Midfall.Gen.Plan.Quotient.Fold: where the value of an identity goes

## Purpose
The verifier batches all identities with the powers of `y`: with `N` identities, the value of
identity `i` has the factor `y^(N-1-i)`. An identity whose gate has a simple selector is not added
to the main accumulator but to a bucket of its selector, because the selector's evaluation is not
known; the bucket later multiplies the selector's commitment. A bucket is only touched by its own
identities, so before adding it must catch up by `y^gap`, `gap` the distance to its previous
identity; at the end it must catch up by `y^tail`. This file computes buckets, gaps, tails and the
size of the table of powers, and the instruction that consumes a value. Layer 3 (`Gen`) of
SPEC §5.3; `docs/quotient-compiler-inventory.md` §10.2, file 7.

## Main definitions
* `Target`: the main accumulator or a bucket.
* `selectorCols`, `targetOf`: the buckets of a key, and the one of a gate.
* `Last`, `Last.set`: for each bucket, the index of its last identity so far.
* `gaps`, `lastOf`, `tails`: the distances.
* `maxPower`, `powerWords`: the table of powers.
* `foldI`: the instruction.

## Main statements
None (definitions only).

## Proof strategy
Not applicable here. Rust collects, for each bucket, the list of all its positions and reads the
distances off these lists. Here one walk over the identities carries the index of the last identity
of each bucket. This is the invariant of the proof (`Midfall/Proofs/Quotient/Fold.lean`): after `n`
identities, bucket `s` holds its group's sum up to a factor `y^(n-1-last s)`. `gaps` and `lastOf`
have the same recursion, so the proof is one induction.

## Assumptions
None.

## Example
For the targets main, 0, 1, 0, main the gaps are none, 0, 0, 2, none, and the tails 1 and 2.

## References
`src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin `33281c58`: 261-272
(`quotient_state_words`, `selector_power_words`), 291-358 (`selector_fold_plan`), 771-797 (the
bucket of a gate); `src/lowering/quotient_numerator/vm/mod.rs`: 1135-1160 (`fold_identity`);
`src/lowering/quotient_numerator/yul_emit.rs`: 198-225 (the selector of a gate). SPEC §7.4.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open Midfall.Ir.Qvm Midfall.Halo2

/-- **Where an identity's value goes** (Rust `QuotientTarget`). -/
inductive Target
  /-- The main accumulator. -/
  | main
  /-- The bucket with this number. -/
  | sel (s : Nat)
  deriving DecidableEq, Repr

/-! ### The bucket of a gate -/

/-- **The buckets**: the fixed columns that hold a simple selector, in increasing order. Bucket `s`
    belongs to entry `s` (Rust `sorted_simple`, `quotient.rs:771-772`). -/
def selectorCols {F : Type} (cs : ConstraintSystem F) : List Nat :=
  (List.range cs.numFixedColumns).filter cs.hasSimpleSelectorCol

/-- **The target of a gate's polynomials**: the bucket of its first simple selector; the main
    accumulator when it has none (Rust `yul_emit.rs:204-205`, `quotient.rs:779-791`). -/
def targetOf {F : Type} (cols : List Nat) (g : Gate F) : Except CError Target :=
  match g.queriedSelectors.toList.find? (·.isSimple) with
  | none => .ok .main
  | some s => match cols.idxOf? s.index with
    | some i => .ok (.sel i)
    | none => .error (.selectorColumn s.index)

/-! ### Distances -/

/-- For each bucket, the index of its last identity so far. -/
abbrev Last := Nat → Option Nat

/-- Identity number `n` goes to the target `t`. -/
def Last.set (l : Last) (t : Target) (n : Nat) : Last :=
  match t with
  | .main => l
  | .sel s => fun s' => if s' = s then some n else l s'

/-- The distance from the last identity of the target's bucket to identity `n`; zero for the first
    one, whose bucket is still empty; none for the main accumulator. -/
def Last.gap (l : Last) (t : Target) (n : Nat) : Option Nat :=
  match t with
  | .main => none
  | .sel s => some (match l s with | some m => n - m | none => 0)

/-- **The gap of each identity**, for identities number `n`, `n + 1`, … (Rust `gaps_by_identity`,
    `quotient.rs:295-338`). -/
def gaps (l : Last) (n : Nat) : List Target → List (Option Nat)
  | [] => []
  | t :: ts => l.gap t n :: gaps (l.set t n) (n + 1) ts

/-- The last identity of each bucket, after all identities. -/
def lastOf (l : Last) (n : Nat) : List Target → Last
  | [] => l
  | t :: ts => lastOf (l.set t n) (n + 1) ts

/-- **The tail of each bucket**: the number of identities after its last one; zero for a bucket
    without identities, which is zero (Rust `tail_exponents`, `quotient.rs:339-344`). -/
def tails (buckets : Nat) (ts : List Target) : List Nat :=
  (List.range buckets).map fun s => match lastOf (fun _ => none) 0 ts s with
    | some m => ts.length - 1 - m
    | none => 0

/-- The largest power of `y` that a gap or a tail needs (Rust `max_power`,
    `quotient.rs:345-351`). -/
def maxPower (gs : List (Option Nat)) (tl : List Nat) : Nat :=
  (gs.filterMap id ++ tl).foldl max 0

/-- **The number of words of the table of powers**: `y^i` is in word `i`, word 0 is not used; no
    table when no power is needed (Rust `selector_power_words`, `quotient.rs:266-272`). -/
def powerWords (m : Nat) : Nat := if m = 0 then 0 else m + 1

/-! ### The instruction -/

/-- **The instruction that consumes the value of an identity** with this target and gap (Rust
    `fold_identity`, `vm/mod.rs:1135-1160`). -/
def foldI (t : Target) (gap : Option Nat) : Except CError CInstr :=
  match t with
  | .main => .ok .foldMain
  | .sel s =>
      let g := gap.getD 0
      if 255 < s then .error (.selectorIndex s)
      else if 65535 < g then .error (.gap g)
      else .ok (.base (.foldSelector s g))

end Midfall.Gen.Quotient
