import Midfall.Ir.Blocks.Regions
import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Opening.Plan: the opening schedule

## Purpose
The plan record of the multi-open section (the deployed contract's "PCS computation", lines
2785–3411): which commitment is opened at which rotations, where each claimed evaluation and each
commitment is in memory, and in which order the commitments enter the last multi-scalar
multiplication. It is what `GLOSSARY.md` calls the *opening schedule*. The fields are the
information the Rust emitter gets from the protocol (its `IntermediateSets`) and from the memory
layout; everything the emitter computes from them (which form a point set is printed in, offsets,
the number of terms of the multi-scalar multiplication) is a function here, never a field. So the
record can later be computed from the constraint system by a port of `queries` and
`construct_intermediate_sets` (`kzg/mod.rs:97-422`) without touching a builder. Layer 2 (`Ir`) of
SPEC §5.3.

## Main definitions
* `EvalRef`, `ComRef`: where a claimed evaluation, a commitment, is. `OpenedCom`: a commitment with
  its evaluations. `OpeningSet`: a point set with its commitments.
* `OpeningSchedule`: the record.
* `OpeningWord`: the named words of memory the section uses, each with its Solidity constant and
  its position after `THETA_MPTR`, in one table; `adr`, `ld`, `winA`, `winLd`: their address, a
  read, the address and a read of word `i` of a window.
* `distinctRots`, `rotIx`: the distinct rotations in increasing order, and a rotation's position.
* `OpeningSet.rolled`, `OpeningSchedule.tab`, `OpeningSchedule.tabs`: which form a point set is
  printed in, the addresses its loop reads, the fixed tables of the layout
  (`Midfall.Ir.Layout.tabs`).
* `x1Count`, `evalOff`, `msmTerms`: the number of powers of `x1`, where the batched evaluations of
  a set start, the number of terms of the last multi-scalar multiplication.
* `scratch`: where the tables and the frame of the multi-scalar multiplication start.
* `wf`: the precondition of the builders, as a test.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
`wf`: what the Rust planner guarantees and the emitter relies on. The capacities in it are the
Rust layout's (`layout/mod.rs:564-568`).

## Not covered
* An evaluation in calldata (`Location::Calldata`, `kzg/mod.rs:728-731`): the generator copies every
  evaluation of the proof to memory (`encoding/mod.rs`, `REVERSED_EVALS_MPTR`), so `EvalRef` has
  no such case, and a set's form depends on its number of commitments only.
* The dummy queries of `fewer-point-sets` need nothing here: they change the sets, not how a set is
  printed (`intermediate_sets`, `kzg/mod.rs:424-435`).

## References
Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs` (`Query` 68–75, `CommitmentEntry` and
`IntermediateSets` 276–293, `sort_sets` 397–421, `final_msm_shape` 681–704, `q_eval_strategy`
719–738, `memory_requirements` 741–785), `src/lowering/layout/mod.rs` (`VkHeaderSlot` 218–249,
`ThetaSlot` 489–544, `theta_window` 553–591), `src/lowering/layout/memory.rs:797-820` (the scratch).
SPEC §8.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-! ### Commitments and evaluations -/

/-- **Where the claimed value of a commitment at a rotation is** (Rust `Query.eval`, `mod.rs:74`,
    a `Word` in memory). -/
inductive EvalRef
  /-- A word of the decoded evaluations of the proof, at address `a`; printed as a number. -/
  | proof (a : Nat)
  /-- The expected value of the linearized commitment, the word `QUOTIENT_EVAL_MPTR`
      (`computed_quotient_eval`, `encoding/mod.rs:518`); printed by name. -/
  | linearization
  deriving DecidableEq, Repr

/-- **Where a commitment is** (Rust `Query.comm`, `mod.rs:72`; Rust tells the last two apart by the
    name of their address). -/
inductive ComRef
  /-- A point in memory at address `a`: a commitment of the key or of the proof. -/
  | point (a : Nat)
  /-- The identity of the group, `G1_IDENTITY_MPTR` (`encoding/mod.rs:374`): a committed instance
      column. It has no term in the multi-scalar multiplication. -/
  | identity
  /-- The linearized commitment (`computed_quotient_comm`, `encoding/mod.rs:404`): no point in
      memory, but one term per limb of the quotient's commitment and one per simple selector. -/
  | linearization
  deriving DecidableEq, Repr

/-- **An opened commitment** (Rust `CommitmentEntry`, `mod.rs:277-284`, without its `set_index`). -/
structure OpenedCom where
  /-- The commitment. -/
  com : ComRef
  /-- Its claimed values, one per rotation of its point set, in the set's order. -/
  evals : List EvalRef
  deriving Repr

/-- **A point set**: the rotations its commitments are opened at (`IntermediateSets.point_sets`,
    `mod.rs:292`) and those commitments, in the order the queries were listed
    (`commitments_by_set`, `mod.rs:622-628`). Commitment `i` is batched with the power `x1^i`. -/
structure OpeningSet where
  /-- The rotations, in the order the set's evaluations are listed. -/
  rots : List Int
  /-- The commitments. -/
  coms : List OpenedCom
  deriving Repr

/-- `Q_EVAL_ROLL_THRESHOLD` (`mod.rs:707`): from this many commitments on, a set's evaluations are
    batched in a loop. -/
def rollThreshold : Nat := 4

/-- The set is printed with a loop (`q_eval_strategy`, `mod.rs:719-738`). -/
def OpeningSet.rolled (P : OpeningSet) : Bool := decide (rollThreshold ≤ P.coms.length)

/-- The evaluations of the set, commitment after commitment, each commitment's in the order of the
    rotations: the order of the table the loop reads (`mod.rs:1063-1073`). -/
def OpeningSet.refs (P : OpeningSet) : List EvalRef := P.coms.flatMap OpenedCom.evals

/-- The evaluations of the first commitment, which the sums start from (`mod.rs:1048`). -/
def OpeningSet.firstEvals (P : OpeningSet) : List EvalRef := (P.coms.map OpenedCom.evals).headD []

/-! ### The record -/

/-- **The opening schedule.** -/
structure OpeningSchedule where
  /-- The point sets, sorted by number of rotations (`sort_sets`, `mod.rs:397-421`). -/
  sets : List OpeningSet
  /-- Rust `meta.num_quotients`: the number of limbs of the quotient's commitment. -/
  numQuotients : Nat
  /-- The addresses of the simple selectors' commitments, in the order of their buckets
      (`simple_selector_cols`, `mod.rs:1533`, through `data.fixed_comms`, `:1643`). -/
  selectorComs : List Nat
  /-- Rust `truncated_challenges`: powers of `x1` and `x4` keep their low 128 bits. -/
  truncated : Bool
  /-- `TRANSCRIPT_MPTR`, where the frame of the pairing inputs starts too
      (`pcs_pairing_scratch_mptr`; both are `LOW_MEMORY_SCRATCH_START`, `layout/mod.rs:29-39`). -/
  lowMptr : Nat
  /-- `VK_MPTR`: the key's payload. -/
  vkMptr : Nat
  /-- `CHALLENGE_MPTR`: the end of the payload, where the region `data` starts. -/
  challengeMptr : Nat
  /-- `THETA_MPTR`: the named words follow it (`OpeningWord.word`). -/
  thetaMptr : Nat
  /-- `QUOTIENT_LIMB_COMMS_MPTR_BASE`: the limbs of the quotient's commitment. -/
  limbMptr : Nat
  /-- `SELECTOR_ACC_MPTR`: the selector buckets. -/
  selMptr : Nat
  deriving Repr

/-! ### Named words of memory -/

/-- The named words, and the first words of the named points and windows, of the region `data` that
    the section uses. -/
inductive OpeningWord
  /-- The evaluation point. -/ | x
  /-- The challenge that batches the commitments of a set. -/ | x1
  /-- The challenge that batches the sets in `f`. -/ | x2
  /-- The second evaluation point. -/ | x3
  /-- The challenge that batches the sets in the last opening. -/ | x4
  /-- The commitment to `f`. -/ | fCom
  /-- The proof of the last opening. -/ | pi
  /-- The expected value of the linearized commitment. -/ | quotientEval
  /-- Two words: `x^(n-1)`, which steps from limb to limb, and `1 - x^n`. -/ | quotient
  /-- The value of `f` at `x3`. -/ | fEval
  /-- The value of the last opening. -/ | v
  /-- The commitment of the last opening. -/ | finalCom
  /-- The first point of the pairing. -/ | pairingLhs
  /-- The second point of the pairing. -/ | pairingRhs
  /-- Window: the rotation points. -/ | rotPoints
  /-- Window: the powers of `x1`. -/ | x1Powers
  /-- Window: the batched evaluations. -/ | qEvalSet
  /-- Where in calldata the evaluations at `x3` start. -/ | qEvalCptr
  deriving DecidableEq, Repr

namespace OpeningWord

/-- **The table**: each word's Solidity constant and its position in words after `THETA_MPTR`
    (`ThetaSlot`, `layout/mod.rs:489-544`; the windows, `theta_window`, `:575-588`). -/
def entry : OpeningWord → String × Nat
  | x => ("X_MPTR", 5)
  | x1 => ("X1_MPTR", 6)
  | x2 => ("X2_MPTR", 7)
  | x3 => ("X3_MPTR", 8)
  | x4 => ("X4_MPTR", 9)
  | fCom => ("F_COM_MPTR", 10)
  | pi => ("PI_MPTR", 14)
  | quotientEval => ("QUOTIENT_EVAL_MPTR", 32)
  | quotient => ("QUOTIENT_MPTR", 33)
  | fEval => ("F_EVAL_MPTR", 38)
  | v => ("V_MPTR", 39)
  | finalCom => ("FINAL_COM_MPTR", 40)
  | pairingLhs => ("PAIRING_LHS_MPTR", 44)
  | pairingRhs => ("PAIRING_RHS_MPTR", 48)
  | rotPoints => ("ROT_POINTS_MPTR", 52)
  | x1Powers => ("X1_POWERS_MPTR", 80)
  | qEvalSet => ("Q_EVAL_SET_MPTR", 145)
  | qEvalCptr => ("Q_EVAL_CPTR_MPTR", 201)

end OpeningWord

/-- `mcopy(dst, src, 0x80)`: one point, from `src` (slot `s`) to `dst` (slots `r[i …]`). -/
def copyPt (dst : PExpr) (r : RegionName) (i : Nat) (src : PExpr) (s : RegionName × Nat) : PCode :=
  .copyM dst r i src s.1 s.2 4 .hexMin

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- The address of a named word. -/
def at' (w : OpeningWord) : Nat := S.thetaMptr + 32 * w.entry.2

/-- The index of a named word in the region `data`. -/
def ix (w : OpeningWord) : Nat := dataIx S.challengeMptr (S.at' w)

/-- The name of a named word, as an address expression. -/
def adr (w : OpeningWord) : PExpr := pn w.entry.1 (S.at' w)

/-- `mload(NAME)`: a read of a named word. -/
def ld (w : OpeningWord) : PExpr := .load (S.adr w) "data" (S.ix w)

/-- `add(NAME, 32 i)`: the address of word `i` of a window, `i = 0` included. Rust writes these
    offsets with `{:#x}`. -/
def winA (w : OpeningWord) (i : Nat) : PExpr := padd (S.adr w) (pm (32 * i))

/-- `mload(add(NAME, 32 i))`: a read of word `i` of a window. -/
def winLd (w : OpeningWord) (i : Nat) : PExpr := .load (S.winA w i) "data" (S.ix w + i)

/-- `mstore(add(NAME, 32 i), e)`: word `i` of a window gets `e`. -/
def winSt (w : OpeningWord) (i : Nat) (e : PExpr) : PCode :=
  .store (S.winA w i) "data" (S.ix w + i) e

/-- The address of word `i` of the key's header (`VkHeaderSlot`, `layout/mod.rs:218-249`), under
    its Solidity constant `name`. -/
def keyAdr (name : String) (i : Nat) : PExpr := pn name (S.vkMptr + 32 * i)

/-- The region and word of an address that is a commitment: the key's payload below
    `CHALLENGE_MPTR`, `data` above. -/
def slot (a : Nat) : RegionName × Nat :=
  if a < S.challengeMptr then ("vk", (a - S.vkMptr) / 32) else ("data", dataIx S.challengeMptr a)

/-! ### Evaluations -/

/-- The address of an evaluation. -/
def evalAt : EvalRef → Nat
  | .proof a => a
  | .linearization => S.at' .quotientEval

/-- The address of an evaluation as printed (`Ptr`'s `Display`, `encoding/mod.rs:634-649`): a number
    in the `hex` format, or a name. -/
def evalAdr : EvalRef → PExpr
  | .proof a => ph a
  | .linearization => S.adr .quotientEval

/-- `mload(…)`: an evaluation. -/
def evalLd (e : EvalRef) : PExpr := .load (S.evalAdr e) "data" (dataIx S.challengeMptr (S.evalAt e))

/-- **The addresses the loop of a set reads**, in order. -/
def tab (P : OpeningSet) : List Nat := P.refs.map S.evalAt

/-- **The fixed tables of the section** (`Midfall.Ir.Layout.tabs`): one per set printed with a loop,
    named by the set's position. -/
def tabs : List (RegionName × List Nat) :=
  S.sets.zipIdx.filterMap fun (P, s) => if P.rolled then some (evalTab s, S.tab P) else none

/-! ### Derived quantities -/

/-- `r` put into an increasing list without repetition. -/
def insertRot (r : Int) : List Int → List Int
  | [] => [r]
  | q :: qs => if r < q then r :: q :: qs else if r = q then q :: qs else q :: insertRot r qs

/-- **The distinct rotations, in increasing order** (`distinct_rotations`, `mod.rs:840-843`). The
    point of the `k`-th is word `k` of `ROT_POINTS_MPTR`. -/
def distinctRots : List Int := (S.sets.flatMap OpeningSet.rots).foldr insertRot []

/-- The position of a rotation among the distinct ones, if it is there (`store_rot`,
    `mod.rs:874-881`). -/
def rotIx (r : Int) : Option Nat := S.distinctRots.idxOf? r

/-- The number of powers of `x1`, `x1^0` included: the size of the largest set (`nb_x1_powers`,
    `mod.rs:836`). -/
def x1Count : Nat := (S.sets.map fun P => P.coms.length).foldl max 0

/-- The number of batched evaluations of the sets before set `s`: where its own start
    (`set_eval_offset_words`, `mod.rs:1050-1051`). -/
def evalOff (s : Nat) : Nat := ((S.sets.take s).map fun P => P.rots.length).sum

/-- The number of terms the linearized commitment stands for (`linearization_term_count`,
    `mod.rs:631-641`): the quotient's limbs and the simple selectors. -/
def linTerms : Nat := S.numQuotients + S.selectorComs.length

/-- The number of terms of a commitment in the multi-scalar multiplication (`mod.rs:689-700`). -/
def comTerms : ComRef → Nat
  | .point _ => 1
  | .identity => 0
  | .linearization => S.linTerms

/-- **The commitments with their set and their position in it**, in the order of the multi-scalar
    multiplication (the two loops at `mod.rs:1604-1605`). -/
def entries : List (Nat × Nat × ComRef) :=
  S.sets.zipIdx.flatMap fun (P, s) => P.coms.zipIdx.map fun (c, i) => (s, i, c.com)

/-- **The number of terms of the last multi-scalar multiplication** (`final_msm_shape`,
    `mod.rs:681-704`): every commitment's, and one for the commitment to `f`. -/
def msmTerms : Nat := (S.entries.map fun e => S.comTerms e.2.2).sum + 1

/-- **Where the section's scratch starts**: the word after the selector buckets. The tables of the
    loops and, later, the frame of the multi-scalar multiplication both start there
    (`pcs_q_eval_source_table_mptr`, `pcs_final_msm_scratch_mptr`, `layout/memory.rs:797-820`). -/
def scratch : Nat := S.selMptr + 32 * S.selectorComs.length

/-- **The precondition of the builders**, as a test: there is a point set; every set has a rotation
    and a commitment; every commitment has one evaluation per rotation of its set (Rust aligns
    them, `mod.rs:357-369`); and the three windows are large enough (`ROT_POINTS_CAP_WORDS`,
    `X1_POWERS_CAP_WORDS`, `Q_EVAL_SET_CAP_WORDS`, `layout/mod.rs:564-568`; Rust checks them in
    `VerifierMemoryLayout::validate`). -/
def wf : Bool :=
  !S.sets.isEmpty && (S.sets.all fun P => !P.rots.isEmpty && !P.coms.isEmpty &&
    P.coms.all fun c => c.evals.length == P.rots.length) &&
  decide (S.distinctRots.length ≤ 28) && decide (S.x1Count ≤ 65) &&
  decide (S.evalOff S.sets.length ≤ 56)

end OpeningSchedule

end Midfall.Ir
