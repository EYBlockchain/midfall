import Midfall.Gen.Plan.Build
import Midfall.Proofs.Lists
import Midfall.Proofs.Quotient.Total

/-!
# Midfall.Proofs.Addresses: the addresses of a memory map, in order

## Purpose
The memory map gives each region a base address, the end of the region before it. `Coverage/` and
`Algebra/` both compute with these addresses. This file states them one after the other, as linear
equations that `omega` can use. Layer: all.

## Main definitions
* `MapBases q`: the bases of the regions from the challenges to the selector sums, each from the one
  before it.

## Main statements
* `mapBases`: **every memory map has its regions in this order.**
* `word_in`, `slot_in`, `evalPtr_in`, `evalPtr?_in`, `evalAt_in`: the addresses that a plan gives to
  the named words and the evaluations are words of the region `data` (`InMap`).
* `places_plan`: **so is every address that a gate of the quotient can read.**

## Proof strategy
By definition of the addresses; the last one is a sum of all commitments, in another order. The
region `data` is the challenges, 220 named words, the evaluations and the commitments, one after the
other; each address is the region's start plus 32 times a number, and `omega` compares the numbers.

`evalAt` gives the address after the last evaluation when a plan does not have the evaluation. That
word is still in `data` when the proof has a commitment, and it has one in every use: this is why
`evalAt_in` does not ask that the evaluation is there.

## Assumptions
None.

## Not covered
That memory ends below `2^32` (`Coverage/Sections/Facts.lean`).

## References
`Midfall/Gen/MemoryMap.lean`, `Midfall/Gen/Plan/Blocks.lean`; `InMap` and `Places` are in
`Midfall/Proofs/Quotient/Total.lean` and `Midfall/Proofs/Quotient/Gates.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient (InMap Places)

/-- **The addresses in order**: each base from the one before it. -/
structure MapBases (q : LayoutPlan) : Prop where
  /-- The named words. -/
  theta : q.thetaMptr = q.challengeMptr + 32 * q.userChallenges
  /-- The evaluations. -/
  evals : q.evalsMptr = q.thetaMptr + 32 * 220
  /-- The advice commitments. -/
  comms : q.commsBase = q.evalsMptr + 32 * q.numEvals
  /-- The multiplicities. -/
  lookupM : q.lookupMBase = q.commsBase + 128 * q.totalAdvices
  /-- The permutation products. -/
  permZ : q.permZBase = q.lookupMBase + 128 * q.lookupHelpers.length
  /-- The helpers. -/
  helper : q.lookupHelperBase = q.permZBase + 128 * q.numPermutationZs
  /-- The running sums. -/
  lookupZ : q.lookupZBase = q.lookupHelperBase + 128 * q.lookupHelpers.sum
  /-- The trash commitments. -/
  trash : q.trashcanBase = q.lookupZBase + 128 * q.lookupHelpers.length
  /-- The quotient's limbs. -/
  limb : q.quotientLimbBase = q.trashcanBase + 128 * q.numTrashcans
  /-- The selector sums. -/
  sel : q.selectorAccMptr = q.quotientLimbBase + 128 * q.numQuotients

/-- The addresses are as listed. -/
theorem mapBases (q : LayoutPlan) : MapBases q := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [LayoutPlan.selectorAccMptr, LayoutPlan.commitmentG1s, LayoutPlan.quotientLimbBase,
    LayoutPlan.trashcanBase, LayoutPlan.lookupZBase, LayoutPlan.lookupHelperBase,
    LayoutPlan.permZBase, LayoutPlan.lookupMBase, LayoutPlan.totalHelpers, LayoutPlan.numLookups,
    g1Bytes]
  omega

/-! ### The words of a plan -/

variable (p : Plan)

/-- **The region `data` of a plan**: the challenges, the 220 named words, the evaluations and the
    commitments of the proof, four words each. -/
theorem word_in {i : Nat} (h : i < p.layout.userChallenges + 220 + p.layout.numEvals +
    4 * p.layout.commitmentG1s) : InMap p.quotientMap (p.layout.challengeMptr + 32 * i) := by
  have e1 : p.quotientMap.dataBase = p.layout.challengeMptr := rfl
  have e2 : p.quotientMap.sel = p.layout.challengeMptr + 32 * p.layout.userChallenges +
    32 * 220 + 32 * p.layout.numEvals + 128 * p.layout.commitmentG1s := rfl
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The named words are in `data`. -/
theorem slot_in (s : ThetaSlot) : InMap p.quotientMap (p.layout.slot s) := by
  have h : s.word < 220 := by cases s <;> decide
  have := word_in p (i := p.layout.userChallenges + s.word) (by omega)
  rwa [Nat.mul_add, ← Nat.add_assoc] at this

/-- Evaluation `i` is in `data`; so is the word after the last one, when the proof has a
    commitment. -/
theorem evalPtr_in {i : Nat} (h : i < p.layout.numEvals + 4 * p.layout.commitmentG1s) :
    InMap p.quotientMap (p.evalPtr i) := by
  have := word_in p (i := p.layout.userChallenges + 220 + i) (by omega)
  rwa [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc] at this

/-- **An evaluation that the proof has is in `data`.** -/
theorem evalPtr?_in {s : CommitSlot} {rot : Int} {a : Nat} (h : p.evalPtr? s rot = some a) :
    InMap p.quotientMap a := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 : i < p.layout.numEvals := idxOf?_lt hi
  exact evalPtr_in p (by omega)

/-- **The address of an evaluation is in `data`**, whether the proof has it or not, when the proof
    has a commitment. -/
theorem evalAt_in (h : 0 < p.layout.commitmentG1s) (s : CommitSlot) (rot : Int) :
    InMap p.quotientMap (p.evalAt s rot) := by
  have h1 : p.protocol.evals.idxOf (s, rot) ≤ p.layout.numEvals := List.findIdx_le_length
  exact evalPtr_in p (by omega)

/-- **Every address that a gate can read is in `data`.** -/
theorem places_plan : Places p.qWords.toQLayout (InMap p.quotientMap) := by
  refine ⟨fun c r a h => evalPtr?_in p h, fun c r a h => evalPtr?_in p h,
    fun c r a h => evalPtr?_in p h, fun j a h => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 : i < p.layout.userChallenges := idxOf?_lt hi
  exact word_in p (by omega)

end Midfall.Proofs
