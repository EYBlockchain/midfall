import Midfall.Gen.Main
import Midfall.Proofs.Coverage.Seq

/-!
# Midfall.Proofs.Coverage.Sections.Cuts: the states between the sections of the main block

## Purpose
The main block is a sequence of sections (`Midfall.Gen.MainPlan.parts`). Coverage proves one
acceptance triple per section and composes them. This file fixes, once, the lower bound on the
check's state at every cut between two sections, so that the sections can be proved apart. The
bound has one shape with three parameters: the names in scope, whether the selector sums are
meaningful, and whether a failed call may be untested. Layer: coverage (SPEC §3, §11).

## Main definitions
* `noneD`: no slot is meaningful.
* `persD`: the slots that outlive a section: the key's payload and the region `data`, and the
  selector sums when asked.
* `baseNames`, `walkNames`, `allNames`: the names in scope at a cut.
* `cutS`: **the lower bound at a cut.**

## Main statements
None here. `Midfall.Proofs.Coverage.Sections.Slots` reads `persD` and shows that a write keeps it.

## Proof strategy
Not applicable. Why this shape is enough: when the main block starts, every slot is meaningful but
those of the key and of the fixed tables, so a section can only lose slots, by a write to a region
that overlaps another one. Regions that overlap are scratch, and every section writes its scratch
before it reads it. What a section reads of the sections before it is in the payload, in `data`,
or, for the opening, in the selector sums. `test/corpus/Cuts.lean` runs every section of every
recorded circuit from this bound, in both layouts.

## Assumptions
None.

## Not covered
The state when the block starts and the state before the key is loaded are not of this shape (the
payload is not meaningful yet): they are the exact states, `entryS` and `preKeyS`
(`Midfall.Proofs.Coverage.Sections.Main`).

## References
`docs/COVERAGE.md` §2; `Midfall/Ir/Blocks/Regions.lean` (the regions);
`Midfall/Ir/Blocks/Transcript/Segment.lean` (where the walks are declared).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen

/-- **No slot is meaningful**: all memory counts as written with nothing the store knows. The
    bottom of the order on slot sets, for slots below `2^256`. -/
def noneD : DSet := ⟨[⟨0, 2 ^ 256, none⟩]⟩

/-- **The slots that outlive a section**: every word of the key's payload (`vk`) and of `data`,
    and with `sel` every selector sum. Nothing else: in particular no scratch. -/
def persD (L : Layout) (sel : Bool) : DSet :=
  let D := (noneD.write L .vk 0 (L.region .vk).words).write L .data 0 (L.region .data).words
  if sel then D.write L .sel 0 (L.region .sel).words else D

/-- The names in scope from `rAndSuccessPC` on: the two it declares and the shell's two. -/
def baseNames : List String := ["success", "r", "vk", "shell_selector"]

/-- **The names the transcript section declares**, innermost first: the cursors over the kinds of
    commitments that the circuit has, the cursor over the proof, and the transcript's write
    cursor (`Midfall.Ir.transcriptPC`). `nL`, `nP`, `nT` are the numbers of lookups, of
    permutation products and of trash arguments. -/
def walkNames (nL nP nT : Nat) : List String :=
  ["quotient_walk"] ++ (if nT = 0 then [] else ["trashcan_walk"]) ++
  (if nL = 0 then [] else ["lookup_z_walk", "lookup_helper_walk"]) ++
  (if nP = 0 then [] else ["perm_z_walk"]) ++ (if nL = 0 then [] else ["lookup_m_walk"]) ++
  ["advice_walk", "proof_cptr", "buf_len"]

/-- Every name that can be in scope at a cut. A section's own names are fresh when they are not in
    this list (`mem_allNames`). -/
def allNames : List String :=
  ["quotient_walk", "trashcan_walk", "lookup_z_walk", "lookup_helper_walk", "perm_z_walk",
   "lookup_m_walk", "advice_walk", "proof_cptr", "buf_len"] ++ baseNames

/-- **The lower bound at a cut**: the names `ns`; of the known values only `r`, the scalar field's
    modulus; the slots `persD`; and on the flag side either "no failed call is untested" (`clean`)
    or "`success` is 0 if a call has failed". -/
def cutS (L : Layout) (ns : List String) (sel clean : Bool) : SState :=
  { ns := ns, K := [("r", BitVec.ofNat 256 frMod)], D := persD L sel, clean := clean,
    flags := if clean then [] else ["success"] }

/-- The names in scope after the transcript section of the plan `T`. -/
def tNames (T : TranscriptPlan) : List String :=
  walkNames T.numLookups T.numPermutationZs T.numTrashcans ++ baseNames

/-- Every name in scope at a cut is in the fixed list. -/
theorem mem_allNames {nL nP nT : Nat} {x : String} (h : x ∈ walkNames nL nP nT ++ baseNames) :
    x ∈ allNames := by
  simp only [walkNames, baseNames, allNames, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h ⊢
  by_cases h1 : nL = 0 <;> by_cases h2 : nP = 0 <;> by_cases h3 : nT = 0 <;>
    simp only [h1, h2, h3, ite_true, ite_false, List.not_mem_nil, List.mem_cons,
      or_false] at h <;> tauto

end Midfall.Proofs.Coverage
