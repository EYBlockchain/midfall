import Midfall.Proofs.Addresses
import Midfall.Proofs.Algebra.Stages.QuotientRel
import Midfall.Proofs.Planned
import Midfall.Proofs.Quotient.Total

/-!
# Midfall.Proofs.Algebra.Stages.QuotientCommon: what both quotients take from the planner

## Purpose
The identities can be evaluated in two ways: by the interpreter's block and by the direct quotient.
Both planners take the same constraint system and the same addresses; both lower the gates'
polynomials and make the same plans for the permutation argument, the lookups and the trash
arguments. The values of the identities, and every fact about these three families, depend on this
common part only. This file names it, so that these facts are stated once. Layer: algebra
(SPEC §10).

## Main definitions
* `QCommon`: **a planned key, with the plans of the three families.** The hypothesis of every
  theorem on the values of the identities and on the families' code.
* `DataAt`: the region `data` of an interpreter's memory is the one of the memory map.
* `mapCfg`: an interpreter's memory for which this holds by definition. The theorems on lowered
  expressions speak of addresses through such a record; the direct quotient has no interpreter and
  takes this one.

## Main statements
* `InMap.inData`: a word of the region `data` of the map is one of the interpreter's.
* `mapCfg_dataAt`: `mapCfg` has the property.

## Proof strategy
Arithmetic on the addresses.

## Assumptions
None.

## Not covered
Where a `QCommon` comes from: `QPlanned.common` (`QuotientPlan.lean`) for the interpreter's block,
`QCommon.of_direct` (`Stages/Quotient/DirectPlan.lean`) for the direct quotient.

## References
`Midfall/Gen/Plan/Build.lean`; PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan permQueried)
open Midfall.Gen.Quotient
open Midfall.Proofs.Quotient

/-- **A planned key**: the plan `p`, the key `vk` whose constraint system was planned, and the plans
    of the permutation argument, of the lookups and of the trash arguments. The common hypothesis of
    the theorems on the families' code, for both quotients, and of the comparison with the
    Reference (`QComp`, `QuotientQueries.lean`).

    `queried` follows from `plan` and `cs` (`Checked.permutation`, `PlanError.permutationQuery`); it
    is a field because every theorem on the permutation uses it. Without it the Reference has no
    value for the permutation's identities, `quotientT` counts none, and the contract adds them. -/
structure QCommon {G : Type} (p : Plan) (vk : VerifyingKey (Fr r) G) (pp : PermPlan)
    (ls : List LookupPlan) (ts : List QTrash) : Prop where
  /-- The plan is the planner's. -/
  plan : ∃ I z, Plan.of I z = .ok p
  /-- The typed key has the planned constraint system. -/
  cs : p.input.vk.cs = vk.cs
  /-- And its degree. -/
  deg : p.input.vk.csDegree = vk.csDegree
  /-- Every column of the permutation has its query. -/
  queried : permQueried vk.cs = true
  /-- Every polynomial of every gate was lowered, and every gate has a target. -/
  gates : ∃ gs, Midfall.Gen.Quotient.gateIds vk.cs p.qWords.toQLayout = .ok gs
  /-- The permutation argument. -/
  perm : permPlan vk.cs vk.csDegree p.qWords = .ok pp
  /-- The lookups. -/
  lookups : lookupPlans vk.cs vk.csDegree p.qWords = .ok ls
  /-- The trash arguments. -/
  trash : trashTerms vk.cs p.qWords = .ok ts

/-! ### The region `data` -/

/-- **The region `data` of the interpreter's memory `cfg`**, for a program of `len` bytes, is the
    one of the plan's memory map. -/
structure DataAt (p : Plan) (cfg : QCfg) (len : Nat) : Prop where
  /-- It starts there. -/
  base : cfg.dataAddr len = p.quotientMap.dataBase
  /-- And it ends where the buckets start. -/
  sel : cfg.selAddr len = p.quotientMap.sel

/-- **An address of the map's region `data` is one of the interpreter's.** -/
theorem InMap.inData {p : Plan} {cfg : QCfg} {len : Nat} (H : DataAt p cfg len) {a : Nat}
    (h : InMap p.quotientMap a) : InData cfg len a := by
  have hs := H.sel
  obtain ⟨q1, q2, q3⟩ := h
  refine ⟨by rw [H.base]; exact q1, by rw [H.base]; exact q3, ?_⟩
  rw [QCfg.selAddr, H.base] at hs
  rw [H.base]
  omega

/-- **An interpreter's memory without a program**, whose region `data` is the one of the memory map:
    for the theorems on lowered expressions where there is no interpreter. -/
def mapCfg (p : Plan) : QCfg where
  base := p.quotientMap.dataBase
  pre := []
  chead := 0
  ndata := (p.quotientMap.sel - p.quotientMap.dataBase) / 32
  yIdx := 0
  nsel := 0
  ngap := 0
  npow := 0
  nstack := 0
  tail := #[]
  nident := 0

/-- Its region `data` is the map's. -/
theorem mapCfg_dataAt (p : Plan) : DataAt p (mapCfg p) 0 := by
  have h1 : (mapCfg p).dataAddr 0 = p.quotientMap.dataBase := by
    simp [QCfg.dataAddr, QCfg.nrom, mapCfg]
  refine ⟨h1, ?_⟩
  have h5 : p.quotientMap.sel = p.quotientMap.dataBase +
    32 * p.protocol.challengePhases.flatten.length + 32 * Gen.Window.evals.word +
    32 * p.protocol.evals.length + Gen.g1Bytes * p.addresses.commitmentG1s := rfl
  have h6 : Gen.g1Bytes = 128 := rfl
  rw [h6] at h5
  rw [QCfg.selAddr, h1]
  change p.quotientMap.dataBase +
    32 * ((p.quotientMap.sel - p.quotientMap.dataBase) / 32) = p.quotientMap.sel
  omega

end Midfall.Proofs.Algebra.Stages
