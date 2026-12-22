import Midfall.Gen.Generator
import Midfall.Proofs.Algebra.Stages.EarlyCode
import Midfall.Proofs.Algebra.Stages.QuotientPlan
import Midfall.Proofs.Coverage.Sections.OfBuild
import Midfall.Proofs.Lowering.Assemble
import Midfall.Spec.Input

/-!
# Midfall.Proofs.Algebra.Stages.Glue.OfGen: from the generator's success to a plan

## Purpose
The algebra proof is about a plan and about the contract that was assembled from it. The final
theorem is about the generator, `Midfall.gen`. This file joins the two: if the generator returns
artifacts, then they are the assembly of a plan, and all parts of that plan are known. Layer:
algebra (SPEC §10).

## Main definitions
* `Generated`: what the generator's success gives: the assembled contract, the steps of the
  quotient's planner, and no scalar for a fixed base of the accumulator.
* `PartsFacts`: what the success of its general part (`assembleParts`) says, for any parts.
* `StageFacts`: what the success of the last stage (`assemble`) says about its result, for any
  three records.
* `Built`: `Generated`, with the planner's own steps, and with the link between the steps of the
  quotient's planner and the code in the key's payload.

## Main statements
* `stageFacts_of_assemble`: the last stage's result is made of its records and of nothing else.
* `built_of_gen`: from `gen H I = .ok A` to `Built`.
* `assembled_of_gen`: **from `gen H I = .ok A` to `Generated`.**
* `pointSetsFixed_mapG`: the key's condition on the point sets does not look at the commitments.
* `pointSetsFixed_of_plan`: **the planner's keys have a fixed number of point sets.**

## Proof strategy
`assembled_of_gen`: `gen_ok` cuts the generator into its planner and its last stage. `build_inv`
(coverage) has the planner's steps. The last stage is a chain of tests and ends with one record: the
tests are taken off one by one, and the record is read. What is left is that the regions of the
assembler's table are those that `Assembled` names, which is a computation, and that the first byte
of the key contract is `0xfe`, which is its definition.

`pointSetsFixed_of_plan`: the planner refuses a key whose number of point sets depends on the
challenge (`PlanError.pointSetsFixed`). It tests the raw key; the typed key is the same key with
other commitments, and the test looks only at how many there are.

## Assumptions
None: `H` is any hash function.

## Not covered
The other facts about a successful run (sizes, helpers, the well-formed program): `Glue/Facts.lean`.

## References
`Midfall/Gen/Generator.lean` (`gen_ok`), `Midfall/Gen/Assemble.lean` (`assemble`),
`Midfall/Gen/Plan/Opening.lean` (`openingSets`); docs/STAGES.md §7.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Region toACodeL)
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientBlock MainPlan ShellPlan KeyPlan
  partsCode partsFns)

/-! ### What the last stage returns -/

/-- **What the general part of the last stage says about its result `A`**, for the parts `p` that it
    was given. Every field is read off the definition of `assembleParts`. -/
structure PartsFacts (p : Midfall.Gen.Parts) (A : Artifacts) : Prop where
  /-- The first assembly block. -/
  headCode : A.headCode = p.headCode
  /-- The main block is the code of its parts. -/
  code : A.code = partsCode p.main
  /-- Its table of functions has the helpers of the same parts. -/
  fns : A.ctx.F = partsFns p.main
  /-- A region is the one that the table has under that name; no such name, the empty region. -/
  region : ∀ n, A.ctx.L.region n = (p.table.lookup n).getD ⟨0, 0⟩
  /-- The read-only region is called `vk`, and it holds the payload. -/
  rom : A.ctx.L.rom = some ⟨"vk", "vk", p.payload⟩
  /-- The payload. -/
  payload : A.payload = p.payload.toList

/-- **The general part returns its parts and nothing else.** Hypothesis `h`: it succeeded.

    Strategy: take its conditions off in their order; the last line is the record it returns. -/
theorem partsFacts_of_assembleParts {mode : LayoutMode} {p : Midfall.Gen.Parts} {A : Artifacts}
    (h : Midfall.Gen.assembleParts mode p = .ok A) : PartsFacts p A := by
  unfold Midfall.Gen.assembleParts at h
  split at h
  swap
  · cases h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.need_ok h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.need_ok h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.need_ok h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.needAccepted_ok h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.need_ok h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.need_ok h
  obtain ⟨-, h⟩ := Midfall.Proofs.Lowering.needAccepted_ok h
  cases h
  exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- **What the last stage says about its result `A`**, for the records `M` (the main block), `S`
    (the text around it) and `K` (the key contract). Every field is read off the definition of the
    stage. -/
structure StageFacts (M : MainPlan) (S : ShellPlan) (K : KeyPlan) (A : Artifacts) : Prop where
  /-- The first assembly block is the guard on the calldata's length, built from the shell's
      record. -/
  headCode : A.headCode = toACodeL (Midfall.Ir.abiGuardPC S.layout.numInstanceCptr)
  /-- The main block is the code of the main record's parts. -/
  code : A.code = partsCode M.parts
  /-- Its table of functions has the helpers of the same parts. -/
  fns : A.ctx.F = partsFns M.parts
  /-- A region of the memory is the one that the assembler's table has under that name. -/
  region : ∀ n, A.ctx.L.region n = (S.layout.mainMap.table.lookup n).getD ⟨0, 0⟩
  /-- The read-only region is called `vk`, and it holds the payload. -/
  rom : A.ctx.L.rom = some ⟨"vk", "vk", A.payload.toArray⟩
  /-- The payload is the key contract's code after its first byte. -/
  payload : A.payload = K.runtime.tail

/-- **The last stage's result is made of its records.**

    In words: if `assemble` returns `A` for some records, then all fields of `StageFacts` hold. The
    records are arbitrary: how they were computed does not matter here.

    Strategy: the stage tests the records, then runs its general part on the parts made from them
    (`stageParts`). No test is used, only what the stage returns. -/
theorem stageFacts_of_assemble {I : GenInput} {M : MainPlan} {S : ShellPlan} {K : KeyPlan}
    {A : Artifacts} (h : Midfall.Gen.assemble I M S K = .ok A) : StageFacts M S K A := by
  unfold Midfall.Gen.assemble at h
  cases hr : Midfall.Gen.recordsAgree I.render.layout M S K
      (Midfall.Gen.shellLines S (Midfall.Gen.partsCst M.parts)) with
  | error e => simp only [hr] at h; cases h
  | ok u =>
    simp only [hr] at h
    have F := partsFacts_of_assembleParts (p := Midfall.Gen.stageParts M S K
      (Midfall.Gen.shellLines S (Midfall.Gen.partsCst M.parts))) h
    have hp : A.payload = K.runtime.tail := F.payload.trans List.drop_one
    refine ⟨F.headCode, F.code, F.fns, F.region, ?_, hp⟩
    rw [F.rom, F.payload]

/-! ### The regions of a plan's memory map -/

/-- **The three regions that `Assembled` names**, read off the assembler's table: the region of the
    key, the scratch of the batch inversion, and the word of the free-memory pointer. No condition
    on the sizes `p`. -/
theorem mainMap_regions (p : Midfall.Gen.LayoutPlan) :
    (p.mainMap.table.lookup "vk").getD ⟨0, 0⟩ = ⟨p.vkMptr, p.payloadWords⟩ ∧
    (p.mainMap.table.lookup "inv").getD ⟨0, 0⟩ =
      ⟨p.selectorAccMptr, (p.traceMptr - p.selectorAccMptr) / 32⟩ ∧
    (p.mainMap.table.lookup "fmp").getD ⟨0, 0⟩ = ⟨0x40, 1⟩ := by
  refine ⟨?_, rfl, rfl⟩
  show (⟨p.vkMptr, (p.challengeMptr - p.vkMptr) / 32⟩ : Region) = _
  have h : p.challengeMptr = p.vkMptr + 32 * p.payloadWords := rfl
  rw [show (p.challengeMptr - p.vkMptr) / 32 = p.payloadWords by omega]

/-! ### From the generator to a plan -/

/-- **What the generator's success gives the algebra proof**: a plan `p` of the input `I`, the
    quotient's part `Q` of the main block with the steps to it, and the artifacts `A` as their
    assembly. `z` are the sizes of the quotient's program, `c` its code in the key's payload,
    `codehash` the pinned hash as a number, `H` the hash function. -/
structure Generated (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (z : QuotientSizes)
    (p : Plan) (c : QuotientCode) (Q : QuotientBlock) (codehash : ℕ) : Prop where
  /-- The artifacts are the assembly of the plan's main block. -/
  assembled : Assembled H I z p c Q codehash A
  /-- The quotient's part is the planner's. -/
  quot : ∃ D : QSteps, QuotOf p Q D
  /-- No scalar of the accumulator is for a fixed base (`PlanError.accumulatorTail`). -/
  tail : p.accTail = 0

/-- **`Generated`, with what it leaves out**: the steps `D` of the quotient's planner by name, and
    the link between them and the code `c` in the payload. Nothing but `gen` gives this link: it is
    not in `Generated`, whose `D` and `c` are only tied by their sizes. -/
structure Built (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (z : QuotientSizes)
    (p : Plan) (c : QuotientCode) (Q : QuotientBlock) (codehash : ℕ) (D : QSteps) : Prop where
  /-- The artifacts are the assembly of the plan's main block. -/
  assembled : Assembled H I z p c Q codehash A
  /-- The quotient's part is the planner's, and `D` are the steps to it. -/
  quot : QuotOf p Q D
  /-- No scalar of the accumulator is for a fixed base. -/
  tail : p.accTail = 0
  /-- The code in the payload is that of the compiled program: its constants, its bytes and the hash
      of its certificate. -/
  payload : c = ⟨D.program.consts.map (·.toNat), ⟨D.program.bytes.toArray⟩, D.certHash⟩

/-- **From `gen` to the plan, with all steps.**

    In words: if the generator returns `A` for the hash `H` and the input `I`, there are a plan of
    `I`, its quotient's code and part of the main block, and the steps of the quotient's planner,
    such that `A` is their assembly. Used by `assembled_of_gen` and by `Generated.facts`
    (`Glue/Facts.lean`).

    Strategy: the planner's steps are `build_inv`, the quotient's are `exists_quotOf`; the last
    stage's result is `stageFacts_of_assemble`, for the records that the planner made. -/
theorem built_of_gen {H : Halo2.Hash} {I : GenInput} {A : Artifacts}
    (h : Midfall.gen H I = .ok A) : ∃ z p c Q codehash D, Built H I A z p c Q codehash D := by
  obtain ⟨R, hb, ha⟩ := gen_ok.mp h
  obtain ⟨p₀, q, b, B⟩ := Midfall.Proofs.Coverage.build_inv hb
  obtain ⟨D, hD, h1, h2⟩ := exists_quotOf B.compiled B.block
  have F := stageFacts_of_assemble ha
  rw [B.main, B.shell] at F
  obtain ⟨r1, r2, r3⟩ := mainMap_regions R.plan.layout
  refine ⟨R.plan.quotient, R.plan,
    ⟨q.program.consts.map (·.toNat), ⟨q.program.bytes.toArray⟩, q.certHash⟩, b,
    Midfall.Gen.codehashOf H R.key, D,
    { assembled :=
        { plan := B.plan_of
          key := ⟨_, R.key, B.key, F.payload⟩
          hash := ?_
          headCode := F.headCode
          code := F.code
          fns := F.fns
          vk := (F.region "vk").trans r1
          inv := (F.region "inv").trans r2
          fmp := fun _ => (F.region "fmp").trans r3
          rom := F.rom }
      quot := hD
      tail := B.tail
      payload := by rw [h1, h2] }⟩
  rw [F.payload]
  exact BitVec.ofNat_toNat 256 _ |>.trans (BitVec.setWidth_eq _)

/-- **From `gen` to the plan.**

    In words: if the generator succeeds, there are a plan, quotient sizes, the compiled quotient
    and its part of the main block such that the artifacts are their assembly. Hypothesis: `h`, the
    generator returned `A`. Used by `gen_algebraParts` (`Midfall/Proofs/Algebra/Main.lean`). -/
theorem assembled_of_gen {H : Halo2.Hash} {I : GenInput} {A : Artifacts}
    (h : Midfall.gen H I = .ok A) :
    ∃ z p c Q codehash, Generated H I A z p c Q codehash :=
  have ⟨z, p, c, Q, codehash, D, B⟩ := built_of_gen h
  ⟨z, p, c, Q, codehash, B.assembled, ⟨D, B.quot⟩, B.tail⟩

/-! ### The number of point sets is fixed -/

/-- **The condition on the point sets does not look at the commitments**: it holds for a key exactly
    when it holds for the key with every commitment passed through `f`.

    Strategy: the condition is about the key's queries, and of the commitments they have only the
    number of the permutation's. -/
theorem pointSetsFixed_mapG {G G' : Type} (vk : VerifyingKey (Fr r) G) (f : G → G')
    (F : Features) : PointSetsFixed (vk.mapG f) F ↔ PointSetsFixed vk F := by
  have hs : (vk.mapG f).permutation.commitments.size = vk.permutation.commitments.size :=
    Array.size_map ..
  have hq : Schedule.queryShape (vk.mapG f) F = Schedule.queryShape vk F := by
    unfold Schedule.queryShape
    rw [hs]
    rfl
  have ha : ∀ x, Schedule.pointSetsAt (vk.mapG f) F x = Schedule.pointSetsAt vk F x := by
    intro x
    unfold Schedule.pointSetsAt
    rw [hq]
    rfl
  unfold PointSetsFixed Schedule.pointSetCount
  rw [ha, ha]

/-- **The planner's check of the point sets, passed**: for the raw key of a planned input the number
    of point sets does not depend on the challenge. -/
theorem pointSetsFixed_of_plan {I : GenInput} {z : QuotientSizes} {p : Plan}
    (hp : Plan.of I z = .ok p) : PointSetsFixed I.vk (Features.of I.render) := by
  obtain ⟨P, S, -, hS, -⟩ := plan_eq hp
  obtain ⟨sets, -, hS⟩ := bind_ok hS
  by_contra hn
  simp only [hn, not_false_eq_true, ite_true] at hS
  cases hS

end Midfall.Proofs.Algebra.Stages
