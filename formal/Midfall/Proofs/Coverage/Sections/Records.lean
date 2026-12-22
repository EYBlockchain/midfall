import Midfall.Proofs.Coverage.Sections.PlanOk
import Midfall.Proofs.Coverage.Sections.Main
import Midfall.Proofs.Coverage.Sections.Opening.OfPlan

/-!
# Midfall.Proofs.Coverage.Sections.Records: the planner's records pass the tests of the last stage

## Purpose
`assemble` first compares the records it is given (`recordsAgree`). For the records of a successful
`Plan.build` these tests hold. See `docs/COVERAGE.md` §4. Layer:
coverage (SPEC §3, §11), half C2.

## Main definitions
None.

## Main statements
All for the steps of a successful `Plan.build` (`BuildOf`).
* `BuildOf.modes`, `shell_ok`, `no_trace`, `map_ok`: the layout modes agree, the shell's values fit,
  no trace and no gas checkpoint, the regions of memory do not overlap (R1).
* `BuildOf.opening_wf`: the opening's schedule is well formed and fits its tables (R3), with no
  condition on the input. It is `Checked.opening_wf` for the final plan.
* `BuildOf.abi`, `numInstanceC`: the calldata positions are the canonical ones (R4), if the calldata
  is shorter than `2^64` bytes.
* `BuildOf.key_again`: the key contract passes `KeyPlan.of` again (R2).
* `BuildOf.records`: **the whole test**, if the calldata is short and the text can be read back.

For a plan of `Plan.of`:
* `plan_setsOf`: its point sets are the sets of rotations of the key's queries.

## Proof strategy
The records are closed forms of the plan, so R1 and R4 are computations. The plan made the key
contract with the test that R2 repeats. The final plan is a plan of the input (`BuildOf.plan_of`),
so R3 is the theorem of the section on the opening.

## Assumptions
None.

## Not covered
R6, the hypothesis `ht` of `BuildOf.records`: `Midfall.Proofs.Coverage.Text.textOk_build`. That
`Plan.build` succeeds: here its success is the hypothesis.

## References
`Midfall/Gen/Assemble.lean` (`recordsAgree`), `Midfall/Gen/Plan/Blocks.lean` (the records);
`docs/COVERAGE.md` §4.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule Midfall.Gen Midfall.Spec

/-! ### What a successful planner says -/

/-- **The point sets of a plan** are the sets of rotations of the key's queries. -/
theorem plan_setsOf {I : GenInput} {q : QuotientSizes} {p : Plan} (hp : Plan.of I q = .ok p) :
    SetsOf (openingQueries I) p.sets := by
  have h := checked_of_plan hp
  have hs := setsOf_groupSets h.queries_nodup
  rwa [← h.sets_eq, h.protocol] at hs

/-! ### The records of a successful `Plan.build` -/

section
variable {H : Hash} {I : GenInput} {R : Contracts} {p₀ : Plan} {c : QuotientCode}
  {Q : QuotientSection} (h : BuildOf H I R p₀ c Q)
include h

/-- **R3. The opening's schedule is well formed**: no set is empty, and the three tables have room.
    The planner refused the other keys. -/
theorem BuildOf.opening_wf : R.main.opening.wf = true := by
  have ho : R.main.opening = R.plan.opening := by rw [h.main]; rfl
  rw [ho]
  exact (checked_of_plan h.plan_of).opening_wf

/-- **R1. The records are for the layout of the input.** -/
theorem BuildOf.modes :
    R.main.mode = R.shell.layout.mode ∧ R.shell.layout.mode = I.render.layout := by
  rw [h.main, h.shell]
  exact ⟨rfl, by rw [← plan_input h.plan_of]; rfl⟩

/-- **R1. The shell's values fit**: its name is an identifier, and the two hashes are 256-bit
    words. The hash of a certificate is 0 with the direct quotient. -/
theorem BuildOf.shell_ok : R.shell.ok = true := by
  have hc : c.certHash < 2 ^ 256 := by
    cases h.quot with
    | vm _ hq _ =>
        obtain ⟨_, -, h1⟩ := bind_ok hq
        obtain ⟨ch, h2, h1⟩ := bind_ok h1
        obtain ⟨q', -, h1⟩ := bind_ok h1
        cases h1
        obtain ⟨bs, -, h2⟩ := bind_ok h2
        cases h2
        exact BitVec.isLt _
    | direct _ => exact Nat.two_pow_pos _
  rw [h.shell]
  have hn : solIdent "Halo2Verifier" = true := by decide
  have hk : codehashOf H R.key < 2 ^ 256 := BitVec.isLt _
  simp only [ShellPlan.ok, Plan.shell, hn, Bool.true_and, Option.all_some, Option.all_none,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨decide_eq_true hc, hk⟩

/-- **R1. No trace logs and no gas checkpoints.** -/
theorem BuildOf.no_trace : R.shell.trace = false ∧ R.shell.gasCheckpoints = false := by
  rw [h.shell]; exact ⟨rfl, rfl⟩

/-- **R4. The calldata positions are those of the canonical encoding**, if the calldata is shorter
    than `2^64` bytes (`Sized.calldata`). -/
theorem BuildOf.abi (hc : 0x84 + R.plan.layout.proofLen + 32 * R.plan.ni < 2 ^ 64) :
    R.main.key.AbiOk := by
  rw [h.main]; exact ⟨rfl, rfl, by
    show Gen.proofCptr + R.plan.layout.proofLen + 32 = 0x84 + R.plan.layout.proofLen
    simp only [Gen.proofCptr]; omega, hc⟩

/-- **R4. Both blocks read the number of public inputs at the same place.** -/
theorem BuildOf.numInstanceC : R.main.key.numInstanceC = R.shell.layout.numInstanceCptr := by
  rw [h.main, h.shell]; rfl

/-- The regions of memory do not overlap. -/
theorem BuildOf.map_ok : R.shell.layout.mainMap.ok = true := by
  rw [h.shell]; exact h.quot.map_ok

/-- **R2. The key contract passes its test a second time**: the plan made it with the same test,
    from the same words and sizes. The comments of the constants are not given the second time; the
    test does not look at them. -/
theorem BuildOf.key_again : ∃ k, KeyPlan.of R.key.name R.key.words R.key.quotientConsts
    R.key.quotientProgram R.key.fixedComms R.key.permutationComms = .ok k := by
  have hK := h.key
  generalize R.key = K at hK ⊢
  unfold Plan.keyPlan at hK
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hK
  split at hK
  · cases hK
  unfold KeyPlan.of at hK
  dsimp only at hK
  split at hK
  · cases hK
  next h1 =>
  split at hK
  · cases hK
  next h2 =>
  split at hK
  · cases hK
  next h3 =>
  cases hK
  exact ⟨_, (ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_right h3))⟩

/-- **The test of the records passes** for a built plan. Hypotheses:
    * `hc`: the calldata is shorter than `2^64` bytes (`Sized.calldata`).
    * `ht`: the two texts read back as their code (`Text.textOk_build`).
    * Used for the field `records` of `Built`. -/
theorem BuildOf.records (hc : 0x84 + R.plan.layout.proofLen + 32 * R.plan.ni < 2 ^ 64)
    (ht : textOk R.shell (partsCst R.main.parts) R.key = true) (lines : List SolLine) :
    recordsAgree I.render.layout R.main R.shell R.key lines = .ok () :=
  recordsAgree_ok h.modes h.shell_ok h.no_trace h.key_again h.map_ok h.opening_wf (h.abi hc)
    h.numInstanceC ht

end

end Midfall.Proofs.Coverage
