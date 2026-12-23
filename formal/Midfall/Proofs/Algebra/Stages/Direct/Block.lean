import Midfall.Proofs.Algebra.Stages.Direct.Linked
import Midfall.Proofs.Algebra.Stages.Direct.Section
import Midfall.Proofs.Algebra.Stages.Quotient.Weighted

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Block: the direct quotient computes `quotientT`

## Purpose
The chain of sections expects of the quotient's block that it computes `quotientT`, the typed value
of minus the batched identities and of the buckets. This file proves it for the direct quotient, in
the words in which `quotient_refines` proves it for the interpreter. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `direct_sem`: the block, for given inputs.
* `direct_refines`: **the direct quotient's block computes `quotientT`** and changes only the slots
  `quotW`.

## Proof strategy
`section_sem` gives the batched sums of the program's identities. The gates' identities are those of
the typed stage (`gates_vals`); the others are the lists that `families_fold` gives; and the program
has one bucket for each simple selector.

## Assumptions
None beyond the hypotheses: a planned key, the steps of the planner, `traceMptr < 2^32`, and the
functions of the section in the table of functions.

## Not covered
That the check accepts the block (coverage).

## References
`Midfall/Gen/Plan/Direct/Section.lean`; `Stages/Quotient/Block.lean` (`quotient_refines`); PLAN §3,
decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (ExecEnv)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Ir
open Midfall.Gen (Plan DirectPlan)
open Midfall.Gen.Quotient (Target selectorCols)
open Midfall.Proofs Midfall.Proofs.Algebra Midfall.Proofs.Quotient

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {d : DirectPlan}
  {vk : VerifyingKey (Fr r) G} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- **The direct quotient's block, for given inputs** `rd` and `lg`: see `direct_refines`. -/
theorem direct_sem (S : QCommon p vk d.perm d.lookups d.trash) (hd : DirectOf p d)
    (htop : p.layout.traceMptr < 2 ^ 32) (hF : InTable C.F (blockOf p d).section.fns) {V : Vars}
    {σ : Store} (hr : look V "r" = some rW) (hi : QuotIn p (rd, lg) σ) :
    ∃ σ', semL C env ω [(blockOf p d).section.code.toACode] V σ = .next V σ' ∧
      RepQuot p (quotientT p vk frDelta rd lg) σ' ∧ ∀ k, ¬ quotW p k → σ' k = σ k := by
  -- Strategy: `section_sem` with the lists of `families_fold`.
  obtain ⟨fs, h1, h2, h3, h4⟩ := families_fold (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg)
    hd.plan S fun f hf => hF f (Direct.mem_fns_helpers hf)
  obtain ⟨hc, -⟩ := direct_counts hd.plan S
  have hfam : ∀ f ∈ fs, C.F.lookup f.1.name = some f.1.sig.2 := fun f hf =>
    hF _ (Direct.mem_fns_fams (h1 ▸ List.mem_map_of_mem hf))
  have hids : Direct.allVals (p.placed d) (Direct.readVal (p.placed d) σ) fs =
      identsT (idInOf p.protocol vk rd lg) vk.cs vk.csDegree frDelta := by
    rw [Direct.allVals, h2, show (p.placed d).P.gates = d.program.gates from rfl,
      Direct.gates_vals S hd.plan hi]
    rfl
  obtain ⟨σ', e, r1, r2, r3⟩ := Direct.section_sem (env := env) (ω := ω) (y := rd.y)
    (Direct.plan_linked hd htop hF) fs (In := QuotIn p (rd, lg))
    (quotIn_stable' p (rd, lg) famW_data) h4 hfam h3 hr (Direct.plan_reads hi) hi.y
    fun σ' h => quotIn_stable' p (rd, lg) (W := fun k => ∀ i, k ≠ .mem .data i)
      (fun i h => h i rfl) σ σ' (fun k hk => by
        obtain ⟨i, rfl⟩ := not_forall_not.1 hk
        exact h i) hi
  rw [hids] at r1 r2
  refine ⟨σ', ?_, ⟨r1, fun s hs => ?_⟩, r3⟩
  · rw [semL_single, ← e, h1]; rfl
  · obtain ⟨I, z, hp⟩ := S.plan
    have hcols : (selectorCols vk.cs).length = p.protocol.selectors.length := by
      rw [plan_selectors hp, ← plan_input hp, S.cs]
    have hs' : s < (selectorCols vk.cs).length := hcols ▸ hs
    rw [r2 s (show s < d.program.cols.length by rw [hc]; exact hs')]
    simp [quotientT, quotOf, hs']

/-- **The direct quotient computes `quotientT`.**

    In words: let `p` be a plan of the planner for the constraint system of the key `vk`, `d` the
    steps of the direct quotient's planner for it, and let memory end below `2^32`. Let the
    functions of the direct quotient be in the table of functions. Then from every state in which
    `success` is 1, `r` is the modulus and the block's inputs are in memory (`QuotIn`), the block
    ends normally with the same variables; `QUOTIENT_EVAL_MPTR` and the buckets hold the two
    components of `quotientT` (`RepQuot`); and only the slots `quotW` have changed.

    It never rejects, whatever the evaluations and challenges are. No exclusion enters. What it does
    not say: that the bytecode does what the annotated code says; that is the lowering theorem. -/
theorem direct_refines (S : QCommon p vk d.perm d.lookups d.trash) (hd : DirectOf p d)
    (htop : p.layout.traceMptr < 2 ^ 32) (hF : InTable C.F (blockOf p d).section.fns) :
    RefinesIn (quotW p) (QuotIn p) (RepQuot p) (fun a => some (quotientT p vk frDelta a.1 a.2))
      (semL C env ω [(blockOf p d).section.code.toACode]) :=
  fun _ _ _ hV hi => RunsTo.same (direct_sem S hd htop hF hV.2 hi)

end

end Midfall.Proofs.Algebra.Stages
