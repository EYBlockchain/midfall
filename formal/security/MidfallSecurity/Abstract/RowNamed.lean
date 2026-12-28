import MidfallSecurity.Abstract.Run

/-!
# Rows M2 to M6 of T1: the record `algebraOf` holds the own split of the evaluations (layer A)

* What this file is: `algebraOf_named`: the evaluation arrays of the main package's
  `algebraOf` (the Reference's `AlgebraRead` made by name from typed reads, equal to the run's
  by `FirstHalf.algebra`) are the own split `Formulas.splitEvals` of the same evaluations.
* What it is for: the hypotheses of `identities_eq` (`Abstract/RowIdentities`), from the run.
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement`.
* Main declarations: `algebraOf_named`.
* How to read it: `algebraOf` names each evaluation by its position in the plan's list
  `(ProtocolPlan.ofKey vk F).evals` (`Reads.evalNamed`); the own split cuts the list by the
  counts of `evalReads`. Under `TraceKey` (plan of the key, no repeated evaluation,
  `CountsAgree`, instance queries at rotation 0) the two agree.
* What it does not do: anything about the transcript (the typed reads are given).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **In words.** For typed reads `rd` with as many evaluations as the plan names, the arrays of
    `algebraOf` are the own split of `rd.evals`: fixed values with the simple selectors back-filled
    by 1, the instance values (committed ones read, the public one `Σ inst_j·L_j(x)`), advice,
    sigma, permutation sets (`permSetsOf`), lookups and trash.
    **Hypotheses.** `hk` (Core's `KeyShape`), `hlen`.
    **Does not say** anything about `x`, the limbs or the challenges.
    **Proof.** `ProtocolPlan.ofKey` lists the evaluations in reading order (the order of
    `evalReads`); with `TraceKey.evals` (`Nodup`) the position of a name is its place in that
    order; `fixedEvalsOf` is the back-fill under `CountsAgree`; the public value uses
    `lIRange = lag` (as in `lagrangeTriple_eq`). -/
theorem algebraOf_named (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length) :
    let alg := algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd
    let e := Formulas.splitEvals vk F rd.evals
    alg.fixedEvals.toList = Formulas.fixedEvalsOf vk.cs e.fixedRead ∧
    (∃ ie : Array (Fr p), alg.instanceEvals = #[ie] ∧
      Formulas.instanceEvalsOf vk.cs vk.domain inst rd.x e.committed = some ie.toList) ∧
    alg.adviceEvals = #[e.advice.toArray] ∧
    alg.permutationsCommon.permutationEvals.toList = e.sigma ∧
    alg.permutationsEvaluated.map (·.sets) = #[(permSetsOf e.perm (permSets vk)).toArray] ∧
    alg.lookupsEvaluated.map (·.map (·.evaluated)) =
      #[(e.lookups.map fun ev => (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ :
        Logup.Evals (Fr p))).toArray] ∧
    alg.trashcansEvaluated.map (·.map (·.evaluated)) =
      #[(e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).toArray] := by
  sorry

end Midfall.Security.Abstract
