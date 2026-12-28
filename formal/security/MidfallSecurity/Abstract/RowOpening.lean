import MidfallSecurity.Abstract.OpeningWalk

/-!
# Rows M9a to M9d of T1: the multi-open (layer A)

* What this file is: `opening_rows`: the three phases of `multi_prepare` group the claims into
  point sets that `x3` avoids, compute `f(x3)` by the interpolation formula, and the final
  commitment and value by the batching weights.
* What it is for: fields `grouped`, `x3Fresh`, `fEval`, `finalCom`, `v` of `Abs.AcceptsZS`.
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement`.
* Main declarations: `opening_rows`.
* How to read it: the point sets are existential; they are the run's `pointSets` with, per set,
  its claims in the order `buildQ` batches them.
* What it does not do: say which challenges these are (`challenge_eq_open`).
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

/-- **M9a to M9d. In words.** If the three phases of `multi_prepare` succeed on the queries
    `qs` (no dummy queries), there are point sets, each a list of points and of claims
    (commitment, evaluations), such that every claim's point is in a set, `x3` is no point of a
    set, `f(x3)` is `Σ_i x2^i·(u_i − r_i(x3))/Π_{s∈S_i}(x3 − s)` for some polynomials `r_i`, and
    the final commitment and value are the batches by the weights of `x1` and `x4`.
    **Hypotheses.** `hE` (no dummy queries); the three runs.
    **Does not say** that the `r_i` interpolate (true, not needed by `Abs.AcceptsZS`).
    **Proof.** `constructIntermediateSets` (every query point is in `points`, each set is a
    list of them); `buildQ` (the batch by `x1` per set); `MultiPrepare.fEval` (the fold over the
    reversed sets is the sum; its `invert` fails on `x3 = s`, so it did not); `finalCom`,
    `vCalc` (the weights of `x4`, plain or truncated). Compare `groups_ok`, `buildQ_ok`,
    `fEval_sem`, `vCalc_ok`, `finalCom_ok` (`Stages/OpeningRef*`, at `Fr r`). -/
theorem opening_rows (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (hE : EnvOk E F)
    (qs : Array (VerifierQuery (Fr p) G₁)) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (t₁ t₂ t₃ t₄ : Transcript)
    (hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ = .ok (a, t₂))
    (hB : (phaseB E.g1 E.field F a).run t₂ = .ok (b, t₃))
    (hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run t₃ = .ok (c, t₄)) :
    ∃ sets : List (List (Fr p) × List (G₁ × List (Fr p))),
      (∀ q ∈ Abs.claimsOf qs, ∃ S ∈ sets, q.1 ∈ S.1) ∧
      (∀ S ∈ sets, ∀ s ∈ S.1, b.x3 ≠ s) ∧
      (∃ rs : List (Polynomial (Fr p)), rs.length = sets.length ∧
        b.fEval = ((List.range sets.length).map fun i =>
          a.x2 ^ i * (b.qEvalsOnX3.getD i 0 - (rs.getD i 0).eval b.x3) /
            (((sets.getD i ([], [])).1.map fun s => b.x3 - s).prod)).sum) ∧
      c.finalCom.eval = msm (weights E F c.x4 (sets.length + 1))
        ((sets.map fun S => msm (weights E F a.x1 S.2.length) (S.2.map (·.1))) ++ [b.fCom]) ∧
      c.v = ((weights E F c.x4 (sets.length + 1)).zip (b.qEvalsOnX3 ++ [b.fEval])).foldl
        (fun acc e => acc + e.1 * e.2) 0 := by
  classical
  -- Cut the three runs into the steps they run (`OpeningWalk`).
  rw [hE.dummy] at hA
  obtain ⟨cm, ps, h1, h2⟩ := phaseA_parts E.g1 E.field F qs a t₁ t₂ hA
  obtain ⟨hus, hfe⟩ := phaseB_parts E.g1 E.field F a b t₂ t₃ hB
  obtain ⟨hfc, hv⟩ := phaseC_parts E.g1 E.field F a b c t₃ t₄ hC
  obtain ⟨hqc, hps', hcov, hwf⟩ := buildQ_walk F E.field a.x1 cm ps _ _ _ h2
  have hqe : a.qEvalSets.size = ps.size := Schedule.buildQ_size h2
  have hgr := (Opening.grouping_sound qs cm ps h1).2
  obtain ⟨hfresh, hfeq⟩ := Opening.fEval_sound a.pointSets a.qEvalSets b.qEvalsOnX3 a.x2 b.x3
    b.fEval (by omega) (by omega) hfe
  -- The commitment values of each set: the values `buildQ_walk` gives the batch of the set.
  have hgs : ∀ i, ∃ gs : List G₁, i < a.qComs.size →
      (a.qComs.getD i MSMKZG.init).eval =
        msm ((List.range gs.length).map (Opening.weight F E.field a.x1)) gs := by
    intro i
    by_cases hi : i < a.qComs.size
    · obtain ⟨-, gs, e⟩ := hwf (a.qComs.getD i MSMKZG.init) (by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
        exact Array.getElem_mem_toList hi)
      exact ⟨gs, fun _ => e⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose gs hgs using hgs
  set n := ps.size with hn
  let mk : ℕ → List (Fr p) × List (G₁ × List (Fr p)) := fun i =>
    ((a.pointSets.getD i #[]).toList, (gs i).map fun g => (g, []))
  have hmem : ∀ S ∈ (List.range n).map mk, ∃ i < n, S = mk i := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hS
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  have hget : ∀ i < n, ((List.range n).map mk).getD i ([], []) = mk i := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨(List.range n).map mk, ?_, ?_, ?_, ?_, ?_⟩
  · -- every claim's point is in a set
    sorry
  · -- `x3` is no point of a set
    intro S hS s hs
    obtain ⟨i, hi, rfl⟩ := hmem S hS
    rintro rfl
    exact (hfresh i (by omega)).1 hs
  · sorry
  · sorry
  · sorry

end Midfall.Security.Abstract
