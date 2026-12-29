import MidfallSecurity.Abstract.RowLagrange
import MidfallSecurity.Abstract.RowIdentitiesAux

/-!
# Rows M3 to M6 of T1: the Reference's identity values are the own formulas (layer A)

* What this file is: `identities_eq`: when `partiallyEvaluateIdentities` succeeds on arrays laid
  out as the own split of the evaluations, its values are `Formulas.identitiesOf`, and every
  LogUp denominator is non-zero (else the Reference panics, `logup.rs:460`).
* What it is for: fields `identities` and `denominators` of `Abs.Accepts`.
* Where it sits: imports `Abstract/RowLagrange` and `Abstract/RowIdentitiesAux`; used by
  `Abstract/Refinement`.
* Main declarations: `identities_eq`.
* How to read it: a pure statement (no transcript); the arrays are hypotheses in the form
  `algebraOf_named` gives them.
* What it does not do: say where the arrays come from.
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages
open Midfall.Security.Abstract.RowIds

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **M3 to M6. In words.** If the Reference's identity values on arrays laid out as the own
    split of `evals` are `ids`, then the own formulas give `ids` too, and no LogUp denominator is
    zero.
    **Hypotheses.** `hk` (Core's `KeyShape`); `hfx` … `hte`: the arrays are the own split;
    `h`: the Reference's call, at `xn = x^n` and with the challenges of `ch`.
    **Does not say** that the own formulas are `none` when the Reference fails.
    **Proof.** Unfold both sides family by family: gates (`Expression.evaluate` with
    `verifierCallbacks` is `evalE`; the tag is the first simple selector), permutation
    (`Permutation.expressions` against `permValues`, chunk by chunk), LogUp
    (`Logup.expressions` against `lookupValues`: `product·f_j⁻¹ = Π_{k≠j} f_k` when `f_j ≠ 0`, and
    the panic when some `f_j = 0` gives the denominators), trash (the Horner fold is `compress`);
    the Lagrange triple by `lagrangeTriple_eq`. -/
theorem identities_eq (δ : Fr p) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p)) (hk : KeyShape vk F)
    (fx ie ae : Array (Fr p)) (pe : Array (Permutation.SetEvaluated (Fr p)))
    (le : Array (Logup.Evals (Fr p))) (te : Array (Trash.Eval (Fr p)))
    (pc : Permutation.CommonEvaluated (Fr p))
    (hfx : fx.toList = Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead)
    (hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
      (Formulas.splitEvals vk F evals).committed = some ie.toList)
    (hae : ae.toList = (Formulas.splitEvals vk F evals).advice)
    (hpc : pc.permutationEvals.toList = (Formulas.splitEvals vk F evals).sigma)
    (hpe : pe.toList = permSetsOf (Formulas.splitEvals vk F evals).perm (permSets vk))
    (hle : le.toList = (Formulas.splitEvals vk F evals).lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p)))
    (hte : te.toList = (Formulas.splitEvals vk F evals).trash.map fun t =>
      (⟨t⟩ : Trash.Eval (Fr p)))
    (ids : Array (Option Nat × Fr p))
    (h : partiallyEvaluateIdentities δ vk fx #[ie] #[ae] #[pe] #[le] #[te] pc ch.x
      (ch.x ^ vk.n) ch.β ch.γ ch.θ ch.trash ch.user = .ok ids) :
    Formulas.identitiesOf δ vk F inst ch evals = some ids.toList ∧
      ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds ∧ ∀ d ∈ ds, d ≠ 0 := by
  -- Strategy: get the Lagrange triple from `KeyShape`, cut the Reference call with `pei_run`,
  -- translate each family by its lemma, then read both formulas off the same folds.
  obtain ⟨b, hbf, hbn⟩ := hk.blinding
  set e : Formulas.EvalParts (Fr p) := Formulas.splitEvals vk F evals with he
  set tri : LagrangeTriple (Fr p) := Formulas.lagrangeOf vk.domain b ch.x with htri
  have ht : lagrangeTriple vk ch.x (ch.x ^ vk.n) = .ok tri :=
    lagrangeTriple_eq vk ch.x b hbf
  rw [pei_run δ vk fx ae ie ch.user pe le te pc ch.x (ch.x ^ vk.n) ch.β ch.γ ch.θ ch.trash
    tri ht] at h
  simp only [bind_eq_ok, pure_eq_ok] at h
  obtain ⟨gs, hgs, ps, hps, Cs, hCs, ls, hls, ts, hts, hfinal⟩ := h
  -- M3, M4 and the lookup chunking.
  have hdeg : 0 < vk.csDegree - 2 := by
    have := hk.trace.degree; omega
  have hgates := gates_ok vk.cs ae fx ie ch.user gs hgs
  have hperm := perm_ok vk.cs vk.csDegree (permSets vk) e.perm e.sigma ae fx ie tri
    ch.β ch.γ ch.x δ pe pc ps hdeg hpe hpc hps
  have hchunks := chunks_ok vk.cs.lookups vk.csDegree Cs hCs
  -- M5: transport the Reference's lookup fold to the own pairs.
  have hzip : le.toList.zip Cs.toList =
      ((e.lookups.zip Cs.toList).map fun q =>
        ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2)) := by
    rw [hle, List.zip_map_left]
    rfl
  have hfold : ((e.lookups.zip Cs.toList).map fun q =>
        ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2)).foldlM
        (init := #[]) (fun acc pair => do
          let es ← Logup.expressions pair.1 tri.l0 tri.lLast tri.lBlind ch.θ ch.β pair.2
            ae fx ie ch.user
          pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ls := by
    rw [← hzip]
    exact hls
  obtain ⟨⟨lk, hlk, hls_eq⟩, dss, hdss, hnz⟩ :=
    lookups_ok ae fx ie ch.user tri ch.θ ch.β (e.lookups.zip Cs.toList) ls hfold
  -- M6: transport the Reference's trash fold to the own list.
  have hts' : ((e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).zip
      vk.cs.trashcans.toList).foldlM (init := #[]) (fun acc pair => do
        let es ← Trash.expressions pair.1 pair.2 ch.trash ae fx ie ch.user
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ts := by
    rw [← hte]
    exact hts
  obtain ⟨tr, htr, hts_eq⟩ :=
    trashes_ok ae fx ie ch.user ch.trash e.trash vk.cs.trashcans.toList ts hts'
  -- Assemble `identitiesOf` and `denominatorsOf` from the family results.
  have hbto : vk.cs.blindingFactors.toOption = some b := by rw [hbf]; rfl
  have hfe : (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray = fx := by
    rw [← hfx]
  have hae_arr : e.advice.toArray = ae := by
    rw [← hae]
  have hIds_val : Formulas.identitiesOf δ vk F inst ch evals =
      some (gs.toList ++ (ps.toList ++ lk.flatten ++ tr).map (none, ·)) := by
    unfold Formulas.identitiesOf
    simp [← he, hbto, hie, hfe, hae_arr, hgates, hperm, hchunks, hlk, htr, ← htri]
  have hden_val : Formulas.denominatorsOf vk F inst ch evals =
      some dss.flatten.flatten := by
    unfold Formulas.denominatorsOf
    simp [← he, hie, hfe, hae_arr, hchunks, hdss]
  have hfinalL : gs.toList ++ (ps.toList ++ lk.flatten ++ tr).map (none, ·) = ids.toList := by
    have hl : (#[] ++ (gs ++ ps.map (fun e => (none, e)) ++ ls ++ ts)).toList = ids.toList := by
      rw [hfinal]
    simp only [List.nil_append, Array.toList_append, Array.toList_map] at hl
    rw [hls_eq, hts_eq] at hl
    simpa [List.map_append, List.append_assoc] using hl
  refine ⟨?_, dss.flatten.flatten, hden_val, hnz⟩
  rw [hIds_val, hfinalL]


end Midfall.Security.Abstract
