import MidfallSecurity.Abstract.RowIdentities

/-!
# Rows M3 to M6 of T3: the zero-safe verifier's identity values are the own formulas

This file mirrors `Abstract/RowIdentities.lean` for `partiallyEvaluateIdentitiesVia
zeroSafePartials`, the zero-safe verifier's identity computation.  It proves that a successful
zero-safe call gives `Formulas.identitiesOf`, with no denominator condition.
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

/-- **`partiallyEvaluateIdentitiesVia zeroSafePartials` for one proof, step after step.** -/
theorem pei_run_zeroSafe {G : Type} (delta : Fr p) (vk : VerifyingKey (Fr p) G)
    (fe ae ie ch : Array (Fr p))
    (sets : Array (Permutation.SetEvaluated (Fr p))) (lks : Array (Logup.Evals (Fr p)))
    (te : Array (Trash.Eval (Fr p))) (pc : Permutation.CommonEvaluated (Fr p))
    (x xn β γ θ r : Fr p) (tri : LagrangeTriple (Fr p))
    (ht : lagrangeTriple vk x xn = .ok tri) :
    partiallyEvaluateIdentitiesVia zeroSafePartials delta vk fe #[ie] #[ae] #[sets] #[lks] #[te]
        pc x xn β γ θ r ch = (do
      let gs ← gateFold (Expression.verifierCallbacks ae fe ie ch) vk.cs.gates
      let ps ← Permutation.expressions vk.cs vk.csDegree sets pc ae fe ie tri.l0 tri.lLast
        tri.lBlind β γ x delta
      let Cs ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
      let ls ← (lks.toList.zip Cs.toList).foldlM (init := #[]) fun acc pair => do
        let es ← lookupExpressionsVia zeroSafePartials pair.1 tri.l0 tri.lLast tri.lBlind
          θ β pair.2 ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))
      let ts ← (te.toList.zip vk.cs.trashcans.toList).foldlM (init := #[]) fun acc pair => do
        let es ← Trash.expressions pair.1 pair.2 r ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))
      pure (#[] ++ (gs ++ (ps.map fun e => (none, e)) ++ ls ++ ts))) := by
  unfold partiallyEvaluateIdentitiesVia
  rw [ht]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, bind_assoc,
    pure_bind]
  rfl

/-- **M3 to M6 for the zero-safe verifier.**  If `partiallyEvaluateIdentitiesVia
    zeroSafePartials` succeeds with `ids`, then `Formulas.identitiesOf` gives the same list. -/
theorem identities_eq_zeroSafe (δ : Fr p) (vk : VerifyingKey (Fr p) G₁) (F : Features)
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
    (h : partiallyEvaluateIdentitiesVia zeroSafePartials δ vk fx #[ie] #[ae] #[pe] #[le] #[te]
      pc ch.x (ch.x ^ vk.n) ch.β ch.γ ch.θ ch.trash ch.user = .ok ids) :
    Formulas.identitiesOf δ vk F inst ch evals = some ids.toList := by
  obtain ⟨b, hbf, hbn⟩ := hk.blinding
  set e : Formulas.EvalParts (Fr p) := Formulas.splitEvals vk F evals with he
  set tri : LagrangeTriple (Fr p) := Formulas.lagrangeOf vk.domain b ch.x with htri
  have ht : lagrangeTriple vk ch.x (ch.x ^ vk.n) = .ok tri :=
    lagrangeTriple_eq vk ch.x b hbf
  rw [pei_run_zeroSafe δ vk fx ae ie ch.user pe le te pc ch.x (ch.x ^ vk.n) ch.β ch.γ ch.θ
    ch.trash tri ht] at h
  simp only [bind_eq_ok, pure_eq_ok] at h
  obtain ⟨gs, hgs, ps, hps, Cs, hCs, ls, hls, ts, hts, hfinal⟩ := h
  have hdeg : 0 < vk.csDegree - 2 := by
    have := hk.trace.degree; omega
  have hgates := gates_ok vk.cs ae fx ie ch.user gs hgs
  have hperm := perm_ok vk.cs vk.csDegree (permSets vk) e.perm e.sigma ae fx ie tri
    ch.β ch.γ ch.x δ pe pc ps hdeg hpe hpc hps
  have hchunks := chunks_ok vk.cs.lookups vk.csDegree Cs hCs
  have hzip : le.toList.zip Cs.toList =
      ((e.lookups.zip Cs.toList).map fun q =>
        ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2)) := by
    rw [hle, List.zip_map_left]
    rfl
  have hfold : ((e.lookups.zip Cs.toList).map fun q =>
        ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2)).foldlM
        (init := #[]) (fun acc pair => do
          let es ← lookupExpressionsVia zeroSafePartials pair.1 tri.l0 tri.lLast tri.lBlind
            ch.θ ch.β pair.2 ae fx ie ch.user
          pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ls := by
    rw [← hzip]
    exact hls
  obtain ⟨lk, hlk, hls_eq⟩ :=
    lookups_ok_zeroSafe ae fx ie ch.user tri ch.θ ch.β (e.lookups.zip Cs.toList) ls hfold
  have hts' : ((e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).zip
      vk.cs.trashcans.toList).foldlM (init := #[]) (fun acc pair => do
        let es ← Trash.expressions pair.1 pair.2 ch.trash ae fx ie ch.user
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ts := by
    rw [← hte]
    exact hts
  obtain ⟨tr, htr, hts_eq⟩ :=
    trashes_ok ae fx ie ch.user ch.trash e.trash vk.cs.trashcans.toList ts hts'
  have hbto : vk.cs.blindingFactors.toOption = some b := by rw [hbf]; rfl
  have hfe : (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray = fx := by
    rw [← hfx]
  have hae_arr : e.advice.toArray = ae := by
    rw [← hae]
  have hfinalL : gs.toList ++ (ps.toList ++ lk.flatten ++ tr).map (none, ·) = ids.toList := by
    have hl : (#[] ++ (gs ++ ps.map (fun e => (none, e)) ++ ls ++ ts)).toList = ids.toList := by
      rw [hfinal]
    simp only [List.nil_append, Array.toList_append, Array.toList_map] at hl
    rw [hls_eq, hts_eq] at hl
    simpa [List.map_append, List.append_assoc] using hl
  have hIds_val : Formulas.identitiesOf δ vk F inst ch evals =
      some (gs.toList ++ (ps.toList ++ lk.flatten ++ tr).map (none, ·)) := by
    unfold Formulas.identitiesOf
    simp [← he, hbto, hie, hfe, hae_arr, hgates, hperm, hchunks, hlk, htr, ← htri]
  rw [hIds_val, hfinalL]

end Midfall.Security.Abstract
