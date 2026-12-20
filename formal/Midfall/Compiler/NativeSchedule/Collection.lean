import Midfall.Compiler.NativeSchedule.Arguments

/-! Reconstruct the exact schedule of a successful one-proof linearization. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule
open Midfall Midfall.Halo2 Midfall.LoweringV3

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

/-- The only data-dependent dimensions used by `collectQueries`. -/
structure Rows (vk : VerifyingKey (Fr p) G₁) (n : Nat) (helpers : List Nat)
    (alg : Verifier.AlgebraRead (Fr p) G₁) : Prop where
  committed : alg.nbCommitted = 1
  inst : ∃ ie, alg.instanceEvals = #[ie]
  adv : ∃ ae, alg.adviceEvals = #[ae]
  perm : ∃ pe, alg.permutationsEvaluated = #[pe] ∧ pe.sets.size = n
  lookup : ∃ le, alg.lookupsEvaluated = #[le] ∧ helperCounts le = helpers ∧
    ∀ ev ∈ le.toList, ev.evaluated.helperEvals.size = ev.committed.helperPolys.size
  trash : ∃ te, alg.trashcansEvaluated = #[te] ∧ te.size = vk.cs.trashcans.size
  sigma : alg.permutationsCommon.permutationEvals.size = vk.permutation.commitments.size

theorem per_proof_slots (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    (ci : Array G₁) (ie : Array (Fr p)) (ac : Array G₁) (ae : Array (Fr p))
    (pe : Permutation.Evaluated (Fr p) G₁)
    (le : Array (Logup.Evaluated (Fr p) G₁))
    (te : Array (Trash.Evaluated (Fr p) G₁))
    {bf : Nat} {out : List (VerifierQuery (Fr p) G₁)}
    (hbf : vk.cs.blindingFactors = .ok bf)
    (hl : ∀ ev ∈ le.toList, ev.evaluated.helperEvals.size = ev.committed.helperPolys.size)
    (h : perProofQueries 1 vk x 0 ci ie ac ae pe le te = .ok out) :
    out.map entry = (adviceSlots vk.cs ++ instanceSlots vk.cs ++ permSlots pe.sets.size bf ++
      lookupSlots (helperCounts le) ++ trashSlots te.size).map (openAt vk.domain x) := by
  obtain ⟨adv, inst, bf', perm, lk, tr, hadv, hinst, hbf', hperm, rfl, rfl, rfl⟩ :=
    perProofQueries_parts _ _ _ _ _ _ _ _ _ _ _ _ h
  rw [hbf] at hbf'
  cases hbf'
  simp only [List.map_append]
  rw [advice_slots _ _ _ _ hadv, instance_slots _ _ _ _ hinst, permutation_slots _ _ _ _ hperm,
    lookup_slots _ _ _ hl, trash_slots]

theorem collection_slots (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    (ci ac : Array G₁) (ie ae : Array (Fr p))
    (pe : Permutation.Evaluated (Fr p) G₁)
    (le : Array (Logup.Evaluated (Fr p) G₁))
    (te : Array (Trash.Evaluated (Fr p) G₁))
    (fe : Array (Fr p)) (common : Permutation.CommonEvaluated (Fr p))
    (lin : VerifierQuery (Fr p) G₁) {qs : Array (VerifierQuery (Fr p) G₁)} {bf : Nat}
    (hbf : vk.cs.blindingFactors = .ok bf)
    (hl : ∀ ev ∈ le.toList, ev.evaluated.helperEvals.size = ev.committed.helperPolys.size)
    (ht : te.size = vk.cs.trashcans.size)
    (hs : common.permutationEvals.size = vk.permutation.commitments.size)
    (hlin : entry lin = (none, x))
    (h : Verifier.collectQueries 1 vk x #[ci] #[ac] #[ie] #[ae] #[pe] #[le] #[te]
      fe common lin = .ok qs) :
    qs.toList.map entry =
      schedule vk.domain x (openings vk bf pe.sets.size (helperCounts le)) := by
  unfold Verifier.collectQueries at h
  dsimp only at h
  simp only [List.zip_cons_cons, List.zip_nil_right,
    List.length_cons, List.length_nil] at h
  obtain ⟨perProof, hper, h1⟩ := except_bind_ok h
  obtain ⟨fixed, hfixed, h2⟩ := except_bind_ok h1
  cases h2
  simp only [Nat.zero_add, List.range_one, List.zip_cons_cons, List.zip_nil_right] at hper
  rw [List.mapM_cons, List.mapM_nil] at hper
  obtain ⟨out, hout, h3⟩ := except_bind_ok hper
  obtain ⟨tail, htail, h4⟩ := except_bind_ok h3
  cases htail
  cases h4
  have hproof := per_proof_slots vk x ci ie ac ae pe le te hbf hl hout
  have hfix := fixed_slots vk x fe hfixed
  rw [ht] at hproof
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    List.map_singleton, hproof, hfix, sigma_slots vk.domain x vk.permutation common hs,
    hlin, schedule, openings]

theorem linearize_slots (vk : VerifyingKey (Fr p) G₁) (delta : Fr p)
    (ac ci : Array G₁) (y beta gamma theta trashChallenge : Fr p)
    (challenges : Array (Fr p)) (alg : Verifier.AlgebraRead (Fr p) G₁)
    {qs : Array (VerifierQuery (Fr p) G₁)} {bf n : Nat} {helpers : List Nat}
    (hbf : vk.cs.blindingFactors = .ok bf)
    (hr : Rows vk n helpers alg)
    (h : Verifier.linearize delta vk #[ac] #[ci] y beta gamma theta trashChallenge
      challenges alg = .ok qs) :
    qs.toList.map entry = schedule vk.domain alg.x (openings vk bf n helpers) := by
  unfold Verifier.linearize at h
  simp only [Bind.bind, Except.bind] at h
  obtain ⟨expressions, _, h1⟩ := except_bind_ok h
  obtain ⟨lin, hlin, h2⟩ := except_bind_ok h1
  have hpoint := computeLinearizationCommitment_point _ _ _ _ _ _ _ _ hlin
  obtain ⟨_, _, _, hcommit⟩ := computeLinearizationCommitment_commitment _ _ _ _ _ _ _ _ hlin
  have he : entry lin = (none, alg.x) := by rw [entry, hpoint, hcommit]; rfl
  obtain ⟨ie, hi⟩ := hr.inst
  obtain ⟨ae, ha⟩ := hr.adv
  obtain ⟨pe, hp, hn⟩ := hr.perm
  obtain ⟨le, hl, hcount, hhelpers⟩ := hr.lookup
  obtain ⟨te, ht, hsize⟩ := hr.trash
  rw [hr.committed, hi, ha, hp, hl, ht] at h2
  rw [← hn, ← hcount]
  exact collection_slots _ _ _ _ _ _ _ _ _ _ _ _ hbf hhelpers hsize hr.sigma he h2

variable {G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Both consequences depend on *actual* successful native KZG grouping. -/
theorem point_sets_width (vk : VerifyingKey (Fr p) G₁) (delta : Fr p)
    (ac ci : Array G₁) (y beta gamma theta trashChallenge : Fr p)
    (challenges : Array (Fr p)) (alg : Verifier.AlgebraRead (Fr p) G₁)
    {qs : Array (VerifierQuery (Fr p) G₁)} {bf n w : Nat} {helpers : List Nat}
    {cm : Array (CD (Fr p) G₁)} {ps : Array (Array (Fr p))}
    (hbf : vk.cs.blindingFactors = .ok bf)
    (hw : width? (schedule vk.domain 1 (openings vk bf n helpers)) = some w)
    (hr : Rows vk n helpers alg)
    (h : Verifier.linearize delta vk #[ac] #[ci] y beta gamma theta trashChallenge
      challenges alg = .ok qs)
    (hc : constructIntermediateSets
      (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok (cm, ps)) :
    alg.x ≠ 0 ∧ ps.size = w := by
  have he := linearize_slots _ _ _ _ _ _ _ _ _ _ _ hbf hr h
  have hcount := count_of_construct slots_kzg (by rw [he]; exact ordered_schedule _ _ _) hc
  rw [he, schedule_scale] at hcount
  exact width?_sound hw hcount

end Midfall.CheckedGenerator.NativeSchedule
