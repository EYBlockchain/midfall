import Midfall.Compiler.NativeSchedule.Check

/-!
Shape invariants of the *executed* algebra reader. In particular a successful
helper read is as long as the corresponding vector of commitments.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule

open Midfall Midfall.Halo2 Midfall.LoweringV3
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)

section Generic

variable {α β : Type} {t t' : Transcript}

theorem mapM_runs {xs : List α} {ys : List β} {f : α → TranscriptM β}
    (h : (xs.mapM f).run t = .ok (ys, t')) :
    List.Forall₂ (fun x y => ∃ a b, (f x).run a = .ok (y,b)) xs ys := by
  induction xs generalizing ys t with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, t₁, hy, h'⟩ := run_bind_ok h
    obtain ⟨zs, _, hz, h''⟩ := run_bind_ok h'
    cases h''
    exact .cons ⟨_, _, hy⟩ (ih hz)

theorem singleton_mapM {x : α} {ys : List β} {f : α → TranscriptM β}
    (h : ([x].mapM f).run t = .ok (ys, t')) :
    ∃ y a b, ys = [y] ∧ (f x).run a = .ok (y,b) := by
  obtain ⟨y, zs, ⟨a, b, hrun⟩, hnil, rfl⟩ := List.forall₂_cons_left_iff.mp (mapM_runs h)
  cases hnil
  exact ⟨_, _, _, rfl, hrun⟩

theorem forIn_push_size {xs : List α} {seed ys : Array β}
    {f : α → Array β → TranscriptM (ForInStep (Array β))}
    (h : (forIn xs seed f).run t = .ok (ys,t'))
    (hf : ∀ x acc a r b, (f x acc).run a = .ok (r,b) →
      ∃ v, r = .yield v ∧ v.size = acc.size + 1) :
    ys.size = seed.size + xs.length := by
  induction xs generalizing seed t with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, t₁, hr, hrest⟩ := run_bind_ok h
    obtain ⟨v, rfl, hsize⟩ := hf x seed t r t₁ hr
    have hs := ih (seed := v) (t := t₁) hrest
    rw [hs, hsize, List.length_cons]
    omega

end Generic

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} {t t' : Transcript}

theorem permutation_rows {pc : Permutation.Committed G₁}
    {ev : Permutation.Evaluated (Fr p) G₁}
    (h : (pc.evaluate (p := p)).run t = .ok (ev, t')) :
    ev.sets.size = pc.permutationProductCommitments.size := by
  unfold Permutation.Committed.evaluate at h
  dsimp only at h
  obtain ⟨sets, _, hs, hrest⟩ := run_bind_ok h
  cases hrest
  have hsize := forIn_push_size hs (by
    intro i acc a r b hstep
    obtain ⟨_, _, _, h1⟩ := run_bind_ok hstep
    obtain ⟨_, _, _, h2⟩ := run_bind_ok h1
    split at h2
    · obtain ⟨_, _, _, h3⟩ := run_bind_ok h2
      simp only [pure_bind] at h3
      cases h3
      exact ⟨_, rfl, Array.size_push _⟩
    · simp only [pure_bind] at h2
      cases h2
      exact ⟨_, rfl, Array.size_push _⟩)
  simpa using hsize

theorem sigma_rows {vkey : Permutation.VerifyingKey G₁}
    {ev : Permutation.CommonEvaluated (Fr p)}
    (h : (vkey.evaluate (p := p)).run t = .ok (ev, t')) :
    ev.permutationEvals.size = vkey.commitments.size := by
  unfold Permutation.VerifyingKey.evaluate at h
  obtain ⟨_, _, hs, hrest⟩ := run_bind_ok h
  cases hrest
  exact tmReadN_size _ _ hs

theorem lookup_rows {l : Logup.Committed G₁} {ev : Logup.Evaluated (Fr p) G₁}
    (h : (l.evaluate (p := p)).run t = .ok (ev, t')) :
    ev.committed = l ∧ ev.evaluated.helperEvals.size = ev.committed.helperPolys.size := by
  unfold Logup.Committed.evaluate at h
  obtain ⟨_, _, _, h1⟩ := run_bind_ok h
  obtain ⟨_, _, hs, h2⟩ := run_bind_ok h1
  obtain ⟨_, _, _, h3⟩ := run_bind_ok h2
  obtain ⟨_, _, _, h4⟩ := run_bind_ok h3
  cases h4
  exact ⟨rfl, tmReadN_size _ _ hs⟩

theorem lookup_vector {ls : List (Logup.Committed G₁)}
    {es : List (Logup.Evaluated (Fr p) G₁)}
    (h : (ls.mapM (Logup.Committed.evaluate (p := p))).run t = .ok (es, t')) :
    helperCounts es.toArray = ls.map (fun c => c.helperPolys.size) ∧
    ∀ ev ∈ es, ev.evaluated.helperEvals.size = ev.committed.helperPolys.size := by
  unfold helperCounts
  rw [List.toList_toArray]
  have hrun := mapM_runs h
  clear h
  induction hrun with
  | nil => simp
  | cons hstep _ ih =>
    obtain ⟨_, _, hread⟩ := hstep
    obtain ⟨hc, he⟩ := lookup_rows hread
    exact ⟨by rw [List.map_cons, List.map_cons, hc, ih.1], by
      intro ev hm
      obtain rfl | hm := List.mem_cons.mp hm
      · exact he
      · exact ih.2 ev hm⟩

set_option maxHeartbeats 1000000 in
theorem rows_of_read
    (g1 : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁)
    (pc : Permutation.Committed G₁) (ls : Array (Logup.Committed G₁))
    (ts : Array (Trash.Committed G₁)) (inst : Array (Fr p))
    {alg : Verifier.AlgebraRead (Fr p) G₁}
    (hts : ts.size = vk.cs.trashcans.size)
    (h : (Verifier.readAlgebra g1 Features.solidity vk #[pc] #[ls] #[ts] 1 1
      #[#[inst]]).run t = .ok (alg, t')) :
    Rows vk pc.permutationProductCommitments.size
      (ls.toList.map fun c => c.helperPolys.size) alg := by
  unfold Verifier.readAlgebra at h
  obtain ⟨_, _, _, h1⟩ := run_bind_ok h
  obtain ⟨_, _, _, h2⟩ := run_bind_ok h1
  obtain ⟨_, _, _, h3⟩ := run_bind_ok h2
  obtain ⟨instanceEvals, _, hi, h4⟩ := run_bind_ok h3
  obtain ⟨adviceEvals, _, ha, h5⟩ := run_bind_ok h4
  obtain ⟨_, _, _, h6⟩ := run_bind_ok h5
  obtain ⟨common, _, hc, h7⟩ := run_bind_ok h6
  obtain ⟨permutations, _, hp, h8⟩ := run_bind_ok h7
  obtain ⟨lookups, _, hl, h9⟩ := run_bind_ok h8
  obtain ⟨trash, _, ht, h10⟩ := run_bind_ok h9
  cases h10
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, sigma_rows hc⟩
  · obtain ⟨_, _, _, rfl, _⟩ := singleton_mapM (x := #[inst]) hi
    exact ⟨_, rfl⟩
  · obtain ⟨_, _, _, rfl, _⟩ := singleton_mapM (x := 0) ha
    exact ⟨_, rfl⟩
  · obtain ⟨_, _, _, rfl, hr⟩ := singleton_mapM (x := pc) hp
    exact ⟨_, rfl, permutation_rows hr⟩
  · obtain ⟨_, _, _, rfl, hr⟩ := singleton_mapM (x := ls) hl
    obtain ⟨hcounts, hhelpers⟩ := lookup_vector hr
    exact ⟨_, rfl, hcounts, hhelpers⟩
  · obtain ⟨row, _, _, rfl, hr⟩ := singleton_mapM (x := ts) ht
    refine ⟨row.toArray, rfl, ?_⟩
    rw [List.size_toArray, ← (mapM_runs hr).length_eq, Array.length_toList, hts]

theorem rows_of_parse_read
    (g1 : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁) (xc : G₁) (inst : Array (Fr p))
    {tr : VerifierTrace (Fr p) G₁} {t₁ : Transcript}
    {alg : Verifier.AlgebraRead (Fr p) G₁} {chunks : List (LogupChunkedArgument (Fr p))}
    (hchunks : chunkedOf vk.csDegree vk.cs.lookups.toList = some chunks)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr, t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg, t')) :
    Rows vk (permCount vk) (chunks.map LogupChunkedArgument.numChunks) alg := by
  obtain ⟨hp, hpc, hl, hlc, ht, htc⟩ := parseTrace_shapes _ _ _ _ _ hparse
  obtain ⟨pc, hps⟩ := Array.size_eq_one_iff.mp hp
  obtain ⟨ls, hls⟩ := Array.size_eq_one_iff.mp hl
  obtain ⟨ts, hts⟩ := Array.size_eq_one_iff.mp ht
  obtain ⟨cs, hcs, he⟩ := hlc ls (by rw [hls]; simp)
  rw [hchunks] at hcs
  cases hcs
  have hperm : pc.permutationProductCommitments.size = permCount vk :=
    hpc pc (by rw [hps]; simp)
  have htrash := htc ts (by rw [hts]; simp)
  rw [hps, hls, hts] at hread
  rw [← hperm, ← he]
  exact rows_of_read _ _ _ _ _ _ htrash hread

#assert_axioms rows_of_parse_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.NativeSchedule
