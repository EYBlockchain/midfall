import Midfall.Compiler.Weights.Image

/-! Per-record widths of the permutation stream and the empty challenge
array follow from successful native transcript executions. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.LoweringV3 (StateT_run_let run_ite)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)

variable {G : Type} {vk : VerifyingKey FrR G} {t t' : Transcript}

theorem widths_forIn {α β : Type} (width : β → Nat) (expected : α → Nat)
    {xs : List α} {seed ys : Array β}
    {f : α → Array β → TranscriptM (ForInStep (Array β))}
    (h : (forIn xs seed f).run t = .ok (ys,t'))
    (hf : ∀ x acc a r b, (f x acc).run a = .ok (r,b) →
      ∃ v, r = .yield (acc.push v) ∧ width v = expected x) :
    ys.toList.map width = seed.toList.map width ++ xs.map expected := by
  induction xs generalizing seed t with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, t₁, hr, ht⟩ := run_bind_ok h
    obtain ⟨v,rfl,hv⟩ := hf x seed t r t₁ hr
    rw [ih (seed := seed.push v) (t := t₁) ht]
    simp [hv]

theorem permutation_widths {pc : Permutation.Committed G}
    {ev : Permutation.Evaluated FrR G}
    (h : (pc.evaluate (p := r)).run t = .ok (ev, t')) :
    let k := pc.permutationProductCommitments.size
    ev.sets.toList.map (fun z => (setWords z).length) = (List.range k).map (setWidth k) := by
  unfold Permutation.Committed.evaluate at h
  dsimp only at h
  obtain ⟨sets, _, hs, hrest⟩ := run_bind_ok h
  cases hrest
  have hl := widths_forIn (fun z : Permutation.SetEvaluated FrR => (setWords z).length)
    (setWidth pc.permutationProductCommitments.size) hs (by
      intro i acc a v b hstep
      obtain ⟨_, _, _, h1⟩ := run_bind_ok hstep
      obtain ⟨_, _, _, h2⟩ := run_bind_ok h1
      split at h2
      · rename_i hi
        obtain ⟨_, _, _, h3⟩ := run_bind_ok h2
        simp only [pure_bind] at h3
        cases h3
        exact ⟨_, rfl, by simp [setWords, setWidth, hi]⟩
      · rename_i hi
        simp only [pure_bind] at h2
        cases h2
        exact ⟨_, rfl, by simp [setWords, setWidth, hi]⟩)
  exact hl

private theorem scatter_zero {A : Type} (pairs : List (Nat × A)) (site : String) :
    scatterIndexed 0 pairs site = .ok #[] := by
  have h : pairs.foldl (fun (acc : List (Option A)) e =>
      if e.1 < 0 then acc.take e.1 ++ [some e.2] ++ acc.drop (e.1 + 1) else acc) [] = [] := by
    induction pairs with
    | nil => rfl
    | cons x xs ih => simp
  unfold scatterIndexed
  simp only [List.replicate_zero, h]
  rfl

set_option maxHeartbeats 800000 in
theorem no_challenges {g1 : G1Codec G} {xc : G} {inst : Array FrR} {tr : Trace G}
    (hc : vk.cs.numChallenges = 0)
    (h : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t')) :
    tr.challenges = #[] := by
  unfold parseTrace at h
  rw [StateT_run_let] at h
  simp only [show Features.solidity.committedInstances = true from rfl, ite_true] at h
  rw [run_ite] at h
  split at h
  · obtain ⟨_,_,he,_⟩ := run_bind_ok h
    cases he
  rw [StateT_run_let, run_ite] at h
  split at h
  · obtain ⟨_,_,he,_⟩ := run_bind_ok h
    cases he
  rw [run_ite] at h
  split at h
  · obtain ⟨_,_,he,_⟩ := run_bind_ok h
    cases he
  rw [StateT_run_let] at h
  obtain ⟨_,_,_,h1⟩ := run_bind_ok h
  obtain ⟨_,_,_,h2⟩ := run_bind_ok h1
  obtain ⟨_,_,_,h3⟩ := run_bind_ok h2
  obtain ⟨_,_,_,h4⟩ := run_bind_ok h3
  obtain ⟨_,_,_,h5⟩ := run_bind_ok h4
  obtain ⟨_,_,hs,h6⟩ := run_bind_ok h5
  rw [hc, scatter_zero] at hs
  cases hs
  obtain ⟨_,_,_,h7⟩ := run_bind_ok h6
  obtain ⟨_,_,_,h8⟩ := run_bind_ok h7
  obtain ⟨_,_,_,h9⟩ := run_bind_ok h8
  obtain ⟨_,_,_,h10⟩ := run_bind_ok h9
  obtain ⟨_,_,_,h11⟩ := run_bind_ok h10
  obtain ⟨_,_,_,h12⟩ := run_bind_ok h11
  obtain ⟨_,_,_,h13⟩ := run_bind_ok h12
  obtain ⟨_,_,_,h14⟩ := run_bind_ok h13
  obtain ⟨_,_,_,h15⟩ := run_bind_ok h14
  cases h15
  rfl

#assert_axioms permutation_widths [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_challenges [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

