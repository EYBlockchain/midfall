import Midfall.Compiler.Coverage.VkReserve

/-! Sufficient conditions for bounded reservation. We count outstanding size classes, not byte strings or distinct program plans. A second criterion uses a bound on total residual growth after the first attempt. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkClassesG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkClassesG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


variable {P : Type} {env : VkBuildEnv P} {i : Inputs} {n k top : Counts} {b : VkQuotientBuild}

def outstanding (classes : List Counts) (n : Counts) : List Counts :=
  classes.filter (fun k => decide (¬ k ≤ n))

theorem outstanding_mono (cs : List Counts) (h : n ≤ k) :
    (outstanding cs k).Sublist (outstanding cs n) := by
  have he : outstanding (outstanding cs n) k = outstanding cs k := by
    simp only [outstanding,List.filter_filter]
    congr 1
    funext j
    by_cases hj : j ≤ k
    · simp [hj]
    · have hh : ¬j ≤ n := fun hm => hj (hm.trans h)
      simp [hh,hj]
  rw [← he]
  exact List.filter_sublist

theorem outstanding_lt {cs : List Counts} (mem : k ∈ cs) (h : ¬ k ≤ n) :
    (outstanding cs (n ⊔ k)).length < (outstanding cs n).length := by
  have hs := outstanding_mono cs (le_sup_left (a := n) (b := k))
  by_contra! hle
  have he := hs.eq_of_length_le hle
  have hold : k ∈ outstanding cs n := List.mem_filter.mpr ⟨mem,decide_eq_true h⟩
  rw [← he] at hold
  exact of_decide_eq_true (List.mem_filter.mp hold).2 le_sup_right

theorem ranked_classes (cs : List Counts) (hc : cs.length ≤ 7)
    (build : ∀ n, n ≤ top → ∃ b, attempt env i n = .ok b ∧
      needed b ≤ top ∧ needed b ∈ cs) :
    Ranked env i (· ≤ top) (fun n => (outstanding cs n).length) := by
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,?_,?_⟩
  · exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans hc)
  · intro m hm
    obtain ⟨b,hb,hk,mem⟩ := build m hm
    exact ⟨b,hb,fun h => ⟨sup_le hm hk,outstanding_lt mem h⟩⟩

theorem ranked_uniform (top : Counts)
    (build : ∀ n, n ≤ top → ∃ b, attempt env i n = .ok b ∧ needed b = top) :
    Ranked env i (· ≤ top) (fun n => (outstanding [top] n).length) := by
  apply ranked_classes _ (by simp)
  intro m hm
  obtain ⟨b,hb,hk⟩ := build m hm
  exact ⟨b,hb,hk.le,by simp [hk]⟩

theorem ranked_two (a d : Counts)
    (build : ∀ n, n ≤ a ⊔ d → ∃ b, attempt env i n = .ok b ∧
      (needed b = a ∨ needed b = d)) :
    Ranked env i (· ≤ a ⊔ d) (fun n => (outstanding [a,d] n).length) := by
  apply ranked_classes _ (by simp)
  intro m hm
  obtain ⟨b,hb,hk⟩ := build m hm
  refine ⟨b,hb,?_,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hk⟩
  rcases hk with e | e
  · exact e.le.trans le_sup_left
  · exact e.le.trans le_sup_right

def gap (top n : Counts) : Nat := (top.1-n.1) + (top.2-n.2)

theorem gap_lt (hn : n ≤ top) (hk : k ≤ top) (h : ¬ k ≤ n) :
    gap top (n ⊔ k) < gap top n := by
  change (top.1 - max n.1 k.1) + (top.2 - max n.2 k.2) <
    (top.1 - n.1) + (top.2 - n.2)
  simp only [Prod.le_def] at hn hk h
  omega

/-- After an unrestricted first step, at most six further increments are
needed when the first result lies within six words of the common bound.
There is no requirement on the number of distinct later candidates. -/
theorem ranked_growth (top : Counts) (first : VkQuotientBuild)
    (initial : attempt env i (0,0) = .ok first)
    (nearby : gap top (needed first) ≤ 6)
    (build : ∀ n, n ≤ top → ∃ b, attempt env i n = .ok b ∧ needed b ≤ top) :
    Ranked env i (· ≤ top) (fun n => if n = (0,0) then 7 else gap top n) := by
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,by simp,?_⟩
  intro n hn
  obtain ⟨b,hb,hk⟩ := build n hn
  refine ⟨b,hb,fun h => ⟨sup_le hn hk,?_⟩⟩
  have nonzero : n ⊔ needed b ≠ (0,0) := by
    intro he
    have hz : needed b ≤ (0,0) := he ▸ (le_sup_right : needed b ≤ n ⊔ needed b)
    exact h (hz.trans ⟨Nat.zero_le _,Nat.zero_le _⟩)
  rw [ite_eq_right nonzero]
  split
  · rename_i hn0
    subst n
    rw [initial] at hb
    cases hb
    have hzero : (0,0) ≤ needed first := ⟨Nat.zero_le _,Nat.zero_le _⟩
    rw [sup_eq_right.mpr hzero]
    exact Nat.lt_succ_of_le nearby
  · exact gap_lt hn hk h


end Vk

#assert_axioms Vk.outstanding_mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.outstanding_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.ranked_classes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.ranked_uniform [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.ranked_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.gap_lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.ranked_growth [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

