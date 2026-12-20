import Midfall.Compiler.Coverage.VkQvm

/-! Reservation for a relocated QVM program. The plan is computed once from a symbolic input frame. All eight iterations, size checks, write-backs and final replay still run through generateVk. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkFrozenG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkFrozenG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


variable {P : Type} {env : VkBuildEnv P} {i : Inputs} {n : Counts} {b : VkQuotientBuild}
  {f : Vm.Frame}

/-- Freeze only the two planning callbacks. Layout is recomputed at each
payload size, and the ordinary materializer is used unchanged. -/
def frozen (env : VkBuildEnv P) (f : Vm.Frame) : VkBuildEnv P :=
  { env with
    compactQuotientProgramFor := fun _ _ => env.compactQuotientProgramFor f.meta_ f.data
    quotientProgramPlan := fun _ _ => env.quotientProgramPlan f.meta_ f.data }

def Stable (env : VkBuildEnv P) (i : Inputs) (n : Counts) : Prop :=
  ∃ x, metaDataForStableStaticLayoutInputs Features.solidity env i (zeroed i n) = .ok x

theorem frozen_standard (s : Standard env) (f : Vm.Frame) :
    Standard (frozen env f) := ⟨s.memory,fun _ _ => s.program _ _⟩

theorem frozen_meta (env : VkBuildEnv P) (f : Vm.Frame) (i : Inputs) (v : Halo2VerifyingKey) :
    metaDataForStableStaticLayoutInputs Features.solidity (frozen env f) i v =
      metaDataForStableStaticLayoutInputs Features.solidity env i v := rfl

theorem frozen_attempt (hc : env.compactQuotientProgramFor f.meta_ f.data = .ok b)
    (hl : Stable env i n) : attempt (frozen env f) i n = .ok b := by
  obtain ⟨⟨p,m,d,l⟩,hm⟩ := hl
  rw [attempt,frozen_meta,hm]
  exact hc

def ends (k n : Counts) := n = (0,0) ∨ n = k
def cost (k n : Counts) := if n = k then 0 else 1

theorem ranked_frozen (hc : env.compactQuotientProgramFor f.meta_ f.data = .ok b)
    (hs : Stable env i (0,0)) (he : Stable env i (needed b)) :
    Ranked (frozen env f) i (ends (needed b)) (cost (needed b)) := by
  refine ⟨Or.inl rfl,by unfold cost; split <;> decide,?_⟩
  rintro n (rfl | rfl)
  · refine ⟨b,frozen_attempt hc hs,fun h => ?_⟩
    have hz : (0,0) ≤ needed b := ⟨Nat.zero_le _,Nat.zero_le _⟩
    have hn : (0,0) ≠ needed b := fun eq => h eq.ge
    rw [sup_eq_right.mpr hz]
    exact ⟨Or.inr rfl,by simp [cost,hn]⟩
  · exact ⟨b,frozen_attempt hc he,fun h => False.elim (h le_rfl)⟩

theorem generated_frozen (v : Valid i) (s : Standard env)
    (hc : env.compactQuotientProgramFor f.meta_ f.data = .ok b)
    (hs : Stable env i (0,0)) (he : Stable env i (needed b)) :
    generateVk (P := pairingC) Features.solidity (frozen env f) Release.Pinned.codecs i =
      .ok (qvm i (needed b) b) := by
  obtain ⟨n,b',hn,hb,hfit,hout⟩ :=
    (ranked_frozen hc hs he).generated (frozen_standard s f) v
  have hst : Stable env i n := by rcases hn with rfl | rfl; exact hs; exact he
  rw [frozen_attempt hc hst] at hb
  cases hb
  have hn' : n = needed b := hn.elim
    (fun eq => le_antisymm (eq.le.trans ⟨Nat.zero_le _,Nat.zero_le _⟩) hfit) id
  subst n
  exact hout


end Vk

#assert_axioms Vk.frozen_standard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.frozen_meta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.frozen_attempt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.ranked_frozen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.generated_frozen [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

