import Midfall.Compiler.Coverage.VkFinalize

/-! A bounded descent proof for the exact eight iterations in generateVk. Counts are componentwise maxima. Code length and constant counts may vary independently between attempts. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkReserveG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkReserveG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


variable {P : Type} {env : VkBuildEnv P} {i : Inputs} {n : Counts} {b : VkQuotientBuild}

def waiting (i : Inputs) (prev n : Counts) : VkReservationState :=
  ⟨zeroed i prev,n.1,n.2,none⟩

theorem step (h : attempt env i n = .ok b) (prev : Counts) (j : Nat) :
    reserveStep Features.solidity env i 31 (waiting i prev n) j =
      .ok (if needed b ≤ n then ready i n b else waiting i n (n ⊔ needed b)) := by
  obtain ⟨p,m,d,l,hm,hb⟩ := attempted h
  have hp := (zeroed_shape i prev).headerEq
  simp only [reserveStep,waiting,hp,Option.isSome_none,Bool.false_eq_true,ite_false]
  erw [hm]
  simp only [bind,Except.bind,hb,Bool.and_eq_true,needed,Prod.le_def]
  split
  · rename_i hyes
    rw [ite_eq_left ⟨of_decide_eq_true hyes.1,of_decide_eq_true hyes.2⟩]
    rfl
  · rename_i hno
    rw [ite_eq_right fun h => hno ⟨decide_eq_true h.1,decide_eq_true h.2⟩]
    rfl

theorem remaining_ok (env : VkBuildEnv P) (i : Inputs) (n : Counts) (b : VkQuotientBuild)
    (xs : List Nat) :
    xs.foldlM (reserveStep Features.solidity env i 31) (ready i n b) = .ok (ready i n b) := by
  induction xs with
  | nil => rfl
  | cons j xs ih => exact ih

/-- An invariant and a variant on the actual section lengths. A failed fit grows
at least one of the counts. No decrease is required on the terminal pass. -/
structure Ranked (env : VkBuildEnv P) (i : Inputs) (good : Counts → Prop) (rank : Counts → Nat) :
    Prop where
  start : good (0,0)
  budget : rank (0,0) < 8
  extend : ∀ n, good n → ∃ b, attempt env i n = .ok b ∧
    (¬ needed b ≤ n → good (n ⊔ needed b) ∧ rank (n ⊔ needed b) < rank n)

variable {good : Counts → Prop} {rank : Counts → Nat}

theorem Ranked.loop (h : Ranked env i good rank) (xs : List Nat) (prev n : Counts)
    (hn : good n) (ht : rank n < xs.length) :
    ∃ k b, good k ∧ attempt env i k = .ok b ∧ needed b ≤ k ∧
      xs.foldlM (reserveStep Features.solidity env i 31) (waiting i prev n) = .ok (ready i k b) := by
  induction xs generalizing prev n with
  | nil => simp at ht
  | cons j xs ih =>
    obtain ⟨b,hb,next⟩ := h.extend n hn
    rw [List.foldlM_cons,step hb]
    split
    · exact ⟨n,b,hn,hb,by assumption,remaining_ok ..⟩
    · rename_i hbad
      obtain ⟨hgood,hlt⟩ := next hbad
      exact ih n _ hgood (by simpa using Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ ht))

theorem Ranked.reserved (h : Ranked env i good rank) :
    ∃ n b, good n ∧ attempt env i n = .ok b ∧ needed b ≤ n ∧
      (List.range 8).foldlM (reserveStep Features.solidity env i 31) ⟨base i,0,0,none⟩ =
        .ok (ready i n b) := by
  have hl : rank (0,0) < (List.range 8).length := by rw [List.length_range]; exact h.budget
  simpa only [waiting,zeroed_empty] using h.loop (List.range 8) (0,0) (0,0) h.start hl

theorem Ranked.generated (h : Ranked env i good rank) (s : Standard env) (v : Valid i) :
    ∃ n b, good n ∧ attempt env i n = .ok b ∧ needed b ≤ n ∧
      generateVk (P := pairingC) Features.solidity env Release.Pinned.codecs i =
        .ok (qvm i n b) := by
  obtain ⟨n,b,hn,hb,hfit,hr⟩ := h.reserved
  refine ⟨n,b,hn,hb,hfit,?_⟩
  have hl : (base i).constants.length = 31 := header_length i
  simp only [generateVk,base_ok v,bind,Except.bind,hl]
  erw [hr]
  exact finalize s hb hfit


end Vk

#assert_axioms Vk.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.remaining_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Ranked.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Ranked.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Ranked.generated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

