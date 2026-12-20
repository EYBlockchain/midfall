import Midfall.Compiler.Coverage.Dimensions
import Midfall.Compiler.Public.Pinned

/-! A decidable profile expressed entirely on the key and instance count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

abbrev Key := VerifyingKey (Fr r) G₁z

variable {vk : Key} {n i : Nat}


structure Domain (v : Key) : Prop where
  k : v.domain.k ≤ 32
  wf : v.WellFormed Features.solidity
  order : orderExactly v.domain.omega (2^v.domain.k)
  inverse : v.domain.omegaInv * v.domain.omega = 1
  bary : v.domain.barycentricWeight = ((2^v.domain.k : ℕ) : Fr r)⁻¹

def domainOK (v : Key) : Bool :=
  decide (v.domain.k ≤ 32) && keyCheck v &&
  rootCheck v.domain.omega v.domain.k &&
  decide (v.domain.omegaInv * v.domain.omega = 1) &&
  decide (v.domain.barycentricWeight = ((2^v.domain.k : ℕ) : Fr r)⁻¹)

theorem domain_iff (v : Key) : domainOK v = true ↔ Domain v := by
  simp only [domainOK,Bool.and_eq_true,decide_eq_true_eq,keyCheck_iff,rootCheck_iff]
  exact ⟨fun ⟨⟨⟨⟨k,w⟩,o⟩,i⟩,b⟩ => ⟨k,w,o,i,b⟩,
    fun d => ⟨⟨⟨⟨d.k,d.wf⟩,d.order⟩,d.inverse⟩,d.bary⟩⟩

theorem Domain.size (h : Domain vk) : vk.domain.n = 2^vk.domain.k := h.wf.domainConsistent.1

theorem Domain.nz (_h : Domain vk) : ((2^vk.domain.k : ℕ) : Fr r) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ (by decide)

structure Circuit (v : Key) (n : Nat) : Prop where
  domain : Domain v
  queries : Queries v.cs
  terms : Nodes v.cs
  bounded : ∃ blind, Dimensions v.cs v.csDegree n blind

def circuitOK (v : Key) (n : Nat) : Bool :=
  domainOK v && queriesOK v.cs && decide (Nodes v.cs) &&
  match blindCount v.cs with
    | some b => dimensionsOK v.cs v.csDegree n b
    | none => false

theorem counts_iff (v : Key) (n : Nat) :
    (match blindCount v.cs with
    | some b => dimensionsOK v.cs v.csDegree n b
    | none => false) = true ↔ ∃ blind, Dimensions v.cs v.csDegree n blind := by
  constructor
  · split
    · exact fun h => ⟨_,(dimensionsOK_iff ..).mp h⟩
    · simp
  · rintro ⟨b,h⟩
    rw [h.blind.1]
    exact (dimensionsOK_iff ..).mpr h

theorem circuit_iff (v : Key) (n : Nat) : circuitOK v n = true ↔ Circuit v n := by
  simp only [circuitOK,Bool.and_eq_true,decide_eq_true_eq,domain_iff,queriesOK_iff,counts_iff]
  exact ⟨fun ⟨⟨⟨d,q⟩,t⟩,b⟩ => ⟨d,q,t,b⟩,
    fun h => ⟨⟨⟨h.domain,h.queries⟩,h.terms⟩,h.bounded⟩⟩

theorem Circuit.instances (h : Circuit vk n) : n < 2^31 :=
  h.bounded.elim fun _ b => b.publicSize

theorem Circuit.blinding (h : Circuit vk n) :
    ∃ b, vk.cs.blindingFactors = .ok b ∧ b < 2^31 := by
  obtain ⟨b,hb⟩ := h.bounded
  exact ⟨b,(blindCount_iff ..).mp hb.blind.1,hb.blind.2⟩


#assert_axioms domain_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Domain.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Domain.nz [propext, Classical.choice, Quot.sound] native []
#assert_axioms counts_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms circuit_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.instances [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.blinding [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
