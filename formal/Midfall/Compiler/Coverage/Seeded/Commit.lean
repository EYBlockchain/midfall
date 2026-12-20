import Midfall.Compiler.Coverage.Seeded.Basis

/-! Connect interpolation to the generator's exact left folds, including the original mutable ω-power traversal. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Seeded
open Finset
variable {ω τ : Fr r} {j k : ℕ}
set_option maxHeartbeats 850000
set_option maxRecDepth 4096



section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

theorem group_sum (f : ℕ → Fr r) (g : G) (m : ℕ) :
    ((List.range m).map fun j => gsmul (f j) g).foldl (· * ·) 1 =
      gsmul (∑ j ∈ Finset.range m, f j) g := by
  induction m with
  | zero => rw [Finset.sum_range_zero,gsmul_zero]; rfl
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,ih,Finset.sum_range_succ,gsmul_add]
    rfl

theorem group_power (f : ℕ → Fr r) (g : G) (m : ℕ) (ω : Fr r) (i : ℕ) :
    srsTauCommitment ((List.range m).map fun j => gsmul (f j) g) (ω^i) =
      gsmul (∑ j ∈ Finset.range m, (ω^j)^i * f j) g := by
  induction m with
  | zero => rw [Finset.sum_range_zero,gsmul_zero]; rfl
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,Compact.tau_snoc,
      ih,List.length_map,List.length_range,Finset.sum_range_succ,gsmul_add,
      ← gsmul_mul_gsmul,pow_right_comm ω i m]
end

local instance seededPrime : PrimeOrderWith G₁z r := primeOrderZ

theorem total (h : orderExactly ω n) (hs : (n : Fr r) ≠ 0) (τ : Fr r) :
    (basis n ω τ).foldl (· * ·) 1 = g1zGen := by
  erw [basis,group_sum (lagrange n ω τ) g1zGen n,sum h hs,gsmul_one]

theorem power (h : orderExactly ω n) (hi : i < n) (hs : (n : Fr r) ≠ 0) (τ : Fr r) :
    srsTauCommitment (basis n ω τ) (ω ^ i) = gsmul (τ^i) g1zGen := by
  erw [basis,group_power (lagrange n ω τ) g1zGen n ω i,at_power h hi hs]

theorem linear (h : orderExactly ω n) (hi : 1 < n) (hs : (n : Fr r) ≠ 0) (τ : Fr r) :
    srsTauCommitment (basis n ω τ) ω = gsmul τ g1zGen := by
  simpa only [pow_one] using power h hi hs τ

end Seeded


#assert_axioms Seeded.group_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.group_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.linear [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
