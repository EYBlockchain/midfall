import Midfall.Compiler.Coverage.Rotation.Roots
import Midfall.Compiler.Production.Downsize

/-! Interpolation of every retained monomial, without enumerating a million basis points in a proof term. -/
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



/-- j-th Lagrange polynomial evaluated at τ, as a finite inverse DFT. -/
noncomputable def lagrange (n : ℕ) (ω τ : Fr r) (j : ℕ) : Fr r :=
  (∑ k ∈ Finset.range n, τ ^ k * ((ω ^ k)⁻¹) ^ j) / (n : Fr r)

theorem orthogonal (h : orderExactly ω n) (hi : i < n) (hk : k < n) :
    (∑ j ∈ Finset.range n, (ω ^ i * (ω ^ k)⁻¹) ^ j) =
      if k = i then (n : Fr r) else 0 := by
  have hn := pow_ne_zero k h.ne_zero
  by_cases hk' : k = i
  · subst k
    simp [mul_inv_cancel₀ hn]
  · have hx : ω^i * (ω^k)⁻¹ ≠ 1 :=
      fun he => hk' ((h.pow_inj_on hi hk).mp ((mul_inv_eq_one₀ hn).mp he)).symm
    have hp : (ω^i * (ω^k)⁻¹)^n = 1 := by
      rw [mul_pow,inv_pow,pow_right_comm,pow_right_comm ω k n,h.pow_eq_one,
        one_pow,one_pow,inv_one,mul_one]
    rw [geom_sum_eq hx,hp,sub_self,zero_div,if_neg hk']

theorem at_power (h : orderExactly ω n) (hi : i < n) (hs : (n : Fr r) ≠ 0) (τ : Fr r) :
    (∑ j ∈ Finset.range n, (ω^j)^i * lagrange n ω τ j) = τ^i := by
  simp only [lagrange,mul_div_assoc',← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  have eq (k j : Nat) :
      (ω^j)^i * (τ^k * ((ω^k)⁻¹)^j) = τ^k * (ω^i * (ω^k)⁻¹)^j := by
    rw [mul_pow,pow_right_comm ω i j,mul_left_comm]
  simp only [eq,← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [orthogonal h hi hi,if_pos rfl,mul_div_cancel_right₀ _ hs]
  · intro k hk he
    rw [orthogonal h hi (Finset.mem_range.mp hk),if_neg he,mul_zero]
  · intro he
    exact (he (Finset.mem_range.mpr hi)).elim

theorem sum (h : orderExactly ω n) (hs : (n : Fr r) ≠ 0) (τ : Fr r) :
    (∑ j ∈ Finset.range n, lagrange n ω τ j) = 1 := by
  simpa only [pow_zero,one_mul] using at_power h h.pos hs τ

end Seeded


#assert_axioms Seeded.orthogonal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.at_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.sum [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
