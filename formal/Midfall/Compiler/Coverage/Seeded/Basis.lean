import Midfall.Compiler.Coverage.Seeded.Fourier

/-! The actual test basis. Relate the inverse DFT to the barycentric formula used by exporters away from domain roots. -/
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



/-- Representation used in test setup exports when τ is outside the domain. -/
def coefficient (n : Nat) (ω τ : Fr r) (j : Nat) : Fr r :=
  (τ^n - 1) * (n : Fr r)⁻¹ * ω^j / (τ - ω^j)

theorem geometric (h : orderExactly ω n) (fresh : τ ^ n ≠ 1) (j : Nat) :
    lagrange n ω τ j = coefficient n ω τ j := by
  have hw := pow_ne_zero j h.ne_zero
  have hn : (ω^j)^n = 1 := by rw [pow_right_comm,h.pow_eq_one,one_pow]
  have ne : τ ≠ ω^j := fun he => fresh (he ▸ hn)
  have hq : τ / ω^j ≠ 1 := fun e => ne ((div_eq_one_iff_eq hw).mp e)
  have hterm (k : Nat) : τ^k * ((ω^k)⁻¹)^j = (τ / ω^j)^k := by
    rw [div_pow,div_eq_mul_inv,inv_pow,pow_right_comm ω k j]
  simp only [lagrange,hterm]
  rw [geom_sum_eq hq,div_pow,hn,div_one,div_sub_one hw,div_div_eq_mul_div,coefficient]
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

noncomputable def basis (n : Nat) (ω τ : Fr r) : List G₁z :=
  (List.range n).map (fun j => gsmul (lagrange n ω τ j) g1zGen)

theorem off_domain (h : orderExactly ω n) (fresh : τ ^ n ≠ 1) :
    basis n ω τ =
      (List.range n).map (fun j => gsmul (coefficient n ω τ j) g1zGen) := by
  simp only [basis,geometric h fresh]

theorem length (n : Nat) (ω τ : Fr r) : (basis n ω τ).length = n := by
  rw [basis,List.length_map,List.length_range]

end Seeded


#assert_axioms Seeded.geometric [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.off_domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
