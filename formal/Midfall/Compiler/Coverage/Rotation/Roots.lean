import Midfall.Compiler.Coverage.Pcs.NativeWidth
import Midfall.Compiler.Coverage.Rotation.Profile
import Midfall.LoweringV3.RotationInjectivity

/-! Exact correspondence between signed rotation residues and native field elements. -/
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

namespace Rotation

variable {b : Nat} {cs : Array Nat} {j u : Int}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


theorem unit_order (h : Domain vk) :
    orderOf (Units.mk0 vk.domain.omega h.order.ne_zero) = vk.domain.n := by
  have ho := h.order
  rw [h.size]
  refine (orderOf_eq_iff ho.pos).mpr ⟨?_,?_⟩
  · apply Units.ext
    simpa using ho.pow_eq_one
  · intro m hlt hp he
    apply ho.pow_ne_one hp hlt
    simpa using congrArg (fun x : (Fr r)ˣ => (x : Fr r)) he

/-- Restrict rotation injectivity to the actual query exponents. The
global implication over all integers would fail for every finite domain. -/
theorem iff_mod (h : Domain vk) (j u : Int) :
    Pcs.point vk j = Pcs.point vk u ↔ j % vk.domain.n = u % vk.domain.n := by
  let z := Units.mk0 vk.domain.omega h.order.ne_zero
  have ho : orderOf z = vk.domain.n := unit_order h
  have hz : (z ^ j = z ^ u) ↔ j ≡ u [ZMOD (vk.domain.n : Int)] := by
    rw [zpow_eq_zpow_iff_modEq,ho]
  rw [Pcs.point,Pcs.point,LoweringV3.rotateOmega_eq_mul_zpow _ _ _ h.inverse h.order.ne_zero,
    LoweringV3.rotateOmega_eq_mul_zpow _ _ _ h.inverse h.order.ne_zero,one_mul,one_mul]
  change _ ↔ j ≡ u [ZMOD (vk.domain.n : Int)]
  rw [← hz]
  exact ⟨fun e => Units.ext (by simpa [z] using e),fun e => by
    simpa [z] using congrArg (fun x : (Fr r)ˣ => (x : Fr r)) e⟩

theorem distinct {ys : List Int} (h : Domain vk) (hs : Separated vk.domain.n ys) :
    Pcs.Scan.Distinct ys (Pcs.point vk) :=
  fun i hi j hj he => hs i hi j hj ((iff_mod h i j).mp he)

end Rotation


#assert_axioms Rotation.unit_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.iff_mod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.distinct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
