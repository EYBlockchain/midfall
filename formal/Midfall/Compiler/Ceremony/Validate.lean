import Midfall.Compiler.Ceremony.Generate

/-! Exact checks on the public specialization. The only payload slot
requiring a new data source is the negative G2 slot. Every other field
and every original check is retained. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul (blsR)
open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

namespace Input

variable {q : Input} {s : G2fold}

open Midfall.LoweringV3

def checkPayload (q : Input) (o : CertOut) : Bool :=
  let z := renderOf q.context o
  headerCheck z &&
  decide (11 ≤ z.pv.vk.constants.length) &&
  decide (vkG1Words z.pv vkG1BaseSlot = z.E.g1.toEip g1zGen) &&
  decide (vkG2Words z.pv vkG2BaseSlot = z.encG2 (g2foldExp 1)) &&
  decide (vkG2Words z.pv vkNegSG2BaseSlot = q.point.neg) &&
  decide (z.pv.vk.fixedComms.map LoweringV3.g1WordsBytes =
    z.vk.fixedCommitments.toList.map z.E.g1.toEip) &&
  decide (z.pv.vk.permutationComms.map LoweringV3.g1WordsBytes =
    z.vk.permutation.commitments.toList.map z.E.g1.toEip)

theorem checkPayload_eq (hs : q.Represents s) (o : CertOut) :
    q.checkPayload o = payloadCheck (renderOf (q.model s) o) := by
  unfold checkPayload
  rw [Point.neg_eq hs]
  rfl

theorem environment_eq (q : Input) (s : G2fold) (o : CertOut) :
    environmentCheck (renderOf q.context o) = environmentCheck (renderOf (q.model s) o) := by
  apply Bool.eq_iff_iff.mpr
  refine (environmentCheck_iff _).trans (Iff.trans ?_ (environmentCheck_iff _).symm)
  constructor <;> intro h <;>
    exact ⟨h.modulus,h.truncWidth,h.domainN,h.baryWeight,h.omegaInvMul,h.omegaOrder,
      h.negLagranges,rfl,rfl,h.vkDigestWord⟩

def checkDirect (q : Input) (p : Direct.Product) : Bool :=
  let o := p.result
  let gi := q.context
  let z := renderOf gi o
  profileCheck gi && metadataCheck gi && environmentCheck z && q.checkPayload o &&
    layoutCheck z && wireCheck z && decide (callSize z < 2^36) &&
    decide (Direct.Specific p) && Vm.arities q.key o.out.plan

theorem checkDirect_eq (hs : q.Represents s) (p : Direct.Product) :
    q.checkDirect p = Direct.validate (q.model s) p := by
  unfold checkDirect
  dsimp only
  rw [checkPayload_eq hs,environment_eq q s]
  rfl

def checkVM (q : Input) (fuel : Nat) (o : CertOut) : Bool :=
  let gi := q.context
  let z := renderOf gi o
  profileCheck gi && metadataCheck gi && q.vmCounts && stackCheck o &&
    layoutCheck z && decide (callSize z < 2^36) && environmentCheck z &&
    q.checkPayload o && programChecks fuel z

theorem checkVM_iff (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (o : CertOut) :
    q.checkVM fuel o = true ↔ AdmittedVm fuel (q.model s) o := by
  unfold checkVM
  dsimp only
  rw [checkPayload_eq hs,environment_eq q s,vmCounts_eq hτ hs]
  simp only [AdmittedVm,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl

end Input

#assert_axioms Input.checkPayload_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.environment_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.checkDirect_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.checkVM_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

