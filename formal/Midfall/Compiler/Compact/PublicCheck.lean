import Midfall.Compiler.Compact.Public
import Midfall.Compiler.Decider.Assemble

/-! Transport input admission, memory layout and generated key checks
to an attested public point. The VK header still validates all accumulator
parameters. The negative G2 slot is compared directly to the point bytes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance publicCheckG₁ : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance publicCheckG₂ : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Public

variable {q : Public} {a : Sums G₁z} {s : G2fold}


open Midfall.LoweringV3
open Solidity (Bundle Artifact Slots)

def checkPayload (q : Public) (o : CertOut) : Bool :=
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
  rw [Ceremony.Point.neg_eq (p := q.point) hs]
  rfl

theorem environment_eq (q : Public) (s : G2fold) (o : CertOut) :
    environmentCheck (renderOf q.context o) = environmentCheck (renderOf (q.model s) o) := by
  apply Bool.eq_iff_iff.mpr
  refine (environmentCheck_iff _).trans (Iff.trans ?_ (environmentCheck_iff _).symm)
  constructor <;> intro h <;>
    exact ⟨h.modulus,h.truncWidth,h.domainN,h.baryWeight,h.omegaInvMul,h.omegaOrder,
      h.negLagranges,rfl,rfl,h.vkDigestWord⟩

def fits (q : Public) (art : Artifact) : Bool :=
  let o := art.output
  let R := renderOf q.context o
  environmentCheck R && q.checkPayload o && layoutCheck R && wireCheck R &&
    decide (callSize R < 2^36) && decide (Solidity.consistent q.context art) &&
    decide (Slots o) && decide (o.out.plan.vk.len < 2^200) &&
    decide (o.out.model.accFixedBases = []) && decide (o.out.model.embeddedVk.isNone = true)

theorem fits_eq (hs : q.Represents s) (art : Artifact) :
    q.fits art = Decider.fits (q.model s) art := by
  unfold fits
  dsimp only
  rw [environment_eq q s,checkPayload_eq hs]
  rfl

theorem admit_eq (q : Public) (s : G2fold) (t : Decider.Target) :
    Decider.admitInput q.context t = Decider.admitInput (q.model s) t := rfl

theorem assemble_eq (q : Public) (s : G2fold) (art : Artifact) :
    Decider.assemble q.context art = Decider.assemble (q.model s) art := rfl

end Public

#assert_axioms Public.checkPayload_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.environment_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.fits_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.admit_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.assemble_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact

