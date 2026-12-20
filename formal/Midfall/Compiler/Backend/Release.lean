import Midfall.Compiler.Backend.Alignment
import Midfall.Compiler.Acceptance
import Midfall.Compiler.Constructor.Certificate

/-!
Specialization of the source-level deployment and acceptance theorems
to the actual G₁z, G2fold and G₁z carriers. All abstract precompile,
codec, and gas conditions are discharged here. No verifier, plan, or
certificate is trusted as an input.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


/-- The same concrete product and gas observation are used for
construction, all native inputs, and all caller-supplied byte strings. -/
structure Certificate (gi : Input) (b : Bundle) (world : ExecEnv) (addr : U256) : Prop where
  deployment : Constructor.Deployment gi b product gas world addr
    (Constructor.context b.base.output world addr)
  native : ∀ π u, u.size = gi.cfg.numInstances →
    (Native gi π u ↔ ∃ cd, LoweringV3.calldataOfV3 (renderOf gi b.base.output) π u = .ok cd ∧
      SourceYes (callsOf product) gas (b.stamped gi).1
        (Constructor.context b.base.output world addr) cd)
  preimage : ∀ cd, SourceYes (callsOf product) gas (b.stamped gi).1
      (Constructor.context b.base.output world addr) cd ↔
    ∃ π u, u.size = gi.cfg.numInstances ∧
      LoweringV3.calldataOfV3 (renderOf gi b.base.output) π u = .ok cd ∧ Native gi π u
  runtime : ∀ cd, Runtime.Method cd →
    let C := Constructor.context b.base.output world addr
    Exact (fresh C.world cd) (Run (callsOf product) gas (b.stamped gi).1 C cd)
      (LeanAccepts (renderOf gi b.base.output) keccak256 cd)

variable {gi : Input} {m : Mode} {fuel : ℕ} {b x y : Bundle}
  {world : ExecEnv} {addr : U256}

theorem certify (h : Released fuel (install gi) m b)
    (hw : world.callvalue = 0) (ha : addr.toNat < 2^160) :
    Certificate (install gi) b world addr := by
  have d := Constructor.deploy h.toStamped h.constructorValid
    (product := product) holds functional hw ha
  exact ⟨d, h.native holds codec functional d.value d.key,
    h.preimage holds codec functional d.value d.key,
    fun _ hm => h.runtime holds codec functional hm d.value d.key⟩

theorem single (h : release fuel (install gi) m = some b) :
    Certificate (install gi) b {} 0x100 :=
  certify (release_sound h) rfl (by decide)

/-- Concrete equal acceptance for two deployments at arbitrary valid key
addresses. The constructor also certifies the appropriate key in each world. -/
theorem pair (h : releasePair fuel (install gi) = some (x,y))
    (hw : world.callvalue = 0) {a₁ a₂ : U256}
    (ha : a₁.toNat < 2^160) (hb : a₂.toNat < 2^160) :
    Certificate (install gi) x world a₁ ∧ Certificate (install gi) y world a₂ ∧
    ∀ cd, SourceYes (callsOf product) gas (x.stamped (install gi)).1
        (Constructor.context x.base.output world a₁) cd ↔
      SourceYes (callsOf product) gas (y.stamped (install gi)).1
        (Constructor.context y.base.output world a₂) cd := by
  obtain ⟨hx,hy,hi⟩ := releasePair_sound h
  have cx := certify hx hw ha
  have cy := certify hy hw hb
  refine ⟨cx, cy, fun cd => ?_⟩
  rw [hx.raw holds codec functional cx.deployment.value cx.deployment.key,
    hy.raw holds codec functional cy.deployment.value cy.deployment.key]
  exact (same_calls _ hi).2 cd

theorem both (h : releasePair fuel (install gi) = some (x,y)) :
    Certificate (install gi) x {} 0x100 ∧ Certificate (install gi) y {} 0x101 :=
  let p := pair h (world := {}) rfl (a₁ := 0x100) (a₂ := 0x101) (by decide) (by decide)
  ⟨p.1, p.2.1⟩

#assert_axioms certify [propext, Classical.choice, Quot.sound] native []
#assert_axioms single [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms both [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend
