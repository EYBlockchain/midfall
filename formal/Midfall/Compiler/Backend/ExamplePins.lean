import Midfall.Compiler.Backend.ExampleSyntax

/-!
The offsets, table and fingerprints in both parsed headers agree with their generated models.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance pinsModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance pinsModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def pinned (o : CertOut) (z : Specific) (extra : Source.Table) : Bool :=
  let vk := o.out.plan.vk
  let hd := z.head
  decide (hd.payload = vk.len ∧ hd.runtime = vk.runtimeLen ∧
    hd.codehash = keyHash.toNat ∧ hd.buildId = buildId.toNat ∧
    hd.constants = exactRows (renderOf input o).pv o.out.model ++ extra ∧
    Source.Addresses o hd.constants)

private theorem pin {o : CertOut} {z : Specific} {extra : Source.Table}
    (m : Edition) (h : pinned o z extra = true) (hs : Seals o)
    (hp : Parameters (renderOf input o).pv o.out.model extra)
    (hc : Text.Simple (partialCtxOfVerifier o.out.model))
    (hr : Source.wellScoped (z.verifier m) = true) :
    Source.pins o (z.verifier m) := by
  simp only [pinned,decide_eq_true_eq] at h
  obtain ⟨hpayload,hruntime,hcode,hid,ht,ha⟩ := h
  have he : exactRows (renderOf input o).pv o.out.model =
      LoweringV3.expectedConsts (renderOf input o).pv o.out.model := by
    have he : keccak256 (renderOf input o).pv.vk.runtimeBytes = keyHash := hs.runtime
    delta exactRows LoweringV3.expectedConsts
    rw [hs.key,he]
    rfl
  have hv : o.out.model.embeddedVk = none := hc.embedded
  have hx : o.out.model.quotientExternal = none := hc.ext
  rw [he,←hp.1] at ht
  refine ⟨hpayload,hruntime,?_,?_,ht,Option.isNone_iff_eq_none.mpr hv,
    Option.isNone_iff_eq_none.mpr hx,hr,ha⟩
  · rw [expectedVkCodehashOf,hs.runtime]
    exact hcode
  · rw [hs.id]
    exact hid

private theorem q_data : pinned qOutput vm [] = true := by decide +kernel
private theorem d_data : pinned dOutput.result direct (directTable dOutput.build.layout) = true :=
  by decide +kernel

theorem q_pins (m : Edition) : Source.pins qOutput (vm.verifier m) :=
  pin m q_data (qSeals qOutput_gen) (qConfig qOutput_gen) q_simple (q_scope m)

theorem d_pins (m : Edition) : Source.pins dOutput.result (direct.verifier m) :=
  pin m d_data (dSeals dOutput_gen) (dConfig dOutput_gen) d_simple (d_scope m)

#assert_axioms q_pins [propext, Classical.choice, Quot.sound] native []
#assert_axioms d_pins [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
