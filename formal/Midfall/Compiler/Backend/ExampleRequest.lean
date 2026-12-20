import Midfall.Compiler.Backend.ExampleCalls
import Midfall.Compiler.Backend.Witness

/-!
Canonical request, setup and opposite native verdicts for the toy circuit.
The public scalar and the public point have distinct serializations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance excellModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance excellModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example
open Solidity


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

def request : Release.Pinned.Request :=
  { key := vk,basis := srs.gLagrange, sG2 := srs.sG2, instances := 1 }

theorem request_eq : request.input = input := rfl

def publicPoint : Ceremony.Point :=
  ⟨(g2foldFrame request.sG2).val,Ceremony.readG2_point request.sG2⟩

theorem point_bytes : publicPoint.bytes = g2foldToEip request.sG2 := rfl

theorem circuit : Coverage.Circuit vk 1 := (Coverage.circuit_iff _ _).mp (by decide +kernel)

theorem setup : Coverage.Setup vk srs.gLagrange srs.sG2 :=
  ⟨by decide +kernel,coherent.sum,coherent.pairing⟩

theorem qvm_advertised : Coverage.BaseAdvertised .qvm request := by
  apply Coverage.base_iff.mp
  refine ⟨?_,setup⟩
  exact Bool.and_eq_true_iff.mpr ⟨(Coverage.circuit_iff _ _).mpr circuit,rfl⟩

theorem direct_advertised : Coverage.BaseAdvertised .direct request :=
  qvm_advertised.change trivial

theorem optimized_advertised : Coverage.BaseAdvertised (.optimized {}) request :=
  qvm_advertised.change (by decide +kernel)

def samples : Backend.Sample.Inputs :=
  ⟨proof 1,proof g1zGen,#[0],(packet 1).getD Bytes.empty,(packet g1zGen).getD Bytes.empty⟩

theorem pair : Backend.Sample.Pair request samples := by
  obtain ⟨g,b,hg,hb,h⟩ := packets
  refine ⟨rfl,?_,accepted,changed_opening,?_⟩
  · simpa only [samples,hg,hb,Option.getD_some] using h.distinct
  intro fuel t a hbuild
  have he (π : G₁z) (cd : Bytes) (hc : packet π = some cd) :
      a.encode request.input (proof π) #[0] = .ok cd := by
    have eq : packet π = (a.encode request.input (proof π) #[0]).toOption := by
      have hl : callLayout input = some a.out.out.plan.proofLayout := (Codegen.correct hbuild).layout
      simp only [packet,hl,env_eq,Option.bind_eq_bind,Option.bind_some]
      rfl
    rw [eq] at hc
    cases hf : a.encode request.input (proof π) #[0] with
    | ok bs => rw [hf] at hc; cases hc; rfl
    | error e => rw [hf] at hc; cases hc
  simp only [samples,hg,hb,Option.getD_some]
  exact ⟨he _ _ hg,he _ _ hb⟩

theorem from_build {t : Codegen.Target} {fuel : Nat} {a : Release.Artifact}
    (ht : Coverage.Legal (Coverage.inlineTarget t))
    (h : Codegen.generate fuel input t = some a) :
    Backend.Sample.Complete request samples publicPoint t fuel :=
  Backend.Sample.both (qvm_advertised.change ht) pair point_bytes h

#assert_axioms qvm_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms from_build [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
