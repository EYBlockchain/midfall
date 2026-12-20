import Midfall.Compiler.Coverage.Pcs.NativeWidth
import Midfall.Compiler.Backend.ExampleRequest
import Midfall.Compiler.Codegen.Build
import Midfall.Compiler.Coverage.LimitsV1

/-! Independent key-shape tests for the fixed-width native opening layout. -/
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

namespace SitesV1

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

open Backend.Example (vk gate cs request setup)

def atSite (r' : Rotation) (i : Nat) (qs : Array (Column × Rotation)) : Pinned.Request :=
  let g := { gate with polys := #[Expression.product
      (Expression.fixed { index := some 0, columnIndex := 0, rotation := .cur })
      (Expression.sum
        (Expression.advice { index := some 0, columnIndex := 0, rotation := .cur, phase := ⟨0⟩ })
        (Expression.advice { index := some i, columnIndex := 0, rotation := r', phase := ⟨0⟩ }))] }
  { request with key := { Backend.Example.vk with cs := { cs with gates := #[g],adviceQueries := qs } } }

def only : Pinned.Request :=
  atSite .cur 0 #[({ index := 0, columnType := Any.adviceFirst }, Rotation.cur)]

def wrap : Pinned.Request :=
  atSite (.value 8) 1 #[({ index := 0, columnType := Any.adviceFirst }, Rotation.cur),
    ({ index := 0, columnType := Any.adviceFirst }, Rotation.value 8)]

theorem refused (h : NativeSchedule.pointSetCount? x.key = none) (budget : Nat) :
    Codegen.generate budget x.input c = none := by
  cases hc : Codegen.generate budget x.input c with
  | none => rfl
  | some a =>
    have ha := (Codegen.typed hc).2.2
    have hv : NativeSchedule.pointSetCount? x.input.vk = none := h
    unfold Solidity.callLayout at ha
    cases he : ConstraintSystemMeta.new Features.solidity x.input.vk.cs x.input.cfg.numCommittedInstances <;>
      simp [he,hv, Except.toOption,Option.bind_eq_bind,Option.bind] at ha

theorem only_valid : BaseAdvertised .qvm only :=
  ⟨(circuit_iff _ _).mp (by decide +kernel),⟨setup.full,setup.sum,setup.equation⟩,trivial⟩

theorem wrap_valid : BaseAdvertised .qvm wrap :=
  ⟨(circuit_iff _ _).mp (by decide +kernel),⟨setup.full,setup.sum,setup.equation⟩,trivial⟩

theorem only_site : NativeSchedule.pointSetCount? only.key = none := by decide +kernel

theorem wrap_site : NativeSchedule.pointSetCount? wrap.key = none := by decide +kernel

end SitesV1


#assert_axioms SitesV1.refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms SitesV1.only_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms SitesV1.wrap_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms SitesV1.only_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms SitesV1.wrap_site [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
