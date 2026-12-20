import Midfall.Compiler.Coverage.External.Links

/-! The evaluator is rendered independently of its own runtime commitment and re-rendered identically. -/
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

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

theorem pin_independent (o : CertOut) (ext : QuotientExternal) (a : PlannedQuotient) :
    Evaluator.renderWith (Decider.unpinned o) ext a = Evaluator.renderWith o ext a := by
  kernel_rfl

theorem companion (hb : Flow.Built gi o) (hf : gi.flags.externalQuotient = true) :
    ∃ ext, o.out.model.quotientExternal = some ext ∧
      o.out.plan.quotientExternalFrame = .ok ext := by
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp ((is_external hb).trans hf)
  obtain ⟨r,hr,hm⟩ := (Syntax.assembly hb).rendering
  exact ⟨e,he,Flow.external_frame hr (hm.external.symm.trans he)⟩

theorem choose (he : B.base.output.out.model.quotientExternal = some ext)
    (hp : B.base.output.out.plan.quotient = some a) (pin : Evaluator.Pin) :
    Decider.select B (.external pin) =
      some (.pinned ext pin (Evaluator.renderWith B.base.output ext a)) := by
  have h : Evaluator.render B.base.output = some (Evaluator.renderWith B.base.output ext a) := by
    unfold Evaluator.render
    rw [he,hp]
    rfl
  have hu : Evaluator.render (Decider.unpinned B.base.output) =
      some (Evaluator.renderWith B.base.output ext a) := by
    unfold Evaluator.render
    rw [← pin_independent]
    change (B.base.output.out.model.quotientExternal.bind fun d =>
      B.base.output.out.plan.quotient.bind fun q =>
        some (Evaluator.renderWith (Decider.unpinned B.base.output) d q)) = _
    rw [he,hp]; rfl
  simp only [Decider.select,he,hu,h,decide_true,ite_true,bind,pure,Option.bind]

theorem literal (B : Solidity.Bundle) :
    Decider.select B .qvm = some .literal ∧ Decider.select B .direct = some .literal :=
  ⟨rfl,rfl⟩

theorem select (hd : q.Denotes (.external pin) gi) (hr : Relative.Routed gi b cs B) :
    ∃ ext a, B.base.output.out.model.quotientExternal = some ext ∧
      B.base.output.out.plan.quotientExternalFrame = .ok ext ∧
      B.base.output.out.plan.quotient = some a ∧
      Decider.select B (.external pin) =
        some (.pinned ext pin (Evaluator.renderWith B.base.output ext a)) := by
  obtain ⟨ext,he,hf⟩ := companion (Flow.built (Decider.planned hr.planned).lowered)
    (by rw [hd.fields.2.2]; rfl)
  obtain ⟨_,_,_,_,a,_,_,_,_,hu,_⟩ := hr.payload
  exact ⟨ext,a,he,hf,hu.selected.quotient,choose he hu.selected.quotient pin⟩

end External


#assert_axioms External.pin_independent [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.companion [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.choose [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.select [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
