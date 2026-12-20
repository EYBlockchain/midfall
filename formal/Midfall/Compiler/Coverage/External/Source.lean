import Midfall.Compiler.Coverage.External.Arrange
import Midfall.Compiler.Coverage.SyntaxEvalCert

/-! Verify the exact auxiliary Solidity file emitted by the arithmetic planner. -/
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

open Evaluator (compactModel renderWith checkSource stream)

theorem source (h : Assembly q t gi b cs cfg B)
    (hr : Relative.Routed gi b cs B)
    (hw : WindowReady (here q gi b cs B) B.base.output B.reads ext a) :
    checkSource (renderWith B.base.output ext a) (Evaluator.generated B.base.output ext a) =
      true := by
  have hp : Syntax.Published gi (.qvm B.base.output) := hr.mode ▸ h.published
  exact Syntax.Eval.check hp (by rw [h.denotes.fields.2.2]; rfl)
    (ports hw.bounds h.planned.origin hw.sorted hw.simple h.planned.edge_cap)
    (frame_bound h hw.bounds)
    (includes hw.bounds h.planned.origin hw.fields hw.limit).region
    (surface h hr hw.selected).1

theorem compiled (f : Nat) (h : Assembly q (.external pin) gi b cs cfg B)
    (hr : Relative.Routed gi b cs B)
    (hw : WindowReady (here q gi b cs B) B.base.output B.reads ext a)
    (hm : Evaluator.checkMath 1024 gi.vk B.base.output B.reads B.pieces a = true)
    (ha : Replayable B.base.output B.reads a) :
    Decider.select B (.external pin) = some (.pinned ext pin (renderWith B.base.output ext a)) ∧
    Decider.evaluate f gi B (.pinned ext pin (renderWith B.base.output ext a)) = true :=
  ⟨choose hw.resolved hw.selected pin,
    evaluate f h.denotes h.planned h.plan hw (source h hr hw) hm ha⟩

end External


#assert_axioms External.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.compiled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
