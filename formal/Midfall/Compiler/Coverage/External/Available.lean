import Midfall.Compiler.Coverage.External.Source
import Midfall.Compiler.Coverage.Legacy.Active
import Midfall.Compiler.Coverage.Vm.Span

/-! Pin-independent path selection and the generated evaluator's exact read window. -/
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




/-- The arithmetic and evaluator work that remains necessary for final inspection.
The test pin is never used in either the result or the final flags. -/
structure Available (fuel : Nat) (q : Input) (pin : Evaluator.Pin) (gi : DeciderRequest.Model)
    (b : Nat) (cs : Array Nat) (rel : Bool) (B : Bundle) (cfg : VerifierMemoryLayoutConfig)
    (ext : QuotientExternal) (a : PlannedQuotient) : Prop where
  plan : Decider.plan (P := pairingC) gi .qvm rel = some B
  mode : B.base = .qvm B.base.output
  assembly : Assembly q (.external pin) gi b cs cfg B
  select : Decider.select B (.external pin) =
    some (.pinned ext pin (renderWith B.base.output ext a))
  valid : Decider.evaluate fuel gi B (.pinned ext pin (renderWith B.base.output ext a)) = true
  bounds : Bounds (here q gi b cs B) B.base.output.out.plan ext

theorem positive (fuel : Nat) (h : Advertised (.external pin) q)
    (hd : q.Denotes (.external pin) gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Payload.Space gi.cfg.numInstances)
    (hs : Payload.Sites gi.vk b cs) {job : Decider.Build}
    (ht : Decider.probe (P := pairingC) gi = some job) :
    ∃ B cfg ext a, Available fuel q pin gi b cs false B cfg ext a := by
  obtain ⟨ht,hr⟩ := Option.filter_eq_some_iff.mp ht
  obtain ⟨ext,a,hsample⟩ := Legacy.sample ht (of_decide_eq_true hr)
  obtain ⟨B,cfg,hp,hm,ha,hv,hc,hb⟩ := Legacy.active fuel h hd hi hn hs hsample
  exact ⟨B,cfg,ext,a,hp,hm,ha,hv,hc,hb⟩

theorem window (h : Assembly q (.external pin) gi b cs cfg B)
    (hr : Relative.Routed gi b cs B) :
    ∃ ext a, WindowReady (here q gi b cs B) B.base.output B.reads ext a := by
  obtain ⟨ext,a,he,hf,ha,_⟩ := select h.denotes hr
  refine ⟨ext,a,ready h hr he hf ha ?_⟩
  obtain ⟨_,_,_,_,_,_,hw,_,_,hu,_⟩ := hr.payload
  obtain rfl := Option.some.inj (ha.symm.trans hu.selected.quotient)
  exact hw.span hu.selected

end External

#assert_axioms External.positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.window [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
