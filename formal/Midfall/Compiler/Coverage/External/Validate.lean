import Midfall.Compiler.Coverage.External.Progress
import Midfall.Compiler.Coverage.External.Caller

/-! Complete validation of a companion evaluator and its generated STATICCALL site. -/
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

open Evaluator (renderWith generated checkSource checkMath offset spanWords)
variable {D : Direct.Structured.Bindings} {O : Direct.Structured.Output}

/-- Facts about the final rendered evaluator, all obtained from the lowered layout. -/
structure WindowReady (z : Flow.Site) (o : CertOut) (D : Direct.Structured.Bindings)
    (ext : QuotientExternal) (a : PlannedQuotient) : Prop where
  bounds : Bounds z o.out.plan ext
  resolved : o.out.model.quotientExternal = some ext
  selected : o.out.plan.quotient = some a
  sorted : o.out.plan.sortedSimple.length ≤ z.s.simple
  distinct : o.out.plan.sortedSimple.Nodup
  simple : z.s.simple ≤ 128
  fields : D.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length)
  limit : offset o.out.plan + 32*spanWords a ≤ o.out.plan.vk.len

theorem validate (h : WindowReady z o D ext a) (ho : Origin z o.out.plan cfg)
    (hu : z.edge < 2^210)
    (src : checkSource (renderWith o ext a) (generated o ext a) = true)
    (math : checkMath 1024 vk o D O a = true)
    (hr : Replayable o D a) :
    Evaluator.check 1024 vk o D O ext (renderWith o ext a) = true := by
  have hshell : Evaluator.checkShell 1024 o ext a (renderWith o ext a) = true :=
    by
      simp only [Evaluator.checkShell,Bool.and_eq_true]
      unfold Evaluator.generated at src
      exact ⟨src,body h.bounds ho hu h.sorted h.simple h.fields h.limit hr⟩
  rw [Evaluator.check,h.selected]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨Evaluator.uses_iff.mpr h.resolved,h.bounds.magic,h.distinct,
    includes h.bounds ho h.fields h.limit⟩,hshell⟩,math⟩

theorem evaluate (fuel : Nat) (hd : q.Denotes (.external pin) gi)
    (hf : Planned q b cs k cfg B) (hp : Decider.Plan gi .qvm B)
    (h : WindowReady (Flow.site q b cs k B) B.base.output B.reads ext a)
    (src : checkSource (renderWith B.base.output ext a) (generated B.base.output ext a) = true)
    (math : checkMath 1024 gi.vk B.base.output B.reads B.pieces a = true)
    (hr : Replayable B.base.output B.reads a) :
    Decider.evaluate fuel gi B (.pinned ext pin (renderWith B.base.output ext a)) = true := by
  have hs := Decider.selected (choose (B := B) h.resolved h.selected pin)
  have hc := linked hf hd hp hs
  have hb := validate h hf.origin hf.edge_cap src math hr
  have hcall := caller_checked hc h.resolved rfl hp.constants
  have hm := placed hc hp.slots h.bounds hf.origin h.sorted
  simp only [Decider.evaluate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hc,⟨hb,hcall⟩,hm⟩

end External


#assert_axioms External.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.evaluate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
