import Midfall.Compiler.Coverage.External.Validate
import Midfall.Compiler.Coverage.Assembly
import Midfall.Compiler.Coverage.Vm.RuntimeConstants
import Midfall.Compiler.Coverage.SyntaxCompactConstants
import Midfall.Compiler.Coverage.Vm.Surface

/-! From the arithmetic compiler to the interpreter constants, evaluator frame and QVM source certificate. -/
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

open Pcs (needed)
open Evaluator (compactModel offset spanWords)

abbrev here (q : Input) (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (B : Bundle) :=
  Flow.site q b cs (needed (schedule gi.vk b cs)) B

theorem parameters (h : Assembly q t gi b cs cfg B)
    (hr : Relative.Routed gi b cs B) (a : PlannedQuotient) :
    Interpret.Constants B.base.output.out.plan (constTableOf B.base.output.out.model) ∧
    Interpret.Constants B.base.output.out.plan
      (constTableOf (compactModel B.base.output a).out.model) := by
  have hp : Syntax.Published gi (.qvm B.base.output) := hr.mode ▸ h.published
  have he : gi.flags.separate = true := by rw [h.denotes.fields.2.2]; rfl
  have hc := hp.compact he a
  have hj : B.base.extra = [] := by rw [hr.mode]; rfl
  have h1 := h.plan.constants.1
  rw [hj,List.append_nil] at h1
  have h2 := hc.1
  rw [List.append_nil] at h2
  exact ⟨Interpret.Constants.of_expected rfl h1,Interpret.Constants.of_expected rfl h2⟩

theorem surface (h : Assembly q t gi b cs cfg B)
    (hr : Relative.Routed gi b cs B) (ha : B.base.output.out.plan.quotient = some a) :
    let o := B.base.output
    let rep := Syntax.Qvm.replies o.out.plan B.pieces
    Syntax.Qvm.Certificate (partialCtxOfVerifier (compactModel o a).out.model) a.program rep ∧
      (gi.flags.externalQuotient = false →
        Syntax.Qvm.Certificate (partialCtxOfVerifier o.out.model) a.program rep) :=
  hr.payload.certificate h.frame.initial (by rw [h.denotes.fields.2.2]; rfl) ha
    h.plan.resolved h.plan.structured

theorem frame_bound (h : Assembly q t gi b cs cfg B)
    (hb : Bounds (here q gi b cs B) B.base.output.out.plan ext) :
    ext.frameLen < 2^128 := by
  have he := h.planned.initial.evals
  have hs := h.realized.short
  have ht := hb.stop
  rw [QuotientExternal.frameEnd,hb.start] at ht
  simp only [Flow.Site.t,here,Flow.site,Flow.ofInput,alignUp] at ht
  omega

theorem ready (h : Assembly q t gi b cs cfg B)
    (hr : Relative.Routed gi b cs B)
    (he : B.base.output.out.model.quotientExternal = some ext)
    (hf : B.base.output.out.plan.quotientExternalFrame = .ok ext)
    (ha : B.base.output.out.plan.quotient = some a)
    (hs : offset B.base.output.out.plan + 32 * spanWords a ≤ B.base.output.out.plan.vk.len) :
    WindowReady (here q gi b cs B) B.base.output B.reads ext a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_⟩ := hr.payload
  have hu' := hu.ready h.frame.initial
  refine ⟨bounds h.planned.origin ?_ (Except.ok.inj (hf.symm.trans hu'.wrapper)),he,ha,
    h.sorted,h.frame.distinct,h.simple,h.addresses,hs⟩
  rw [hu'.key,pn_offset]
  unfold here
  generalize hx : needed (schedule gi.vk b cs) = k
  rw [h.denotes.fields.1,h.denotes.fields.2.1]
  rfl

end External


#assert_axioms External.parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.surface [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.frame_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.ready [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
