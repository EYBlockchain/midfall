import Midfall.Compiler.Coverage.SyntaxStageReachDoor
import Midfall.Compiler.Coverage.Vm.PinnedCall

/-! The caller unpacks the unique returned answer from this evaluator, in the parsed verifier's main block. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)

namespace Invocation
open Decider
open Source (Body Verifier)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Lowering.Stage (Decoded SnapXcript)
open Solidity (top fresh)
open Weights (memory outVars)
open Direct (word)
open Backend (product gas)

variable {pin : Evaluator.Pin} {job : Decider.Build} {ver : Verifier} {C : Decider.Context}
    {addr : U256} {qe : Option U256} {cd src : Bytes}
    {s u s₀ : EvmState} {z : Decider.Variant}
    {V : Parser.Concrete} {alg : Solidity.LinearRead G₁z} {es : Direct.Terms r}

open DeciderRequest.Bootstrap (Rendered)
open Midfall.Yul.Bridge (Obs)
open Solidity (At mainBlock front)
variable {ext : Generator.QuotientExternal} {plan : Generator.PlannedQuotient}
    {resp : CallResponse} {o : Obs}


def callerBody (job : Decider.Build) (ext : Generator.QuotientExternal) (pin : Evaluator.Pin) :=
  Evaluator.caller job.out.out.plan ext (some pin)

theorem Door.response
    (h : Door gi job pin C addr cd ver V s alg es)
    (ev : PinnedCall.Evidence gi job pin C addr src s es ext plan resp o) :
    ∃ u, Open job C (mainBlock ver) V s (callerBody job ext pin) V u ∧
      Evaluator.Unpacked (Evaluator.ports job.out.out.plan ext) s u resp := by
  let c := sourceCalls product job.files C
  have hv : Evaluator.Valid (Evaluator.ports job.out.out.plan ext) resp :=
    ⟨ev.success,ev.answer.size,ev.answer.magic⟩
  exact Evaluator.caller_ok (Evaluator.Enabled.standard _ c gas) ev.certified.safe.fit
    h.evaluatedAt h.pinned ev.gas ((ev.call resp).mpr rfl) hv.accepted
    (top c gas (mainBlock ver))

theorem Door.split
    (h : Built fuel gi (.external pin) job ver)
    (rend : Rendered gi job pin src)
    (ev : PinnedCall.Evidence gi job pin C addr src s es ext plan resp o) :
    mainBlock ver = (entrance gi job.bundle ++ callerBody job ext pin) ++
      (Evaluator.linear job.out ++ Decider.suffix (job.render gi)) := by
  obtain ⟨ext',_,hz,hc,_⟩ := rend.checked
  have he : ext' = ext := Option.some.inj (hc.profile.symm.trans ev.certified.profile)
  subst ext'
  rw [h.source.second,hz]
  unfold program afterKey parsing afterRows Variant.code Evaluator.block
    entrance through readPart callerBody
  simp only [List.append_assoc]

theorem rawBounds (h : Built fuel gi t job ver) (raw : Raw gi job.out cd) :
    Solidity.Bounds cd := by
  have hm := raw_method h.engine.toFits raw
  obtain ⟨ms,iw,_,hd,_⟩ := raw
  apply Solidity.bounds_of_envelope (l := (renderOf gi job.out).plan.proofLayout)
    (n := (renderOf gi job.out).cfg.numInstances) _ hm.2
  by_contra hf
  rw [Stage.decodeCalldata_eq_raw,Stage.rawDecode,ite_eq_right hf] at hd
  cases hd

theorem acceptedAssembly (h : Built fuel gi t job ver)
    (hw : C.world.callvalue = 0) (raw : Raw gi job.out cd) :
    Decider.Run product gas job.files C cd o ↔
      ∃ x, assembly (sourceCalls product job.files C) gas ver C.authorized C.evaluator
        (fresh C.world cd) x ∧ o = Solidity.finish x := by
  have hd := (dispatch_iff (p := t.pin)).mpr
    ⟨hw,(raw_method h.engine.toFits raw).1,rawBounds h raw⟩
  rw [h.invoke_iff,invoke,hd]

end Invocation

#assert_axioms Invocation.Door.response [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Door.split [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.rawBounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.acceptedAssembly [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
