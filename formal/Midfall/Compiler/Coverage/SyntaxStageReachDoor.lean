import Midfall.Compiler.Coverage.SyntaxStageReachCarry
import Midfall.Compiler.DeciderRequest.BootstrapRender

/-! The generated caller reaches the third-file call with the checked operands and deployment pin. -/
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
open Direct.Structured (guardBody)
variable {ext : Generator.QuotientExternal} {plan : Generator.PlannedQuotient}

/-- The verifier prefix up to the evaluator call includes the inverse guards. -/
def entrance (gi : DeciderRequest.Model) (B : Bundle) :=
  through gi B ++ guardBody B.pieces

theorem reachGuard
    (h : Built fuel gi (.external pin) job ver)
    (cert : Evaluator.Certificate 1024 gi.vk job.out job.bundle.reads
      job.bundle.pieces ext src plan)
    (ho : Operands gi job.bundle (memory s) s alg)
    (hn : job.bundle.native gi (memory s) = .ok es) (whole : Body) (V : Parser.Concrete) :
    ∃ u, Step whole V s (guardBody job.bundle.pieces) V u ∧ u.env = s.env ∧
      Operands gi job.bundle (memory u) u alg ∧ job.bundle.native gi (memory u) = .ok es := by
  obtain ⟨_,_,math⟩ := cert.math
  have good : job.bundle.pieces.good (memory s) := by
    have hu := math.native h.engine.structured ho.weights
    change Evaluator.Native gi.vk job.bundle.reads (memory s) = .ok es at hn
    rw [hu] at hn
    split at hn
    · assumption
    · contradiction
  obtain ⟨u,run,eq⟩ := Direct.Structured.guard_pass (top (callsOf product) gas whole)
    V ho.live.reads h.engine.covered good
  refine ⟨u,run,?_,?_,?_⟩
  · rw [eq]
  · rw [eq]
    exact ⟨ho.live.restrict rfl,ho.weights,ho.read,ho.x⟩
  · rw [eq]; exact hn

abbrev Open (job : Decider.Build) (C : Decider.Context) (whole : Body)
    (V : Parser.Concrete) (s : EvmState) (p : Body) (W : Parser.Concrete) (u : EvmState) :=
  let c := sourceCalls product job.files C
  ExecStmts (Dialect c gas) (top c gas whole) V s p W u .normal

structure Door (gi : DeciderRequest.Model) (job : Decider.Build) (pin : Evaluator.Pin)
    (C : Decider.Context) (addr : U256) (cd : Bytes) (ver : Verifier) (V : Parser.Concrete)
    (s : EvmState) (alg : Solidity.LinearRead G₁z) (es : Direct.Terms r) : Prop where
  first : Open job C (Solidity.front ver) [] (fresh C.world cd) (Solidity.front ver)
    [] (fresh C.world cd)
  second : Open job C (Solidity.mainBlock ver) (locals C.authorized C.evaluator)
    (fresh C.world cd) (entrance gi job.bundle) V s
  operand : Operands gi job.bundle (memory s) s alg
  native : job.bundle.native gi (memory s) = .ok es
  environment : s.env = (fresh C.world cd).env
  pinned : Evaluator.Pinned pin s.env addr
  evaluatedAt : VEnv.get (D:=Dialect (sourceCalls product job.files C) gas) V
    "quotientEvaluator" = some addr

theorem reachDoor
    (h : Built fuel gi (.external pin) job ver) (laws : Works gi)
    (hi : Installed job.out (some pin) C) (hq : C.evaluator = some addr)
    (rendered : Rendered gi job pin src)
    (raw : Raw gi job.out cd) :
    ∃ V u alg es, Door gi job pin C addr cd ver V u alg es := by
  obtain ⟨first,V,s,alg,es,body,hs,hv,ho,hn⟩ := reachMiddle h laws hi raw
  obtain ⟨ext,plan,_,cert,_⟩ := rendered.checked
  obtain ⟨u,run,hu,hoper,hnat⟩ := reachGuard h cert ho hn (program gi job.bundle job.variant) V
  have net := h.network laws hi
  refine ⟨V,u,alg,es,?_,?_,hoper,hnat,hu.trans hs,?_,?_⟩
  · rw [h.source.first]
    exact net.run first
  · rw [h.source.second]
    exact net.run (Sequence.append body run)
  · have hp := hi.atCall cd
    rw [hq] at hp
    rw [hu,hs]
    exact hp
  · rw [hq] at hv
    exact hv

end Invocation

#assert_axioms Invocation.reachGuard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.reachDoor [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
