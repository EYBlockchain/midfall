import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Evaluator
import Midfall.Compiler.Coverage.Vm.Blocks
import Midfall.Compiler.Coverage.Vm.Callbacks
import Midfall.Compiler.Coverage.Vm.Assembly

/-! From a successfully placed symbolic candidate, the typed callback emitter and both Solidity models can be produced. Only the PCS computation stage is factored out. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan} {z : PlannedQuotient}
  {x y : Halo2VerifyingKey} {p : Ptr} {m memory : VerifierMemoryLayout} {dat : Data}
  {model : QuotientOperandModel} {a : ConstraintSystemMeta}
  {n j k b : Nat} {cs : Array Nat} {δ : FrR}
variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {proof : ProofCalldataLayout} {pcs : PcsMemoryRequirements}
  {l : Vm.Plan} {prog : QuotientProgram} {ptr : Nat} {slots : QuotientStateSlots}


variable {s : Streams} {t u : Nat} {enc : Option Midfall.Generator.AccumulatorEncoding}

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}

theorem Executed.ready (he : Executed v (schedule v b cs) n w t u pcs z l)
    (hi : Initial v n b cs) :
    Artifact.Ready (schedule v b cs) n (Pcs.needed (schedule v b cs))
      (config w t u pcs) l := by
  refine ⟨origin he.result,?_,he.assigned,?_,he.shared.memory,he.limited⟩
  · rw [he.result]; rfl
  · rw [he.sorted,sortedNats,List.length_mergeSort]
    exact hi.key.queries.selectors.symm

structure Produced (gi : DeciderRequest.Model) (fp : H256) (l : Vm.Plan)
    (jobs : List (List String)) (out : CertOut) : Prop where
  fingerprint : out.fingerprint = fp
  plan : out.out.plan = l
  blocks : Midfall.CheckedGenerator.Callback.qvm gi.vk gi.E.delta l =
    .ok out.out.qblocks
  generated : generateVerifierFromPlan (fun _ _ => out.out.qblocks) (artifactInputsOf gi fp)
    gi.flags l = .ok out.out.model
  system : ∃ r, Artifact.Built l r jobs out.out.model ∧ Artifact.Consistent l r
  valid : Halo2Verifier.validateLayout out.out.model = .ok ()
  external : ∃ e, generateQuotientEvaluatorFromPlan (fun _ _ => out.out.qblocks)
      (artifactInputsOf gi fp) l gi.flags.trace = .ok e ∧
    e.quotientExternal = Artifact.wrapper l ∧ Halo2QuotientEvaluator.validateLayout e = .ok ()

theorem Executed.generate (he : Executed gi.vk (schedule gi.vk b cs) gi.cfg.numInstances
      w t u pcs z l)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (h : Prepared (buildInputsOf gi a) gi.E.delta (schedule gi.vk b cs) parts w)
    (hs : Artifact.Settings gi)
    (hp : computations l.meta_ l.data l.memory Features.solidity.truncatedChallenges
      gi.flags.trace = .ok jobs) (fp : H256) :
    ∃ out, Produced gi fp l jobs out := by
  have hr := he.ready hi
  have hk : Vk.Shape (buildInputsOf gi a) l.vk := by rw [he.selected.key]; exact h.key_ok.1
  have hq : (l.direct.isSome || l.quotient.isSome) = true := by simp [he.selected.quotient]
  obtain ⟨_,O,_,_,_,hb⟩ := Executed.callback he hi h
  let blocks := Midfall.CheckedGenerator.Callback.blocks l O
  obtain ⟨model,r,hm,ho,hc,hv⟩ := hr.model hs hk hq hp (fun _ _ => blocks) fp
  obtain ⟨e,hg,hx,_,_,hy⟩ := hr.evaluator he.selected.quotient (fun _ _ => blocks)
    (artifactInputsOf gi fp) gi.flags.trace
  exact ⟨⟨fp,⟨l,blocks,model⟩⟩,rfl,rfl,hb,hm,⟨r,ho,hc⟩,hv,⟨e,hg,hx,hy⟩⟩

theorem Produced.core_ok (h : Produced gi fp l jobs out)
    (hl : Arithmetic.newRel w Features.solidity (frFieldCtx gi.E.delta) gi.vk.cs a
      gi.cfg.numInstances gi.cfg.accumulator w.key = .ok l) :
    core gi a w fp = .ok out := by
  rw [core,after hl,after h.blocks,after h.generated,h.valid]
  rw [← h.plan,← h.fingerprint]
  rfl

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Executed.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.generate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Produced.core_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
