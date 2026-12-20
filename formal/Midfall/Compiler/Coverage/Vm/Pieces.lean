import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Overall
import Midfall.Compiler.Coverage.Vm.Responses
import Midfall.Compiler.Coverage.SyntaxQvmParsed
import Midfall.Compiler.Evaluator.Generate

/-! Projection of the typed callback rows into the verifier and the standalone evaluator. -/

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
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}

open Direct.Structured (Bindings Output bindings)
variable {B : Bindings} {O : Output}

open Midfall.CheckedGenerator.Callback (qvm)
open Midfall.Generator (partialCtxOfVerifier)
open Evaluator (compactModel)

abbrev view (out : CertOut) := partialCtxOfVerifier out.out.model

structure Pieces (c : PartialCtx) (r : QuotientRendering) : Prop where
  pow : c.quotientPow5Helper = r.helperFlags.pow5
  limb : c.quotientLimb7Helper = r.helperFlags.limb7
  wide : c.quotientWideLimb7Helper = r.helperFlags.wideLimb7
  program : c.quotientProgram = r.intoTemplateParts.2.2.1
  inlines : c.quotientInlineComputations = r.intoTemplateParts.2.1.inlineComputations
  permutation : c.quotientNativePermutationComputation =
    r.intoTemplateParts.2.1.nativePermutationComputation
  lookup : c.quotientNativeLookupComputation = r.intoTemplateParts.2.1.nativeLookupComputation
  identity : c.quotientNativeIdentityComputations = r.intoTemplateParts.2.1.nativeIdentityComputations
  post : c.quotientPostVmComputations = r.intoTemplateParts.2.1.postVmComputations
  constants : c.templateConstants = templateConstantsDefault
  trace : c.trace = false

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8000 in
theorem Produced.pieces (h : Produced gi fp l jobs out) (ht : gi.flags.trace = false) :
    ∃ r, LoweringPlan.quotientRendering (fun _ _ => out.out.qblocks) l gi.flags.trace
       gi.flags.externalQuotient = .ok r ∧ Pieces (view out) r := by
  have hg := h.generated
  rw [generateVerifierFromPlan] at hg
  split at hg <;> try contradiction
  obtain ⟨_,_,hg⟩ := Runs.bind.mp hg
  obtain ⟨r,hr,hg⟩ := Runs.bind.mp hg
  cases he : r.intoTemplateParts with
  | mk a y =>
  obtain ⟨b,c,d⟩ := y
  rw [he] at hg
  obtain ⟨_,_,hg⟩ := Runs.bind.mp hg
  obtain ⟨_,_,hg⟩ := Runs.bind.mp hg
  obtain ⟨_,_,hg⟩ := Runs.bind.mp hg
  generalize hu : accExpectationsOf (artifactInputsOf gi fp) = aw at hg
  obtain ⟨_,_,_,_,_⟩ := aw
  obtain ⟨_,_,hg⟩ := Runs.bind.mp hg
  obtain ⟨_,_,hg⟩ := Runs.bind.mp hg
  have hm := Except.ok.inj hg
  refine ⟨r,hr,?_⟩
  unfold view
  rw [← hm]
  constructor <;> first | rfl | exact ht | rw [he]; rfl

theorem Produced.compact (h : Produced gi fp l jobs out) (ht : gi.flags.trace = false)
    (z : PlannedQuotient) :
    Pieces (view (compactModel out z)) (.compact out.out.qblocks z.program) := by
  obtain ⟨_,_,hp⟩ := h.pieces ht
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hp.constants,hp.trace⟩

theorem Produced.inline (h : Produced gi fp l jobs out) (ht : gi.flags.trace = false)
    (he : gi.flags.externalQuotient = false)
    (hd : l.direct = none) (hz : l.quotient = some z) :
    Pieces (view out) (.compact out.out.qblocks z.program) := by
  obtain ⟨r,hr,hp⟩ := h.pieces ht
  have hv : l.vmQuotient = .ok z := by rw [LoweringPlan.vmQuotient,hz]
  simp only [LoweringPlan.quotientRendering,he,Bool.false_eq_true,ite_false,hd,hv,
    bind,Except.bind,Except.ok.injEq] at hr
  rw [hr]
  exact hp

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Produced.pieces [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Produced.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Produced.inline [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

