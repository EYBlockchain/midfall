import Midfall.Compiler.Coverage.Vm.RuntimeFull

/-! Substitution preserves the outer function names of a sequence. No declaration before the generated quotient block shadows q_pow5. -/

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

open Interpret (Script Contents Region Access Board Host Complete)
open Vm.Execution (Addressed Covered nativeRows)
open Midfall.Generator (partialCtxOfVerifier)
open Evaluator (compactModel)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open Midfall.Lowering.GenAst Midfall.LoweringV2 Midfall.Lowering.Inline
open Vm.Execution.Pow (nonshadow)

theorem clean_close (table : Source.Table) (sh : List String) (bs : Source.Body) :
    nonshadow (Interpret.close 64 table sh bs) = nonshadow bs := by
  induction bs generalizing sh with
  | nil => rfl
  | cons s bs ih =>
    rw [Interpret.close_cons 63]
    have hn (a : Source.Body) (s : Scope.S) :
        nonshadow (s :: a) = (nonshadow [s] && nonshadow a) := by
      simp only [nonshadow,List.all_cons,List.all_nil,Bool.and_true]
    rw [hn,hn bs,ih]
    congr 1
    cases s <;> rfl

theorem clean_append (a b : Source.Body) :
    nonshadow (a ++ b) = (nonshadow a && nonshadow b) := List.all_append

theorem clean_if (p : Prop) [Decidable p] (a b : Source.Body) :
    nonshadow (if p then a else b) = (if p then nonshadow a else nonshadow b) := by
  split <;> rfl

theorem clean_walk (pv : PlanView) :
    nonshadow (emitTranscriptParser pv) = true := by
  have map_clean {α : Type} (xs : List α) (f : α → Source.Body)
      (h : ∀ t, nonshadow (f t) = true) :
      nonshadow (xs.map f).flatten = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.flatten_cons,clean_append,h,ih]
      rfl
  have branch (ph : UserPhase) :
      nonshadow ([g1WalkLoop "advice_walk" ph.adviceBytes] ++
        ((List.range ph.numChallenges).map fun j =>
          yset "buf_len" (ycall "squeeze_to" [yvar "buf_len",
            yop .add [yvar "CHALLENGE_MPTR",ylit ((ph.challengeOffset + j) * 32)]]))) =
        true := by
    rw [clean_append]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simp only [emitTranscriptParser,emitTranscriptParserAt,clean_append,clean_if]
  rw [map_clean _ _ branch,map_clean _ _ (by intro; rfl)]
  simp only [Bool.and_true]
  simp only [nonshadow,List.all_nil,List.all_cons,
    g1AbsorbCopy,g1WalkLoop,ylet,yset,yif,yfor,yexpr,yblock,ite_self,Bool.and_true]

theorem prefix_safe (out : CertOut) : Vm.Execution.prefixSafe out = true := by
  let pv := planViewOf out.out.plan out.out.model none
  let tab := constTableOf out.out.model
  change (nonshadow (Interpret.close 64 tab [] (abiGuardBlock out.out.model)) &&
    nonshadow (Interpret.close 64 tab [] (Direct.before pv))) = true
  rw [clean_close,clean_close]
  simp only [Direct.before,clean_append,clean_walk,emitVkLoading,emitVkLoadingArms,clean_if]
  cases pv.hasAccumulator <;> rfl

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.clean_close [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.clean_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.clean_if [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.clean_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.prefix_safe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
