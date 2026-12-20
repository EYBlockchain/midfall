import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Pieces
import Midfall.Compiler.Coverage.Vm.Room

/-! All interpreter immediates point to their assigned memory regions in the concrete artifact. -/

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

open Vm.Execution (vkBase mainSlot)
open Interpret (startPC pool)

structure Addresses (l : Vm.Plan) (z : PlannedQuotient) : Prop where
  key : z.program.constMptr = pool l
  code : z.program.programMptr = startPC l
  stack : z.program.stackMptr = l.memory.quotientStackMptr
  eval : z.program.evalNumerMptr = mainSlot l
  powers : z.program.selectorPowerMptr = mainSlot l + 64
  last : z.program.guards.stackLast = l.memory.quotientStackHi - 32
  constMax : z.program.guards.constMax = z.build.consts.length - 1
  buckets : z.program.guards.numSelectorBuckets = l.sortedSimple.length
  usage : z.program.opUsage = quotientOpcodeUsage (build z.plan).usedOps
  tokens : z.program.memUsage = quotientMemUsage (build z.plan).usedMemTokens
  length : z.program.len = z.build.bytes.size
  power : z.program.selectorMaxPower = z.plan.selectorFold.maxPower
  tails : z.program.selectorTailUpdates = selectorTailUpdates z.plan.selectorFold
  columns : z.plan.sortedSimple = l.sortedSimple

theorem at_add (off k : Nat) :
    pn ((Layout.atOffset off).add k) = pn (Layout.atOffset off) + 32*k := by
  rw [Flow.pn_offset]
  let a := (off : Int) + (k : Int)*32
  change (if 0 ≤ a then a.toNat else (a + 2^64).toNat) = off + 32*k
  unfold a
  split <;> omega

theorem Executed.addresses (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs) (h : Prepared i δ (schedule i.vk b cs) parts w) :
    Addresses l z := by
  obtain ⟨model,hm⟩ := he.lowered
  have hf := fields hm.operands
  have ht : Template l.memory w.plan w.build model z.program z.stackMptr z.stateSlots :=
    template hm.program
  have hk := h.key_ok.2.1
  have hg := ht.guards
  rw [quotientVmGuards] at hg
  split at hg
  · contradiction
  have hu := Except.ok.inj hg
  have hl := he.selected
  refine ⟨?_,?_,ht.stack.trans ht.stackBase,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hm.const,pool,Interpret.coeff,hl.key,hk.constOffset,Option.getD_some,Nat.add_zero]
    rw [he.result]
    exact at_add _ 31
  · rw [hm.code,startPC,Evaluator.offset,hl.key,hk.programOffset,Option.getD_some]
    rw [he.result]
    exact at_add _ _
  · rw [ht.eval,ht.state]; rfl
  · rw [ht.powers,ht.state]; rfl
  · rw [← hu]; rfl
  · rw [← hu,hl.build,← hf.consts]
  · rw [← hu]
    change model.numSelectorBuckets = _
    rw [hf.selectors,he.sorted,sortedNats,List.length_mergeSort,he.result]
    exact hi.fits.selectors
  · rw [ht.ops,hl.plan,h.build]
  · rw [ht.tokens,hl.plan,h.build]
  · rw [hl.build]; exact ht.length
  · rw [hl.plan]; exact ht.power
  · rw [hl.plan]; exact ht.tails
  · rw [hl.plan,hl.simple]

theorem tail_bounds {e : QuotientSelectorTail} {ids : List QuotientIdentity}
    (he : e ∈ selectorTailUpdates (Selector.plan ids n)) :
    e.selectorOffset < 32*n ∧ e.powerOffset ≤ 32*(Selector.plan ids n).maxPower := by
  obtain ⟨⟨k,t⟩,hh,hf⟩ := List.mem_filterMap.mp he
  obtain ⟨⟨a,b⟩,hp,hq⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl,rfl⟩ := hq
  have hk := (List.mem_zipIdx hp).2.1
  rw [Selector.tails_length] at hk
  have ht := Selector.tail_le (List.fst_mem_of_mem_zipIdx hp)
  split at hf <;> try contradiction
  cases hf
  simp only [show Generator.wordBytes = 32 from rfl]
  omega

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.at_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.tail_bounds [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

