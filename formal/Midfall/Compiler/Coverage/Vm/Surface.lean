import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.RuntimeLayout
import Midfall.Compiler.Coverage.SyntaxQvmUsage

/-! Finite bounds and source certificates for the concrete verifier and evaluator renderings. -/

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

variable {c : PartialCtx}

theorem Executed.bounds (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs) (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : bindings i.vk δ l = some B) (hc : c.simpleSelectorCols = l.sortedSimple) :
    Syntax.Qvm.Bounds c z.program := by
  have hs := he.storage hi h hb
  have ha := he.addresses hi h
  have h1 := hs.first
  have h2 := hs.second
  have h3 := hs.result
  have h4 := hs.selectors
  have h5 := hs.state
  have h6 := hs.stack
  have h7 := hs.bound
  have hw := h.bounds
  have hk := h.key_ok.2.1
  have hp : pool l = vkBase l + 32 * 31 := by
    rw [pool,Interpret.coeff,he.selected.key,hk.constOffset,Option.getD_some,Nat.add_zero]
  have hd : startPC l = vkBase l + 32*(31+w.build.consts.length) := by
    rw [startPC,Evaluator.offset,he.selected.key,hk.programOffset,Option.getD_some]
  have ht := hw.constants
  have hl := hw.bytes
  have hu := hw.power
  have hz := he.selected
  have he' : z.program.selectorMaxPower ≤ 833 := hz.power ▸ hu
  have hℓ : z.program.len ≤ 197122 := hz.len ▸ hl
  have hm : z.build.consts.length ≤ 32768 := hz.build ▸ ht
  have hcols : z.plan.selectorFold =
      Selector.plan parts.allIdentities l.sortedSimple.length := by
    rw [hz.plan,hz.simple,h.plan]; rfl
  constructor
  · rw [ha.key,hp]; omega
  · rw [ha.code,hd]; omega
  · rw [ha.eval]; omega
  · rw [hc]; omega
  · omega
  · rw [ha.powers]; omega
  · exact lt_of_le_of_lt hℓ (by decide)
  · rw [ha.stack]; omega
  · rw [ha.last]; omega
  · rw [ha.constMax]; omega
  · rw [ha.buckets]; omega
  · intro e he
    rw [ha.tails,hcols] at he
    obtain ⟨hs,hp⟩ := tail_bounds he
    rw [ha.power,hcols] at he'
    constructor <;> omega

theorem certificate_of (hp : Pieces c (.compact (Midfall.CheckedGenerator.Callback.blocks l O)
      z.program))
    (hb : Syntax.Qvm.Bounds c z.program)
    (hv : Syntax.Qvm.Valid (Syntax.Qvm.replies l O)) (ha : Addresses l z) :
    Syntax.Qvm.Certificate c z.program (Syntax.Qvm.replies l O) := by
  have he := Writes.helpers l O
  have hh : (QuotientRendering.compact (Midfall.CheckedGenerator.Callback.blocks l O)
      z.program).helperFlags = quotientHelperFlagsDefault := he
  refine ⟨⟨hp.program,hp.constants,hp.trace,?_,Syntax.Qvm.disabled ha.usage⟩,hb,hv,?_,?_,?_⟩
  · exact Writes.related hp.inlines hp.permutation hp.lookup hp.identity hp.post
  · rw [hp.pow,hh]; rfl
  · rw [hp.limb,hh]; rfl
  · rw [hp.wide,hh]; rfl

theorem Materialized.certificate (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (ht : gi.flags.trace = false)
    (hz : out.out.plan.quotient = some z) (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O) :
    Syntax.Qvm.Certificate (view (compactModel out z)) z.program
      (Syntax.Qvm.replies out.out.plan O) ∧
    (gi.flags.externalQuotient = false →
      Syntax.Qvm.Certificate (view out) z.program (Syntax.Qvm.replies out.out.plan O)) := by
  obtain ⟨w,parts,u,pcs,z',jobs,h,_,_,he,_,hp⟩ := h
  obtain rfl := Option.some.inj (hz.symm.trans he.selected.quotient)
  have hblocks := hp.blocks
  rw [Midfall.CheckedGenerator.Callback.qvm_ok hb ho] at hblocks
  have heq := Except.ok.inj hblocks
  have hv := (Executed.replies he hi h hb ho).1
  have ha := Executed.addresses he hi h
  obtain ⟨_,hg,_⟩ := hp.system
  constructor
  · apply certificate_of _ (Executed.bounds he hi h hb hg.columns) hv ha
    rw [heq]
    exact hp.compact ht _
  · intro hx
    apply certificate_of _ (Executed.bounds he hi h hb hg.columns) hv ha
    rw [heq]
    exact hp.inline ht hx (by rw [he.result]; rfl) hz

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Executed.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.certificate_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Materialized.certificate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

