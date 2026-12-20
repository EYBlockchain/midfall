import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Validated
import Midfall.Compiler.Evaluator.Generate

/-! The last unaligned program MLOAD is entirely inside the key. No hypothesis of a nonempty commitment section is needed. -/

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

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}

variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

theorem Prepared.span (h : Prepared i δ s parts w) (hs : Selected w l z) :
    Evaluator.offset l + 32*Evaluator.spanWords z ≤ l.vk.len := by
  have hk := h.key_ok.2.1
  rw [Evaluator.offset,Evaluator.spanWords,hs.key,hk.programOffset,Option.getD_some,
    hk.size,hs.len,PackedProgramCodec.wordLenForBytes,show Generator.wordBytes = 32 from rfl]
  omega

theorem Prepared.window (h : Prepared i δ s parts w) (hs : Selected w l z)
    (hj : j < z.program.len) : Evaluator.offset l + j + 32 ≤ l.vk.len := by
  have := h.span hs
  rw [Evaluator.spanWords] at this
  omega

theorem Prepared.coefficient (h : Prepared i δ s parts w) (hs : Selected w l z)
    (hj : j < z.build.consts.length) :
    32*(l.vk.quotientConstOffsetWords.getD 0+j) + 32 ≤ Evaluator.offset l := by
  have hk := h.key_ok.2.1
  rw [Evaluator.offset,hs.key,hk.constOffset,hk.programOffset,Option.getD_some,Option.getD_some]
  rw [hs.build] at hj
  omega

end Emit

end Qvm

#assert_axioms Qvm.Emit.Prepared.span [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.coefficient [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
