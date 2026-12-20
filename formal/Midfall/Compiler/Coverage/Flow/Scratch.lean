import Midfall.Compiler.Coverage.Flow.Addresses

/-! Scratch boundaries and the exact denominator allocation, including zero public scalars. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Layout (atOffset allocated)
open PlanNew (pn)

def selBase (s : Streams) (a : Nat) := alignUp (a+s.commitments.length*128) 32
def lagBase (s : Streams) (n a : Nat) :=
  alignUp (selBase s a + (192 + (max n 1 + s.rotation.natAbs - 1)*32)) 32
def tmpBase (s : Streams) (a : Nat) := alignUp (selBase s a + s.simple*32) 32
def stackBase (s : Streams) (a words : Nat) := alignUp (tmpBase s a + words*32) 32

structure Scratch (s : Streams) (m : VerifierMemoryLayout) (n a words : Nat) : Prop where
  selector : m.selectorAccMptr = selBase s a
  batch : m.batchInvertScratchMptr = selBase s a
  denoms : m.lagrangeDenomsMptr = lagBase s n a
  qreturn : m.quotientReturnMptr = 4096
  temp : m.quotientTmpMptr = tmpBase s a
  stack : m.quotientStackMptr = stackBase s a words
  pcsSource : m.pcsQEvalSourceTableMptr = tmpBase s a
  pcsTrace : m.pcsQComTraceScratchMptr = tmpBase s a
  pcsFinal : m.pcsFinalMsmScratchMptr = tmpBase s a

theorem commitment_count (s : Streams) (k : Nat) :
    Generator.commitmentG1Count (s.metadata.setNumPointSets k) = s.commitments.length := by
  change 0 + s.adv + s.chunks.length + s.sets +
    s.chunks.foldl (fun a b => a+b) 0 + s.chunks.length + s.trash + s.quotient = _
  rw [s.length_commitments,List.sum_eq_foldl]
  omega

theorem scratch_bytes (s : Streams) (n k : Nat) :
    batchInvertScratchBytes (s.metadata.setNumPointSets k) n =
      192 + (max n 1 + s.rotation.natAbs - 1)*32 := by
  unfold batchInvertScratchBytes batchInvertInputWords
  rw [show (s.metadata.setNumPointSets k).rotationLast = s.rotation from rfl,
      show Generator.modexpFrameBytes = 192 from rfl,show Generator.wordBytes = 32 from rfl]
  dsimp only
  split
  · rename_i he
    have := eq_of_beq he
    omega
  · rename_i he
    have : n ≠ 0 := fun h => he (by rw [h]; rfl)
    omega

theorem scratch (s : Streams) (n k : Nat) (key : Halo2VerifyingKey)
    (v : Nat) (cfg : VerifierMemoryLayoutConfig) :
    Scratch s (allocated s n k key v cfg) n
      (adviceBase (thetaBase v key.len) s.evals.length) cfg.quotientStateWords := by
  let m := allocated s n k key v cfg
  let a := adviceBase (thetaBase v key.len) s.evals.length
  have h1 : m.selectorAccMptr = selBase s a := by
    change alignUp (pn m.commsMptrBase + Generator.commitmentG1Count
      (s.metadata.setNumPointSets k) * 128) 32 = _
    have hcomm : m.commsMptrBase = atOffset a := (addresses s n k key v cfg).comms
    rw [hcomm,pn_offset,commitment_count]
    rfl
  have h2 : m.quotientTmpMptr = tmpBase s a := by
    change alignUp (m.selectorAccMptr+s.simple*32) 32 = _
    rw [h1]
    rfl
  have hb : m.batchInvertScratchMptr = m.selectorAccMptr := by kernel_rfl
  have hp : m.pcsQEvalSourceTableMptr = m.quotientTmpMptr := by kernel_rfl
  have hq : m.pcsQComTraceScratchMptr = m.quotientTmpMptr := by kernel_rfl
  have hf : m.pcsFinalMsmScratchMptr = m.quotientTmpMptr := by kernel_rfl
  refine ⟨h1,hb.trans h1,?_,rfl,h2,?_,hp.trans h2,hq.trans h2,hf.trans h2⟩
  · change alignUp (m.selectorAccMptr +
      batchInvertScratchBytes (s.metadata.setNumPointSets k) n) 32 = _
    rw [h1,scratch_bytes]
    rfl
  · change alignUp (m.quotientTmpMptr + cfg.quotientStateWords*32) 32 = _
    rw [h2]
    rfl

theorem scratch_space (s : Streams) (n a : Nat) :
    selBase s a + 32*(max n 1 + s.rotation.natAbs - 1) + 192 ≤ lagBase s n a := by
  unfold lagBase alignUp
  omega

theorem selector_bound (s : Streams) (a : Nat) :
    a+128*s.commitments.length ≤ selBase s a := by unfold selBase alignUp; omega

theorem temp_bound (s : Streams) (a : Nat) :
    selBase s a + 32*s.simple ≤ tmpBase s a := by unfold tmpBase alignUp; omega

theorem stack_bound (s : Streams) (a words : Nat) :
    tmpBase s a + 32*words ≤ stackBase s a words := by unfold stackBase alignUp; omega

#assert_axioms scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms scratch_space [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
