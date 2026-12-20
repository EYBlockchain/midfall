import Midfall.Compiler.Coverage.SyntaxNames

/-! The exact generated symbols satisfy the independently checked scope
and range rules, even for a variable number of Direct declarations. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

open Decider

variable {ctx : PartialCtx} {p : Shell.Pin} {hash : Word256} {xs : Table}

private theorem wide {n : Nat} (h : n < 2^128) : n < 2^256 := by omega

private theorem calldataWidth (h : Fits ctx) : Width (calldataTable ctx) := by
  simp only [Width,calldataTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨wide h.proofLenCptr.bound,
    wide h.proofCptr.bound,
    wide h.numInstanceCptr,
    wide h.instanceCptr,
    wide h.transcriptMptr,
    wide h.returnMptr⟩

private theorem keyMemoryWidth (h : Fits ctx) : Width (keyMemoryTable ctx) := by
  simp only [Width,keyMemoryTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨wide h.vkMptr.bound,
    wide h.vkDigestMptr.bound,
    wide h.numInstancesMptr.bound,
    wide h.kMptr.bound,
    wide h.nInvMptr.bound,
    wide h.omegaMptr.bound,
    wide h.omegaInvMptr.bound,
    wide h.omegaInvToLMptr.bound,
    wide h.hasAccumulatorMptr.bound,
    wide h.accOffsetMptr.bound,
    wide h.numAccLimbsMptr.bound,
    wide h.numAccLimbBitsMptr.bound,
    wide h.g1BaseMptr.bound,
    wide h.g2BaseMptr.bound,
    wide h.negSG2BaseMptr.bound,
    wide h.challengeMptr.bound⟩

private theorem challengesWidth (h : Fits ctx) : Width (challengesTable ctx) := by
  simp only [Width,challengesTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨wide h.thetaMptr.bound,
    wide h.betaMptr.bound,
    wide h.gammaMptr.bound,
    wide h.trashChallengeMptr.bound,
    wide h.yMptr.bound,
    wide h.xMptr.bound,
    wide h.x1Mptr.bound,
    wide h.x2Mptr.bound,
    wide h.x3Mptr.bound,
    wide h.x4Mptr.bound,
    wide h.fComMptr.bound,
    wide h.piMptr.bound,
    wide h.accLhsMptr.bound,
    wide h.accRhsMptr.bound⟩

private theorem evaluationsWidth (h : Fits ctx) : Width (evaluationsTable ctx) := by
  simp only [Width,evaluationsTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨wide h.xNMptr.bound,
    wide h.xNMinus1InvMptr.bound,
    wide h.lLastMptr.bound,
    wide h.lBlindMptr.bound,
    wide h.l0Mptr.bound,
    wide h.instanceEvalMptr.bound,
    wide h.quotientEvalMptr.bound,
    wide h.quotientMptr.bound,
    wide h.fEvalMptr.bound,
    wide h.vMptr.bound,
    wide h.finalComMptr.bound,
    wide h.pairingLhsMptr.bound,
    wide h.pairingRhsMptr.bound⟩

private theorem scratchWidth (h : Fits ctx) : Width (scratchTable ctx) := by
  simp only [Width,scratchTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨wide h.rotPointsMptr.bound,
    wide h.x1PowersMptr.bound,
    wide h.qComMptr.bound,
    wide h.qEvalSetMptr.bound,
    wide h.qEvalCptrMptr.bound,
    wide h.g1IdentityMptr.bound,
    wide h.reversedEvalsMptr.bound,
    wide h.selectorAccMptr,
    wide h.quotientReturnMptr,
    wide h.batchInvScratchMptr,
    wide h.lagrangeDenomsMptr,
    wide h.traceU256Mptr⟩

private theorem commitmentsWidth (h : Fits ctx) : Width (commitmentsTable ctx) := by
  simp only [Width,commitmentsTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨wide h.adviceCommsMptrBase.bound,
    wide h.lookupMCommsMptrBase.bound,
    wide h.permZCommsMptrBase.bound,
    wide h.lookupHelperCommsMptrBase.bound,
    wide h.lookupZCommsMptrBase.bound,
    wide h.trashcanCommsMptrBase.bound,
    wide h.quotientLimbCommsMptrBase.bound⟩

private theorem gasWidth (h : Fits ctx) : Width (gasTable ctx) := by
  simp only [Width,gasTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨h.g1addGas,
    h.g1msmGas1pair,
    h.pairingGas2pair,
    h.modexpGas,
    h.g1msmGasSmoke⟩

theorem standardWidth (h : Fits ctx) : Width (standardTable ctx) := by
  unfold standardTable
  exact (attach (attach (attach (attach (attach (attach (calldataWidth h)
    (keyMemoryWidth h))
    (challengesWidth h))
    (evaluationsWidth h))
    (scratchWidth h))
    (commitmentsWidth h))
    (gasWidth h))

theorem charge (h : Fits ctx) : Width (costs ctx) := by
  rw [costs]
  split
  · simp only [Width,carryTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact h.accRhsMsmGas
  · exact empty_width

theorem firstWidth (h : ctx.vkLen+1 < 2^256) (hash : Word256) :
    Width (keyTable ctx.vkLen hash) := by
  simp only [Width,keyTable,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨by omega,h,hash.isLt⟩

theorem optionalWidth (h : PinSize p) : Width (pinTable p) := by
  cases p with
  | none => exact empty_width
  | some y =>
    simp only [Width,pinTable,Shell.constants,List.forall_mem_cons,List.not_mem_nil,
      false_implies,forall_const,and_true]
    exact ⟨h,y.2.isLt⟩

theorem errorWidth : Width errorsTable := by unfold Width; decide +kernel

theorem Readable.width (a : Readable ctx hash p xs) :
    Width (head ctx hash p xs).constants := by
  rw [table]
  exact attach (attach (attach (firstWidth a.payload hash) (optionalWidth a.evaluatorSize))
    (attach (standardWidth a.toFits) (charge a.toFits)))
    (attach errorWidth (fun d h => (a.valid d h).2.2.2))

def Shape (xs : Table) := xs = [] ∨ ∃ d, xs = directTable d

theorem Readable.scope (a : Readable ctx hash p xs) (shape : Shape xs) :
    Scope.Constants (head ctx hash p xs).constants := by
  refine closed ?_ a.width
  rw [titles]
  rcases shape with rfl | ⟨l,rfl⟩
  · simpa using fixed_titles p.isSome ctx.expectedHasAccumulator
  · exact direct_titles _ _ l

#assert_axioms standardWidth [propext, Quot.sound] native []
#assert_axioms Readable.scope [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Constants
