import Midfall.Compiler.Coverage.SyntaxColumns
import Midfall.Compiler.Coverage.SyntaxAssembly

/-! The independently recovered constants have the address interpretation
of the physical plan. The proof uses the assembler fields, including
the evaluator pair and the optional carried-scalar gas reserve. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

open Decider
open Midfall.LoweringV2 (planViewOf)
open Constants

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {P D : Type} {blocks : Blocks P D} {i : ArtifactBuildInputs} {f : RenderFlags}
    {l : LoweringPlan P D} {m : Model} {xs : Table}

namespace Assembly

variable (a : Assembly blocks i f l m)

theorem linked (a : Assembly blocks i f l m) :
    Constants.Linked (partialCtxOfVerifier m) f.expectedQuotient := by
  have g := a.placement.trans a.pin.symm
  have h := a.expectedCodehash
  have k := a.expectedLen
  cases p : f.expectedQuotient with
  | none =>
    rw [p] at g
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp g)
  | some p' =>
    rw [p] at g h k
    exact ⟨g,h,k⟩

theorem readable (a : Assembly blocks i f l m) (hs : f.separate = true)
    (hk : l.vk.runtimeLen < 2^200)
    (hp : PinSize f.expectedQuotient)
    (hm : Fits (partialCtxOfVerifier m))
    (he : lines (partialCtxOfVerifier m) = xs.map extraLine) (hx : ∀ d ∈ xs, Constant d) :
    Readable (partialCtxOfVerifier m) (expectedVkCodehashOf l.vk) f.expectedQuotient xs := by
  refine ⟨hm,(a.key hs).1,?_,a.linked,hp,he,hx⟩
  change m.vkLen + 1 < 2^256
  change 1 + l.vk.len < 2^200 at hk
  rw [a.vkLen]; omega

theorem proof_addr (a : Assembly blocks i f l m) (hm : Fits (partialCtxOfVerifier m)) :
    cAddr m.proofCptr = l.proofLayout.proofCptr ∧
    cAddr (m.proofCptr.sub 1) = l.proofLayout.proofCptr - 32 := by
  obtain ⟨hz,_⟩ : Offset (m.proofCptr.sub 1) := hm.proofLenCptr
  constructor
  · simp [a.proof,cAddr,ptrCalldata,valueFromNat,Value.asUsizeNat]
  · simp only [a.proof,Ptr.sub,ptrCalldata,valueFromNat,Value.sub,
      show Generator.wordBytes = 32 from rfl] at hz ⊢
    have h := Value.integer.inj hz
    change (l.proofLayout.proofCptr : Int) - 32 = _ at h
    omega

theorem pinned_constants (a : Assembly blocks i f l m) :
    pinTable f.expectedQuotient =
      match m.quotientExternal, m.expectedQuotientCodehash with
      | some _, some h =>
        [("EXPECTED_QUOTIENT_LENGTH", m.expectedQuotientLen.getD 0),
         ("EXPECTED_QUOTIENT_CODEHASH_WORD", h.toNat)]
      | _, _ => [] := by
  have hp := a.placement.trans a.pin.symm
  rw [a.expectedCodehash,a.expectedLen]
  cases he : m.quotientExternal <;> cases h : f.expectedQuotient <;>
    rw [he,h] at hp <;> first | rfl | contradiction

def parsed (l : LoweringPlan P D) (m : Model) (f : RenderFlags) (xs : Table) : Header :=
  head (partialCtxOfVerifier m) (expectedVkCodehashOf l.vk) f.expectedQuotient xs

theorem expected (a : Assembly blocks i f l m) (hs : f.separate = true)
    (hm : Fits (partialCtxOfVerifier m)) (acc : Option AccumulatorEncoding) (xs : Table) :
    (parsed l m f xs).constants =
      LoweringV3.expectedConsts (planViewOf l m acc) m ++ xs := by
  have hp := a.pinned_constants
  have hv := (a.key hs).1
  simp only [parsed,head,Header.constants,positions,costs,standardTable,
    calldataTable,keyMemoryTable,challengesTable,evaluationsTable,scratchTable,commitmentsTable,gasTable,carryTable,
    LoweringV3.expectedConsts,planViewOf,planViewWithAccumulator,partialCtxOfVerifier,
    hv,hp,a.memory,a.vkLen,(a.proof_addr hm).1,(a.proof_addr hm).2,a.numInstanceCptr,a.instanceCptr,
    List.append_assoc]
  rfl

theorem parameters (a : Assembly blocks i f l m) (hs : f.separate = true)
    (hr : Readable (partialCtxOfVerifier m) (expectedVkCodehashOf l.vk) f.expectedQuotient xs)
    (acc : Option AccumulatorEncoding)
    (hg : 128 ≤ ptrAddr l.memory.g1IdentityMptr) (ht : 128 ≤ l.memory.transcriptMptr) :
    Solidity.Parameters (planViewOf l m acc) m xs := by
  have hb : m.memory.transcriptMptr < 2^128 := hr.transcriptMptr
  rw [a.memory] at hb
  exact ⟨hr.inlining.trans (a.expected hs hr.toFits acc xs),a.abiSelector,a.abiProof,a.abiHead,
    (a.key hs).1.symm ▸ rfl,hg,ht,lt_trans hb (by decide)⟩

theorem keyLayout (a : Assembly blocks i f l m) (hm : Fits (partialCtxOfVerifier m))
    (hk : l.vk.runtimeLen < 2^200) (acc : Option AccumulatorEncoding) :
    Solidity.KeyLayout (planViewOf l m acc) m i.numInstances := by
  have h : Offset m.memory.vkMptr := hm.vkMptr
  rw [a.memory] at h
  change 1 + l.vk.len < 2^200 at hk
  refine ⟨a.header,a.instances,h.integer,?_⟩
  change cAddr l.memory.vkMptr + l.vk.len < 2^256
  have := h.bound
  omega

end Assembly

#assert_axioms Assembly.readable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.expected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.keyLayout [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
