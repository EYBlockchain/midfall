import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxFence

/-! Final pairing and successful return in each accumulator mode. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Exit
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Source (Body Table Verifier)
open Direct (num)
open YulSemantics.EVM
open Backend
variable {ctx : PartialCtx} {p : Shell.Pin} {m : Model}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)


open Envelope (light)
open GenAst


def rows (carry : Bool) : {xs : Chars // ∀ {ctx : PartialCtx}, Envelope.Release ctx →
    ctx.accumulatorPairingBatchMptr = 4096 → ctx.expectedHasAccumulator = carry →
    light ++ (renderFinalPairing ctx).toList ++ ('\n' :: light) ++
      (renderTraceReturn ctx).toList ++ vhFooter.toList = xs} :=
  ⟨_,by
    intro ctx h hp ha
    rewrite [Text.extend_empty (renderFinalPairing _)]
    delta renderFinalPairing renderTraceReturn vhFooter
    simp only [ha,h.trace,h.gas,h.defaults,hp,Bool.false_eq_true,ite_false,
      Text.extend_append]
    simp only [Text.extend,Text.toList_ite,Text.hex_eq,String.toList_append,Text.literalChars]
    rfl⟩

def words (carry : Bool) := body (emitFinalPairingArms carry 4096) ++
  body emitTraceReturnBlock ++ ["}","}","}"]

theorem domain_tag :
    hexLiteral templateConstantsDefault.accumulator.pairingBatchDomainTagHex =
      0x70616972696e672d62617463682d6163632d6b7a670000000000000000 := by
  rw [hexLiteral,hexVal,String.foldl_eq_foldl_toList,String.Slice.toString_eq,
    String.toList_copy_drop]
  decide +kernel

def actual : {ts : Toks // words true = ts} :=
  ⟨_,by
    simp only [words,emitFinalPairingArms,emitAccBatch,domain_tag,ite_true]
    rfl⟩

theorem tail (carry : Bool) : Lex.Segment (rows carry).val (words carry) := by
  cases carry with
  | false => exact Lex.Local.verified_ok (by decide +kernel)
  | true =>
    rw [actual.property]
    exact Lex.Local.verified_ok (by decide +kernel)

theorem emitted {pv : PlanView} {u : VerifierParts} (h : Envelope.Release ctx)
    (hp : ctx.accumulatorPairingBatchMptr = 4096)
    (hv : pv.memory.accumulatorPairingBatchMptr = 4096)
    (hx : ctx.expectedHasAccumulator = pv.hasAccumulator)
    (hf : u.finalPairing = renderFinalPairing ctx) (ht : u.traceReturn = renderTraceReturn ctx) :
    Lex.Segment (Envelope.ending u)
      (body (emitFinalPairing pv) ++ body (emitTraceReturn pv) ++ ["}","}","}"]) := by
  rw [Envelope.ending,hf,ht,(rows pv.hasAccumulator).property h hp hx,emitFinalPairing,hv]
  exact tail _

#assert_axioms domain_tag [propext, Classical.choice, Quot.sound] native []
#assert_axioms actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Exit
