import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxQuotient

/-! Exact pinned evaluator call and reply path, with an optional selector loop. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Quotient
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

open Evaluator (Ports ports callerRaw)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {s t : String}

open Evaluator

theorem pinned_text (pin : Evaluator.Pin) (hd : (ports l ext).Fits) :
    Piece (remote.val ext (ports l ext).count).toList (body (callerRaw l ext (some pin))) := by
  have hb : ext.frameBase < 2^256 := hd.frameBase
  have hf : ext.frameLen < 2^256 := hd.frameLen
  have ho : ext.outputLen < 2^256 := hd.outputLen
  have hm : ext.magic < 2^256 := hd.2.2.2.2.2.2.2
  have hc := hd.count
  rw [Text.extend_empty]
  delta remote
  dsimp only
  by_cases hz : (ports l ext).count = 0
  · simp only [hz,Nat.lt_irrefl,ite_false,Text.extend_append]
    simp only [Text.extend,Text.hex_eq,padded_chars,Text.literalChars]
    simp only [callerRaw,callBody,receiveBody,unpack,copyWords,hz,ite_true]
    lexical_runs
    all_goals assumption
  · simp only [ite_eq_left (Nat.pos_of_ne_zero hz),Text.extend_append]
    simp only [Text.extend,Text.hex_eq,padded_chars,Text.decimal_chars,Text.literalChars]
    simp only [callerRaw,callBody,receiveBody,unpack,copyWords,ite_eq_right hz]
    lexical_runs
    all_goals assumption

theorem external_text (h : ctx.quotientExternal = some ext)
    (hp : ctx.expectedQuotientCodehash = some pin.2)
    (hc : ctx.simpleSelectorCols.length = l.sortedSimple.length)
    (hd : (ports l ext).Fits) :
    Piece (stage ctx s t).toList (body (callerRaw l ext (some pin))) := by
  rw [remote.property ctx s t pin.2 ext h hp,hc]
  exact pinned_text pin hd
#assert_axioms pinned_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms external_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Quotient
