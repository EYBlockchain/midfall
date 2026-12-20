import Midfall.Compiler.Coverage.SyntaxSmokeCuts
import Midfall.Compiler.Coverage.Flow.Closing

/-! Composition of the generated constructor with its exact numeric header. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Smoke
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
open Decider (Accepted Lowered)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Constructor (Probe Expr Stmt addr reject Test clear write copy put)
open Source (Body Table Verifier)
open Direct (num)
open Flow (Upper Closing)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)
open YulSemantics.EVM
open Backend
variable {q : ModelSize} {cs : Table}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)
open Decider



theorem shorter (h : q.Fits) : q.wide < 2^256 ∧ q.width < 2^256 := by
  obtain ⟨hp,hw,he,_⟩ := h
  have hq : 0 < q.width := by
    change 0 < 32 * (5*q.pairs)
    omega
  omega

theorem numeral {n : Nat} (h : n < 2^256) : Numeral (Text.hex n) n := by
  rw [← Text.hex_eq]; exact hex h

private theorem separated {a b : Chars} (h : Delimiter a) : Delimiter (a ++ b) := by
  obtain ⟨c,t,rfl,h⟩ := h
  exact ⟨c,t ++ b,rfl,h⟩

theorem finale_ok (h : q.Fits) : Lex.Segment (finale q) (finalTokens q) := by
  obtain ⟨p,n⟩ := shorter h
  apply Piece.segment
  apply top_ok.append
  apply (numeral p).emit (separated (by decide +kernel))
  apply wide_ok.append
  apply (numeral n).emit (separated (by decide +kernel))
  apply one_ok.append
  exact (numeral n).emit (by decide +kernel) two_ok

theorem published {ctx : PartialCtx} {hash : Word256} {pin : Shell.Pin} {xs : Table}
    (p : Constants.Readable ctx hash pin xs) (h : Printed ctx q) :
    Lex.Front (Constants.head ctx hash pin xs)
      (Lex.join ((vhPrologue ++ renderConstants ctx).toList) (text q))
      (Shell.header pin (Constants.head ctx hash pin xs) ++ words q) := by
  rw [bytes_cut,tokens_cut,←Lex.join_assoc,←List.append_assoc]
  exact (p.prefix opening_ok).join (middle_ok.join (finale_ok h.fits))

#assert_axioms published [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Smoke
