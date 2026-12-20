import Midfall.Compiler.Coverage.SyntaxSmokeText
import Midfall.Compiler.Coverage.Flow.Closing

/-! Scanning the static fragments around the generated MSM bounds. -/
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


def probeWords := words ⟨0,0⟩

def before : Chars := ['\n',' ',' ',' ',' '] ++ chunks.val.1

/-- The cuts are for kernel evaluation only. The split points themselves
are checked on the actual template and token list. -/
def opening := before.take 5036
def middle := (before.drop 5037).take 5034
def top := before.drop 10072
def start := probeWords.take 372
def center := (probeWords.drop 372).take 442
def wide := (probeWords.drop 814).take 410
def firstWidth := (probeWords.drop 1225).take 12
def secondWidth := (probeWords.drop 1238).take 36
def last := probeWords.drop 1275

def finale (q : ModelSize) :=
  top ++ (Text.hex q.wide ++ (chunks.val.2.1 ++ (Text.hex q.width ++
    (chunks.val.2.2.1 ++ (Text.hex q.width ++ chunks.val.2.2.2)))))

def finalTokens (q : ModelSize) :=
  wide ++ toString q.wide ::
    (firstWidth ++ toString q.width :: (secondWidth ++ toString q.width :: last))

theorem bytes_cut (q : ModelSize) :
    text q = Lex.join opening (Lex.join middle (finale q)) := by kernel_rfl

theorem tokens_cut (q : ModelSize) :
    words q = start ++ (center ++ finalTokens q) := by kernel_rfl

theorem opening_ok : Lex.Rich Lex.First opening start := Lex.rich (by decide +kernel)

theorem middle_ok : Lex.Segment middle center := Lex.Local.verified_ok (by decide +kernel)

theorem top_ok : Piece top wide := literal (by decide +kernel)

theorem wide_ok : Piece chunks.val.2.1 firstWidth := literal (by decide +kernel)

theorem one_ok : Piece chunks.val.2.2.1 secondWidth := literal (by decide +kernel)

theorem two_ok : Piece chunks.val.2.2.2 last := literal (by decide +kernel)

#assert_axioms bytes_cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms tokens_cut [propext] native []
#assert_axioms opening_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms middle_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms top_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms one_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms two_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Smoke
