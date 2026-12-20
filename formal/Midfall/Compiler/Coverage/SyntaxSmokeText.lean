import Midfall.Compiler.Coverage.SyntaxSmokeInline
import Midfall.Compiler.Coverage.SyntaxRuns
import Midfall.Compiler.Backend.Cuts

/-! Exact character and token cuts of the deployment smoke routine. -/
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
set_option maxHeartbeats 4500000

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

abbrev Runs := Chars × Chars × Chars × Chars

def render (d : Runs) (q : ModelSize) :=
  d.1 ++ (Text.hex q.wide ++ (d.2.1 ++
    (Text.hex q.width ++ (d.2.2.1 ++ (Text.hex q.width ++ d.2.2.2)))))

def chunks : {d : Runs // ∀ {ctx q}, Printed ctx q →
    (renderPrecompileSmoke ctx).toList = render d q} := by
  refine ⟨⟨?_,?_,?_,?_⟩,by
    intro ctx q h
    rw [Text.extend_empty]
    delta renderPrecompileSmoke
    simp only [Text.extend_append]
    simp only [Text.extend,Text.hex_eq,Text.pad_eq,Text.literalChars,h.tc,h.small,h.wide,h.bytes,render]
    fill_runs⟩


def text (q : ModelSize) : Chars := ['\n',' ',' ',' ',' '] ++ render chunks.val q

def words (q : ModelSize) : Toks :=
  Source.probeOpen ++ braces (body (raw q)) ++ ["}"]

theorem correct {ctx : PartialCtx} (h : Printed ctx q) :
    ['\n',' ',' ',' ',' '] ++ (renderPrecompileSmoke ctx).toList = text q := by
  rw [chunks.property h]; rfl

#assert_axioms chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Smoke
