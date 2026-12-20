import Midfall.Compiler.Coverage.SyntaxInlinedMain

/-! Recover executable routine checks from the actual singleton function scope. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Envelope
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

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

open Direct.Structured (Output guardBody guardText)
open Typing (preflight protect lag helpersAt startup verifierTail)
variable {pv : PlanView} {q : Body} {o : Output} {repaired : Bool} {qs : String}

open Typing (Supply common carried Numerator)
open Solidity (viewOf)
open YulSemantics (Stmt)
variable {cs : Table}

open Solidity (Bundle)
variable {B : Bundle} {v : Variant} {d : Direct.Build} {b : Body}

open Inline (inlineContractConstants)
open Solidity (DisjointNames disjoint_append)
open Midfall.LoweringV3 (pfxTail)
variable {R : Render r G₁ G₂ Gₜ} {w : Verifier} {xs : Table}
omit [DecidableEq G₂]

open YulSemantics (lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)
open Midfall.LoweringV3.BatchInvert (biSingleArm)
open Midfall.LoweringV3.TranscriptRows
open Decider.Routine (Template)
local notation "F" => Solidity.top ExternalCalls.none ExternalGas.any
variable {name : String} {x : Template} {s : Body} {fuel : Nat}

theorem routine (h : lookupFun (F s) name = some (x,F s)) :
    Routine.check s name x = true := by
  let impl := (Dialect ExternalCalls.none ExternalGas.any).Builtin
  have hw : Permissions.liftF impl [hoist evm s] = F s := by
    rw [Permissions.lift_block]; rfl
  rw [← hw] at h
  obtain ⟨d,t,hd,he,_⟩ := Permissions.resolve h
  rw [Routine.check,hd,he]
  simp only [Permissions.decl,Bool.and_eq_true,beq_iff_eq,Parity.body_iff]
  exact ⟨⟨trivial,trivial⟩,trivial⟩

def book (R : Render r G₁ G₂ Gₜ) : Body :=
  memoryGuard R ++ inlineContractConstants R.consts (emitHelpers R.pv)

theorem parser_checks (h : Midfall.CheckedGenerator.Parser.Checked fuel R) (s : Body) :
    Routine.parserCheck R.pv.memory.transcriptMptr (book R ++ s) = true := by
  have hp := (Midfall.CheckedGenerator.Parser.translated h.script).1
  let rows := inlineContractConstants R.consts (emitHelpers R.pv)
  have he : (rows.drop 2).take 4 =
      Midfall.CheckedGenerator.Parser.helpers R.pv.memory.transcriptMptr := by
    have hu := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hp
    exact (show (rows.drop 2).take 4 = (R.helpers.drop 2).take 4 by kernel_rfl).trans hu
  rw [Routine.parserCheck]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨routine (by kernel_rfl),?_⟩,?_⟩,?_⟩,?_⟩
  all_goals
    have e : ∃ a b : Body, rows = .funDef "fail" ["sel"] [] a ::
        .funDef "scalar_inv" ["x"] ["inv"] b :: rows.drop 2 := ⟨_,_,rfl⟩
    obtain ⟨a,b,e⟩ := e
    have hs := (List.take_append_drop 4 (rows.drop 2)).symm
    rw [he] at hs
    have hk : book R = memoryGuard R ++ rows := rfl
    rw [hk,e,hs]
    exact routine rfl

#assert_axioms routine [propext, Classical.choice, Quot.sound] native []
#assert_axioms parser_checks [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
