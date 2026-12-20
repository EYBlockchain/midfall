import Midfall.Compiler.Coverage.SyntaxInlinedCode
import Midfall.Compiler.Coverage.SyntaxSmokeInline

/-! Prove the two independently substituted statement streams coincide, and discharge Decider.link. -/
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

theorem main_code (hp : Solidity.Parameters (renderOf gi B.base.output).pv
    B.base.output.out.model B.base.extra)
    (hd : DisjointNames (renderOf gi B.base.output).consts (rawMain gi B v))
    (hl : Last gi B) (hc : Code gi B v) :
    inlineContractConstants (renderOf gi B.base.output).consts (rawMain gi B v) =
      Decider.program gi B v := by
  let R := renderOf gi B.base.output
  have a : Solidity.Parameters R.pv R.model B.base.extra := hp
  simp only [rawMain,Solidity.remainder,List.append_assoc] at hd ⊢
  simp only [disjoint_append] at hd
  obtain ⟨hg,hf,hs,hpt,hk,ht,hw,hb,hq,hlin,ho,ha,_⟩ := hd
  rw [Solidity.cut hg,Solidity.cut hf,Solidity.cut hs,Solidity.cut hpt,Solidity.cut hk,
    Solidity.cut ht,Solidity.cut hw,Solidity.cut hb,Solidity.cut hq,Solidity.cut hlin,
    Solidity.cut ho,Solidity.cut ha]
  rw [memory_guard (R := renderOf gi B.base.output) a,
    inlined_locals (R := renderOf gi B.base.output) a,PointCheck.closed,
    loading_code hl, Direct.Structured.guard_closed]
  dsimp only [Code] at hc
  simp only [Decider.program,preload,functions,afterKey,parsing,afterRows,Decider.suffix,
    Decider.ending,← hc,List.append_assoc]
  rfl

variable (h : FilePlan gi B.base z cfg) (f : CheckedText gi B v)
include h

theorem FilePlan.front (v : Variant) : Solidity.front (loaded gi B v) =
    Decider.abi (renderOf gi B.base.output) :=
  Envelope.front h.published.params (abi_eq h.published.params).symm h.published.anchors.table

include f

theorem CheckedText.inlined (hl : Last gi B) (hc : Code gi B v) :
    Solidity.mainBlock (loaded gi B v) = Decider.program gi B v := by
  have ht : (loaded gi B v).head.constants = (renderOf gi B.base.output).consts :=
    h.published.anchors.table
  have hx : (loaded gi B v).second = rawMain gi B v := h.final_main v
  rw [Solidity.mainBlock,ht,hx]
  exact main_code h.published.params (CheckedText.safe h f) hl hc

theorem CheckedText.link (ha : Constructor.Aligned gi) (hl : Last gi B) (hc : Code gi B v) :
    Decider.link gi B v (loaded gi B v) = true := by
  have ht := h.published.anchors.link (show (loaded gi B v).head = header gi B.base from rfl)
  have hk := (Smoke.checked ha (v := loaded gi B v) h.published h.origin h.small h.reserve rfl rfl).1
  have he : PointCheck.check (viewOf gi B.base) = true := decide_eq_true (f.points rfl)
  simp only [Decider.link,Bool.and_eq_true,decide_eq_true_eq,Parity.body_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨ht,header_locals _⟩,he⟩,hk⟩,(abi_eq h.published.params).symm⟩,
    h.final_main v⟩,h.front v⟩,CheckedText.inlined h f hl hc⟩

#assert_axioms main_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.front [propext, Classical.choice, Quot.sound] native []
#assert_axioms CheckedText.inlined [propext, Classical.choice, Quot.sound] native []
#assert_axioms CheckedText.link [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
