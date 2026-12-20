import Midfall.Compiler.Coverage.SyntaxSourceFiles

/-! Resolve the prefix constants without assuming the absence of an external evaluator. -/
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

theorem front (a : Solidity.Parameters R.pv R.model xs)
    (hf : w.first = abiGuardBlock R.model)
    (ht : w.head.constants = R.consts) :
    Solidity.front w = Decider.abi R := by
  obtain ⟨hn,ha,_⟩ := Midfall.LoweringV2.expectedConsts_lookups_prefix R.pv R.model
  rw [Solidity.front,hf,ht]
  change [Stmt.cond (pfxAbiCond R.model R.consts) (pfxAbiBody R.model R.consts)] = _
  rw [pfxAbiCond,pfxAbiBody,pfx_site_eq _ R.consts _ (a.lookup hn),
    pfx_site_eq _ R.consts _ (a.lookup ha),a.2.1,a.2.2.1,a.2.2.2.1]
  rfl

theorem memory_guard (a : Solidity.Parameters R.pv R.model xs) :
    inlineContractConstants R.consts mainGuardBlock = memoryGuard R := by
  have ht := (LoweringV3.expectedConsts_lookups R.pv R.model).2.2
  have he := (Midfall.LoweringV2.expectedConsts_lookups_prefix R.pv R.model).2.2
  change [Stmt.cond (pfxMemCond R.consts) (pfxMemBody R.consts)] = _
  rw [pfxMemCond,pfxMemBody,pfx_site_eq _ R.consts _ (a.lookup ht),pfx_site_eq _ R.consts _ (a.lookup he)]
  rfl

theorem inlined_locals (a : Solidity.Parameters R.pv R.model xs) :
    inlineContractConstants R.consts mainLocals = pfxTail := by
  have hf := (LoweringV3.expectedConsts_lookups R.pv R.model).1
  change R.mainLocalsInlined = _
  rw [mainLocals_stmts,pfx_site_eq _ R.consts _ (a.lookup hf)]
  rfl

theorem header_locals (R : Render r G₁ G₂ Gₜ) : definitions (functions R) = true := by
  rw [functions,rawFunctions]
  cases R.cfg.accumulator <;> kernel_rfl

theorem CheckedText.safe (h : FilePlan gi B.base z cfg) (f : CheckedText gi B v) :
    DisjointNames (renderOf gi B.base.output).consts (rawMain gi B v) := by
  have hh := (FieldsOK.whole h f).2.main.safe
  have hw : (result gi B.base B.pieces true (v.raw B)).second = _ := h.final_main v
  change mainGuardBlock ++ restOf gi B.base B.pieces true (v.raw B) = _ at hw
  change DisjointNames (constTableOf B.base.output.out.model) _
  rw [← h.published.anchors.table,← hw]
  exact fun x hx => h.support.disjoint x (hh.mem hx)

#assert_axioms front [propext, Classical.choice, Quot.sound] native []
#assert_axioms memory_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms inlined_locals [propext, Classical.choice, Quot.sound] native []
#assert_axioms header_locals [propext, Classical.choice, Quot.sound] native []
#assert_axioms CheckedText.safe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
