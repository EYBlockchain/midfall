import Midfall.Compiler.Coverage.SyntaxInlining
import Midfall.Compiler.Coverage.External.Caller

/-! Split the release key-loading tail and substitute every supported quotient without a source linker assumption. -/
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

def Code (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) (v : Variant) : Prop :=
  let R := renderOf gi B.base.output
  guardBody B.pieces ++ inlineContractConstants R.consts (v.raw B) ++
    inlineContractConstants R.consts (emitQuotientLin R.pv) = v.code gi B

theorem literal_code (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) : Code gi B .literal := rfl

theorem FilePlan.optimized_code (h : FilePlan gi B.base z cfg) (hs : Typing.OptimizedScope d b) :
    Code gi B (.optimized d b) := by
  have hc : Supply common (renderOf gi B.base.output).consts := by
    change Supply common (constTableOf B.base.output.out.model)
    rw [← h.published.anchors.table]
    exact h.support
  rw [Code]
  dsimp only [Variant.raw]
  rw [hs.closed hc]
  rfl

theorem FilePlan.pinned_code {ext : QuotientExternal} {pin : Evaluator.Pin} {src : Bytes}
    (h : FilePlan gi B.base z cfg) (hc : Decider.connection B.base.output (.pinned ext pin src))
    (he : B.base.output.out.model.quotientExternal = some ext) :
    Code gi B (.pinned ext pin src) := by
  have hn := External.names (ar := B.base) hc he (pv := viewOf gi B.base) rfl h.published.params
  rw [Code]
  dsimp only [Variant.raw]
  have hw : inlineContractConstants (renderOf gi B.base.output).consts
      (Evaluator.callerRaw B.base.output.out.plan ext (some pin)) =
      Evaluator.caller B.base.output.out.plan ext (some pin) := External.inline_call hn ext
  rw [hw]
  rfl

theorem loading_code (h : Last gi B) :
    let R := renderOf gi B.base.output
    inlineContractConstants R.consts (emitVkLoading R.pv) =
      Accumulator.keyBlock R ++ carryCode R := by
  let R := renderOf gi B.base.output
  change R.slice .vkLoading = _
  rw [Accumulator.key_slice,carryCode]
  change Accumulator.keyBlock R ++
    (if gi.cfg.accumulator.isSome then inlineContractConstants R.consts Accumulator.rawGuard else []) =
    Accumulator.keyBlock R ++ (if gi.cfg.accumulator.isSome then Accumulator.guardCode else [])
  rcases h with ⟨ha,_⟩ | ⟨i,hc⟩
  · rw [ha]; rfl
  · rw [hc.encoding,hc.decode.body]

#assert_axioms literal_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.optimized_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.pinned_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms loading_code [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
