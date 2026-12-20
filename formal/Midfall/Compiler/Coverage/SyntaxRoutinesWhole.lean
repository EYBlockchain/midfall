import Midfall.Compiler.Coverage.SyntaxRoutinesBasic

/-! The actual inline environments pass every required routine and power check. -/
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

def carryDefs (R : Render r G₁ G₂ Gₜ) : Body :=
  match R.cfg.accumulator with
  | none => emitAccumulatorHelpers
  | some e => Accumulator.rawHelpers R.plan e.offset

theorem program_book (h : DisjointNames (renderOf gi B.base.output).consts (rawMain gi B v)) :
    let R := renderOf gi B.base.output
    ∃ tail, program gi B v = book R ++ (inlineContractConstants R.consts (carryDefs R) ++ tail) := by
  let R := renderOf gi B.base.output
  simp only [rawMain,rawFunctions,disjoint_append] at h
  have hd : DisjointNames R.consts (emitHelpers R.pv) := by tauto
  have he : functions R = inlineContractConstants R.consts (emitHelpers R.pv) ++
      inlineContractConstants R.consts (carryDefs R) :=
    Solidity.cut hd
  refine ⟨pfxTail ++ PointCheck.body R.pv ++ Accumulator.keyBlock R ++ afterKey gi B v,?_⟩
  change memoryGuard R ++ functions R ++ pfxTail ++ PointCheck.body R.pv ++
    Accumulator.keyBlock R ++ afterKey gi B v = _
  rw [he]
  simp only [book,List.append_assoc,R]

theorem check_program (h : DisjointNames (renderOf gi B.base.output).consts (rawMain gi B v))
    (p : Solidity.Parameters (renderOf gi B.base.output).pv B.base.output.out.model B.base.extra)
    (st : Stages fuel gi B) : routineCheck gi B (program gi B v) = true := by
  let R := renderOf gi B.base.output
  obtain ⟨tail,he⟩ := program_book h
  rw [he]
  simp only [routineCheck,Bool.and_eq_true]
  have hp : Solidity.Parameters R.pv R.model B.base.extra := p
  have hf : Final.Pinned (Final.layout R.plan) R.consts := last_pinned st.last
  refine ⟨⟨⟨⟨parser_checks st.parser _,?_⟩,batch_checks hp _⟩,inverse_checks hp st.scratch _⟩,
    final_checks hf _⟩
  rcases st.last with ⟨h,_⟩|⟨i,hc⟩
  · rw [h]
  · have hh : carryDefs R = Accumulator.rawHelpers R.plan i := by
      have ha : R.cfg.accumulator = _ := hc.encoding
      rw [carryDefs,ha]; rfl
    have hu : carryDefs (renderOf gi B.base.output) = _ := hh
    rw [hc.encoding,hu]
    exact carry_checks R hc.decode tail

theorem CheckedText.routines (h : FilePlan gi B.base z cfg) (f : CheckedText gi B v)
    (st : Stages fuel gi B) (hc : Code gi B v) :
    routineCheck gi B (Solidity.mainBlock (loaded gi B v)) = true := by
  rw [CheckedText.inlined h f st.last hc]
  exact check_program (CheckedText.safe h f) h.published.params st

def PowerCheck (ar : Artifact) (v : Variant) : Prop :=
  ∀ s, (match v with | .literal => powerCheck ar s | _ => true) = true

theorem power_qvm {prog : QuotientProgram} {a : Qvm.Replies}
    (h : Qvm.Certificate (partialCtxOfVerifier out.out.model) prog a) :
    PowerCheck (.qvm out) .literal := by
  have hw : Vm.Execution.usePow out = false := by
    rw [Vm.Execution.usePow,Vm.Execution.program,Solidity.numerator,
      Qvm.parsed h.active h.bounds h.valid h.pow]
    kernel_rfl
  intro s
  change (!Vm.Execution.usePow out || Vm.Execution.Pow.present s) = true
  rw [hw]; rfl

theorem power_direct (d : Direct.Product) (b : Body) : PowerCheck (.direct d b) .literal :=
  fun _ => rfl

theorem power_optimized (ar : Artifact) (d : Direct.Build) (b : Body) :
    PowerCheck ar (.optimized d b) := fun _ => rfl

theorem power_external (ar : Artifact) (ext : QuotientExternal) (pin : Evaluator.Pin)
    (src : Bytes) : PowerCheck ar (.pinned ext pin src) := fun _ => rfl

#assert_axioms program_book [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms CheckedText.routines [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_external [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
