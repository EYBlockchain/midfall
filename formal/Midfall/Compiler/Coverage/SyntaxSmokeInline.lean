import Midfall.Compiler.Coverage.SyntaxSmoke
import Midfall.Compiler.Coverage.Flow.Closing

/-! Substitution and exact probe recovery in the parsed constructor. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Smoke
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider (Accepted Lowered)
open Constants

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

open Flow (scan_cons scan_nil expr_var expr_op)

theorem inline (h : Names cs q) : inlineContractConstants cs (raw q) = Constructor.program q := by
  simp (disch := first | assumption | decide +kernel) only [inlineContractConstants,
    Inline.inlineContractConstantsAt,raw,first,inverse,addition,scalar,pairing,large,
    code,condTest,call,gas,Probe.test,Probe.sizeCheck,Probe.src,Probe.out,
    Test.emit,Constructor.zero4,Constructor.badDouble,Constructor.equalsDouble,addr,
    copy,put,clear,write,katG1GenWords,katG2GenWords,katG1NegWords,katOffSubgroupWords,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append,reject,scan_cons,scan_nil,
    inlineStmtStep,expr_var,expr_op,Option.map_some,List.map_cons,List.map_nil,h.upper.none,
    h.error,h.fr,h.inv,h.add,h.msm,h.wide,h.pair]
  kernel_rfl

omit [DecidableEq G₂] in
theorem checked (a : Constructor.Aligned gi) {v : Verifier}
    (p : Published gi ar) (g : Origin z ar.output.out.plan cfg)
    (s : Small z) (c : Reserve cfg)
    (hd : v.head = header gi ar) (hb : v.probe = raw (size ar.output.out.model)) :
    Constructor.check gi v = true ∧
    v.smoke = Constructor.program (size ar.output.out.model) := by
  obtain ⟨h,n⟩ := profile p g s c
  have e : v.smoke = Constructor.program (size ar.output.out.model) := by
    rw [Source.Verifier.smoke,hb,hd,inline n]
  exact ⟨check a h.fits e,e⟩

#assert_axioms inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Smoke
