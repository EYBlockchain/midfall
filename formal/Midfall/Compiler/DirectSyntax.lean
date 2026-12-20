import Midfall.Compiler.DirectText
import Midfall.Compiler.Shell

/-! Check the complete printed Direct block as one unit. Its middle
subprogram has a separate parse, so a brace or comment cannot absorb
part of the neighboring proof. The surrounding blocks are the common
plan-derived emitters, in contract order. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2
open YulSemantics
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect)
open Source (Body)

def terms (b : Build) (fs : Body) : Body :=
  (gatePrefix b.layout b.gs b.yp).map Write.emit ++ fs ++ [(finalWrite b.layout b.dest).emit]

def familiesText (b : Build) : String := indent (["{"] ++ b.families.lines ++ ["}"])

def parse (b : Build) : Option Body := do
  let fs ← Source.block (familiesText b)
  let all ← Source.block (blockText b)
  if SyntaxEq.stmtsBeq all (terms b fs) then some fs else none

theorem parse_ok {b : Build} {fs : Body} (h : parse b = some fs) :
    Source.block (familiesText b) = some fs ∧ Source.block (blockText b) = some (terms b fs) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i eq
    cases h
    exact ⟨hx, hy.trans (congrArg some (SyntaxEq.stmtsBeq_eq _ _ eq))⟩
  · contradiction

def before (pv : PlanView) : Body :=
  mainGuardBlock ++ GenAst.emitHelpers pv ++ GenAst.emitAccumulatorHelpers ++ mainLocals ++
    GenAst.emitVkLoading pv ++ GenAst.emitTranscriptParser pv ++ GenAst.emitLagrange pv

def after (pv : PlanView) : Body :=
  GenAst.emitQuotientLin pv ++ GenAst.emitPcsFromPlan pv ++ GenAst.emitFinalPairing pv ++
    GenAst.emitTraceReturn pv

def main (pv : PlanView) (b : Build) (fs : Body) : Body :=
  before pv ++ [.block (terms b fs)] ++ after pv

variable {c : ExternalCalls} {gas : ExternalGas}
  (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))

/-- This is a decomposition with proofs for the two outer programs.
The middle program here is identified by its own parse. -/
theorem parsed_parts {b : Build} {fs : Body} (h : parse b = some fs)
    {read : Slot → FrR} {s : EvmState} {y : FrR} (ok : b.layout.Valid b.gs)
    (hy : b.layout.free b.yp) (hd : b.layout.free b.dest)
    (mem : Ready b.layout b.gs (heap s) read) (challenge : heap s b.yp = frWord y) :
    ∃ start last t, Source.block (blockText b) = some (start ++ fs ++ [last]) ∧
      ExecStmts (Dialect c gas) funs V s start V t .normal ∧
      StateOK b.layout b.gs read y (contribution b.layout b.gs read y) t ∧
      ∀ (u : EvmState) (total : FrR) (W : VEnv (Dialect c gas)),
        heap u b.layout.state = frWord total →
        ∃ z, ExecStmt (Dialect c gas) funs W u last W z .normal ∧
          heap z b.dest = frWord (-total) ∧
          ∀ col ∈ b.layout.buckets, heap z (b.layout.bucket col) = heap u (b.layout.bucket col) := by
  obtain ⟨t, run, st⟩ := prefix_correct funs V ok hy mem challenge
  exact ⟨_, _, t, (parse_ok h).2, run, st, fun _ _ w p => finish_correct funs w ok hd p⟩

#assert_axioms parse_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms parsed_parts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
