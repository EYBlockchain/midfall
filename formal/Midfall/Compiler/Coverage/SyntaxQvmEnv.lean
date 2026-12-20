import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmDispatch
import Midfall.Compiler.Coverage.SyntaxQvmSetup
import Midfall.Compiler.Coverage.SyntaxSupply
import Midfall.Compiler.Coverage.SyntaxTemplate
import Midfall.Compiler.Coverage.SyntaxRawBlock

/-! The interpreter uses a strict common subenvironment of the verifier and the evaluator. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open Scope.Grammar (body statement expression braces)
open Backend
open Backend.Lex (Chars)

variable {c : PartialCtx} {p : QuotientProgram} {a : Replies}

open Scope (Ctx Cases Names Prototypes prototypes LiteralOK Labels expressionAllowance)
open Typing

def names : Names :=
  ["Y_MPTR","SELECTOR_ACC_MPTR","L_0_MPTR","L_LAST_MPTR","L_BLIND_MPTR","BETA_MPTR",
   "GAMMA_MPTR","X_MPTR","THETA_MPTR","TRASH_CHALLENGE_MPTR","INSTANCE_EVAL_MPTR",
   "QUOTIENT_EVAL_MPTR"]

def signatures : Prototypes := [("q_program_fail",0,0)]

def root : Ctx :=
  ⟨[], signatures, ["r"], main.vars ++ main.hidden ++ base.map Prod.fst ++
    ["fallback","Halo2QuotientEvaluator"],false,false,false⟩

def zero : QuotientProgram :=
  ⟨0,quotientVmOpcodeUsageDefault,quotientVmMemUsageDefault,0,0,0,0,0,[],0,0,⟨0,0,0⟩⟩

def prepared : Ctx := root.afterAll (init zero)
def ready : Ctx := prepared.afterAll (registers zero)
def iteration : Ctx := ready.loop true
def branch : Ctx := iteration.afterAll qvmLoopPre

theorem names_common : names ⊆ common := by decide +kernel

theorem names_ctx : Context root := by decide +kernel

private def dictionary : Source.Table := names.map fun x => (x,0)

theorem raw_names : Scope.Constants dictionary := by
  have h : (dictionary.map Prod.fst).Nodup ∧
      ∀ p ∈ dictionary, Name p.1 ∧ p.1.front.isUpper = true ∧
        (∀ c ∈ p.1.toList, c.isLower = false) ∧ p.2 < 2^256 := by decide +kernel
  simpa only [name_iff,Scope.Constants,Scope.Constant] using h

theorem raw_supply : Supply names dictionary :=
  Supply.of_scope raw_names (by decide +kernel) (by decide +kernel)

theorem parsed_body {b : Body} (h : region 63 names root b = true) : Roundtrip b :=
  roundtrip names_ctx raw_names raw_supply h

theorem below_max (h : Bounds c p) : p.selectorMaxPower < 2^256 :=
  Nat.lt_trans (Nat.lt_succ_self _) h.max

theorem good_all {d : Nat} {γ : Ctx} {b : Body}
    (empty : prototypes b = []) (ok : seq d names γ b = true) :
    region (d+1) names γ b = true := by
  rw [region_eq,empty]
  refine ⟨?_,?_⟩
  · simp [Free,Local]
  · simpa only [Ctx.enter,empty,List.nil_append] using ok

#assert_axioms names_common [propext, Classical.choice, Quot.sound] native []
#assert_axioms names_ctx [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms parsed_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms below_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms good_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
