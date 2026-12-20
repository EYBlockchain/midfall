import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmEnv

/-! A sublist of distinct legal opcodes witnesses every conditional switch. -/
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

def tag (n : Nat) := litValue (.number n)

structure Checked (γ : Ctx) (d : Nat) (cs : Cases) (labels : List U256) : Prop where
  unique : (cs.map (fun x => litValue x.1)).Sublist labels
  valid : ∀ t ∈ cs, LiteralOK t.1
  cases : cs.all (fun t => region d names γ t.2) = true

variable {γ : Ctx} {d n : Nat} {cs ds : Cases} {ls ks : List U256}
  {b : Body} {e : Scope.E}

theorem Checked.optional (flag : Bool) (ok : region d names γ b = true)
    (bound : n < 2^256) : Checked γ d (entry flag n b) [tag n] := by
  cases flag
  · exact ⟨List.nil_sublist _,by simp [entry],rfl⟩
  · refine ⟨List.Sublist.refl _,?_,?_⟩
    · simpa only [entry,ite_true,List.mem_singleton,forall_eq,LiteralOK] using bound
    · simpa only [entry,ite_true,List.all_cons,List.all_nil,Bool.and_true] using ok

theorem Checked.append (hc : Checked γ d cs ls) (hd : Checked γ d ds ks) :
    Checked γ d (cs ++ ds) (ls ++ ks) := by
  constructor
  · rw [List.map_append]
    exact hc.unique.append hd.unique
  · intro t ht
    exact (List.mem_append.mp ht).elim (hc.valid t) (hd.valid t)
  · rw [List.all_append,hc.cases,hd.cases]; rfl

def otherwise : Body := [yexpr (ycall "q_program_fail" [])]

theorem Checked.switch_ok (hc : Checked γ d cs ls) (hl : ls.Nodup)
    (subject : expr expressionAllowance names γ 1 e = true)
    (rest : region d names γ otherwise = true) :
    line (region d names) names γ (.switch e cs (some otherwise)) = true := by
  have labels : Labels cs (some otherwise) :=
    ⟨Or.inr rfl,hl.sublist hc.unique,hc.valid⟩
  rw [line,subject,decide_eq_true labels,hc.cases,Option.getD_some,rest]
  rfl

#assert_axioms Checked.optional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.switch_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
