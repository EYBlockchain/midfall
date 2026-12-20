import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmArms
import Midfall.Compiler.Coverage.SyntaxSpanLines

/-! Permutation and lookup callbacks, followed by the executable post-VM family. -/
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

def callbackLines (ws : List Write) : String :=
  jinjaFor (ws.map Write.text) (fun x _ => "\n                        " ++ x)

def callbackHead (p : QuotientProgram) (k : Nat) :=
  ["case",toString k,"{"] ++ statement (boundary p)

theorem callbackText {s : String} {ws : List Write} {k : Nat}
    (h : Span s (callbackHead p k)) (v : Writes.Valid (2^40) ws) :
    Span (s ++ callbackLines ws ++ "\n                    }") (armTokens k (respond p ws)) := by
  have t : Span "\n                    }" ["}"] := by span_runs
  have r := (h.append (Span.writes v Shifted.prefix24)).append t
  simpa only [armTokens,respond,body,braces,callbackHead,callbackLines,
    List.append_assoc,List.cons_append,List.nil_append] using r

def beforePermutation : {f : PartialCtx → QuotientProgram → Replies → String //
    ∀ c p a, Surface.permutation c p a =
      if p.opUsage.nativePermutation && a.permutation.length > 0 then
        f c p a ++ callbackLines a.permutation ++ "\n                    }" else ""} := by
  refine ⟨?_,by intro c p a; delta Surface.permutation callbackLines; rfl⟩

theorem permutation_text (h : Bounds c p) (v : Valid a) :
    Span (Surface.permutation c p a) (Scope.Grammar.cases
      (entry (p.opUsage.nativePermutation && a.permutation.length > 0)
        tc.op.nativePermutation (respond p a.permutation))) := by
  rw [beforePermutation.property]
  apply emit_entry
  refine callbackText ?_ v.permutation
  simp only [beforePermutation,qNativeGuard]
  span_runs
  exact h.stack

def beforeLookup : {f : PartialCtx → QuotientProgram → Replies → String //
    ∀ c p a, Surface.lookup c p a =
      if p.opUsage.nativeLookup && a.lookup.length > 0 then
        f c p a ++ callbackLines a.lookup ++ "\n                    }" else ""} := by
  refine ⟨?_,by intro c p a; delta Surface.lookup callbackLines; rfl⟩

theorem lookup_text (h : Bounds c p) (v : Valid a) :
    Span (Surface.lookup c p a) (Scope.Grammar.cases
      (entry (p.opUsage.nativeLookup && a.lookup.length > 0)
        tc.op.nativeLookup (respond p a.lookup))) := by
  rw [beforeLookup.property]
  apply emit_entry
  refine callbackText ?_ v.lookup
  simp only [beforeLookup,qNativeGuard]
  span_runs
  exact h.stack

theorem trash_text (c : PartialCtx) (p : QuotientProgram) (v : Valid a) :
    Span (Surface.trash c p a) (body (a.trash.map Write.emit)) := by
  have e : Surface.trash c p a =
      jinjaFor (a.trash.map Write.text) (fun x _ => "\n                " ++ x) := by
    apply String.toList_inj.mp
    delta Surface.trash
    rw [Print.jinja,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [e]
  exact Span.writes v.trash Shifted.prefix16

#assert_axioms callbackText [propext, Classical.choice, Quot.sound] native []
#assert_axioms permutation_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms trash_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
