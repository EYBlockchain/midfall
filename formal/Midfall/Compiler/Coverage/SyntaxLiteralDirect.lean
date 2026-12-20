import Midfall.Compiler.Coverage.SyntaxRawBlock
import Midfall.Compiler.Coverage.SyntaxGuards
import Midfall.Compiler.Backend.Roundtrip

/-! Exact lexical and parser equations for any typed, store-only Direct build.
The family and the complete numerator are checked independently. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}

open Direct (Tree Write)
open Direct.Structured (asTree guardBody guardText reject test Output)
open Typing (treeLimit typed_writes typed_store)
open Vm (Term)

variable {γ : Ctx} {u : Vm.Term} {o : Output} {ws : List Write} {a : Names}

open Direct (Build gatePrefix finalWrite terms)
open Typing (writes_region roundtrip Roundtrip)
open Print (direct_writes wrap)
variable {bld : Build}

def allWrites (b : Build) (fs : List Write) :=
  gatePrefix b.layout b.gs b.yp ++ fs ++ [finalWrite b.layout b.dest]

structure Certificate (b : Build) (fs : List Write) : Prop where
  lines : b.families.lines = fs.map Write.text
  initial : Writes.Valid treeLimit (gatePrefix b.layout b.gs b.yp)
  middle : Writes.Valid treeLimit fs
  last : Writes.Fits treeLimit (finalWrite b.layout b.dest)

theorem Certificate.whole (h : Certificate bld ws) : Writes.Valid treeLimit (allWrites bld ws) := by
  unfold Writes.Valid allWrites
  rw [List.forall_mem_append,List.forall_mem_append]
  exact ⟨⟨h.initial,h.middle⟩,by simpa using h.last⟩

theorem complete (h : Writes.Valid treeLimit ws) : Roundtrip (ws.map Write.emit) :=
  roundtrip (γ := .root [] []) (a := []) (cs := []) (by decide +kernel) (by decide +kernel)
    ⟨by simp,by simp⟩ (writes_region 1 _ _ h)

theorem Certificate.family (h : Certificate bld ws) :
    Source.block (Direct.familiesText bld) = some (ws.map Write.emit) := by
  apply (complete h.middle).block
  rw [Direct.familiesText,h.lines]
  exact wrap (direct_writes h.middle)

theorem terms_eq (b : Build) (fs : List Write) :
    terms b (fs.map Write.emit) = (allWrites b fs).map Write.emit := by
  simp only [allWrites,terms,List.map_append,List.map_cons,List.map_nil]

theorem Certificate.rendered (h : Certificate bld ws) :
    bld.render.block = ["{"] ++ (allWrites bld ws).map Write.text ++ ["}"] := by
  simp only [Build.render,Direct.renderBlocks,allWrites,h.lines,List.map_append,List.map_cons,
    List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem Certificate.printed (h : Certificate bld ws) :
    Piece (Direct.indent bld.render.block).toList (body [.block (terms bld (ws.map Write.emit))]) := by
  rw [h.rendered,terms_eq,body,body,statement,List.append_nil]
  exact wrap (direct_writes h.whole)

theorem Certificate.all (h : Certificate bld ws) :
    Source.block (Direct.blockText bld) = some (terms bld (ws.map Write.emit)) := by
  rw [terms_eq]
  apply (complete h.whole).block
  rw [Direct.blockText_eq,h.rendered]
  exact wrap (direct_writes h.whole)

theorem Certificate.parse (h : Certificate bld ws) :
    Direct.parse bld = some (ws.map Write.emit) := by
  simp only [Direct.parse,h.family,h.all,Option.bind_eq_bind,Option.bind_some,
    Lex.eq_body,ite_true]

theorem Certificate.typed (h : Certificate bld ws) (d : Nat) (a : Names) (γ : Ctx) :
    Typing.seq (d+1) a γ [.block (terms bld (ws.map Write.emit))] = true := by
  rw [terms_eq]
  exact Bool.and_eq_true_iff.mpr ⟨writes_region d a γ h.whole,rfl⟩

#assert_axioms Certificate.whole [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.family [propext, Classical.choice, Quot.sound] native []
#assert_axioms terms_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.typed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.LiteralDirect
