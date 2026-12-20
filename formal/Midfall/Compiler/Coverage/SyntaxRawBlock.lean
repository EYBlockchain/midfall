import Midfall.Compiler.Coverage.SyntaxPrintRegion
import Midfall.Compiler.Coverage.SyntaxProof
import Midfall.Compiler.Backend.ParseBlock

/-! Bridge a local typing template to the parser of a separately rendered
block. The same table is available at every lexical nesting level. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

open Scope.Grammar
open Print (Spelling Doc Forms)
variable {d : Nat} {src : String}

def Named (x : String) : Prop := Name x ∨ x = "vk" ∨ x = "quotientEvaluator"
instance (x : String) : Decidable (Named x) := by unfold Named; infer_instance

def Context (γ : Ctx) : Prop :=
  Local γ.vars ∧ (∀ x ∈ γ.vars, Named x) ∧ ∀ p ∈ γ.functions, Name p.1
instance (γ : Ctx) : Decidable (Context γ) := by unfold Context; infer_instance

theorem Named.parse (h : Named x) : Parse.Name x := by
  rcases h with h | rfl | rfl
  · exact Parse.name_of_safe ((name_iff x).mp h)
  · exact Parse.name_vk
  · exact Parse.name_evaluator

theorem Named.word (h : Named x) : Scope.Grammar.Word x := by
  rcases h with h | rfl | rfl
  · exact name ((name_iff x).mp h)
  · decide +kernel
  · decide +kernel

def put (γ : Ctx) (cs : Table) := {γ with constants := cs}

theorem Context.bound (h : Context γ) (hc : Scope.Constants cs) : Parse.Bound (put γ cs) :=
  ⟨fun _ hx => (h.2.1 _ hx).parse,fun _ hp => Parse.name_of_safe (hc.2 _ hp).1,
    fun _ hp => Parse.name_of_safe ((name_iff _).mp (h.2.2 _ hp))⟩

theorem Context.spelling (h : Context γ) (hc : Scope.Constants cs) : Spelling (put γ cs) := by
  refine ⟨(Spelling.root hc (xs := []) (by decide)).constants,fun _ hx => (h.2.1 _ hx).word,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact name ((name_iff _).mp (h.2.2 p hp))

theorem Context.bridge (h : Context γ) (hs : Supply a cs) : Bridge a γ (put γ cs) := by
  refine ⟨hs,h.1,fun _ => id,?_,fun _ _ => id,rfl,rfl,rfl⟩
  intro x hx
  simp only [put,Ctx.used,List.mem_append]
  exact fun hz => Or.inl (hz.resolve_right (hs.disjoint _ hx))

structure Roundtrip (b : Body) : Prop where
  syntaxOK : Parse.Statements b
  printed : Forms b

theorem roundtrip (h : Context γ) (hc : Scope.Constants cs) (hs : Supply a cs)
    (hb : region d a γ b = true) : Roundtrip b := by
  have hr := region_sound (check (sh := []) (h.bridge hs) rfl hb).ok
  exact ⟨Parse.round_trip hr (h.bound hc),(Print.records hr (h.spelling hc)).1⟩

theorem Roundtrip.block (h : Roundtrip b) (ht : Piece src.toList (braces (body b))) :
    Source.block src = some b := by
  obtain ⟨_,hm,_⟩ := ht.segment
  rw [Source.block,Source.tokens,hm.source,Option.bind_some]
  exact h.syntaxOK.parseTokens

theorem Roundtrip.indent (h : Roundtrip b) :
    Piece (Direct.indent ((YulSemantics.ppStmts opName 0 b).splitOn "\n")).toList (body b) := by
  rw [Print.indent]
  exact (Print.leading 12).append (h.printed.doc 0 12)

#assert_axioms Context.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Context.spelling [propext, Classical.choice, Quot.sound] native []
#assert_axioms Context.bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms roundtrip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Roundtrip.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Roundtrip.indent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
